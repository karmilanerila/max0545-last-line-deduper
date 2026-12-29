// Last-Line Deduper: keep each distinct line at its last occurrence, in order.
// The backward-walk core (short lines packed into int32 key pairs in an
// open-addressing table, <=2-byte lines in a direct bitmap, longer lines in a
// hash table verified against the kept copy) runs as an embedded WebAssembly
// module compiled from C; JS only does file I/O and memory sizing. The input
// is read straight into wasm memory. Tables grow by rehashing past 70% load,
// so any input size stays correct. A final line without LF is treated as a
// line and written without LF if kept. If WebAssembly is unavailable or
// allocation fails, an equivalent pure-JS implementation runs instead.
import { openSync, fstatSync, readSync, closeSync, readFileSync, writeFileSync, readdirSync } from "node:fs";
const argvIn = process.argv[2];
const argvOut = process.argv[3];
let inPath = argvIn;
let outPath = argvOut;
if (!inPath) {
  const name = readdirSync("/input")[0];
  inPath = "/input/" + name;
  outPath = "/output/" + name.replace(/\.in$/, ".out");
}

function dedupJS(buf) {
  const n = buf.length;
  const dv = new DataView(buf.buffer, buf.byteOffset, n);
  let size = 1024;
  while (size < n / 8 && size < 4194304) size <<= 1;
  let mask = size - 1, shift = 32 - Math.log2(size);
  let keys = new Int32Array(size * 2), shortCount = 0, shortLimit = size * 0.7;
  const small = new Uint8Array(65792);
  let lsize = 1024;
  while (lsize < n / 32 && lsize < 2097152) lsize <<= 1;
  let lmask = lsize - 1, lshift = 32 - Math.log2(lsize);
  let loff = new Int32Array(lsize), llen = new Int32Array(lsize);
  let lhash = new Int32Array(lsize), locc = new Uint8Array(lsize);
  let longCount = 0, longLimit = lsize * 0.7;
  function growShort() {
    const old = keys; size <<= 1; shortLimit = size * 0.7;
    mask = size - 1; shift = 32 - Math.log2(size);
    keys = new Int32Array(size * 2);
    for (let i = 0; i < old.length; i += 2) {
      const b = old[i + 1]; if (!b) continue;
      const a = old[i];
      let h = Math.imul(a ^ b, 2654435761) >>> shift;
      while (keys[h * 2 + 1]) h = (h + 1) & mask;
      keys[h * 2] = a; keys[h * 2 + 1] = b;
    }
  }
  function growLong() {
    const oOff = loff, oLen = llen, oHash = lhash, oOcc = locc;
    lsize <<= 1; longLimit = lsize * 0.7;
    lmask = lsize - 1; lshift = 32 - Math.log2(lsize);
    loff = new Int32Array(lsize); llen = new Int32Array(lsize);
    lhash = new Int32Array(lsize); locc = new Uint8Array(lsize);
    for (let i = 0; i < oOcc.length; i++) {
      if (!oOcc[i]) continue;
      let h = oHash[i] >>> lshift;
      while (locc[h]) h = (h + 1) & lmask;
      locc[h] = 1; loff[h] = oOff[i]; llen[h] = oLen[i]; lhash[h] = oHash[i];
    }
  }
  let dest = n;
  let term = n > 0 && buf[n - 1] !== 10 ? 0 : 1;
  let end = term ? n - 1 : n;
  while (end >= 0) {
    let start, len;
    if (end >= 8) {
      if (buf[end - 1] === 10) len = 0;
      else if (buf[end - 2] === 10) len = 1;
      else if (buf[end - 3] === 10) len = 2;
      else if (buf[end - 4] === 10) len = 3;
      else if (buf[end - 5] === 10) len = 4;
      else if (buf[end - 6] === 10) len = 5;
      else if (buf[end - 7] === 10) len = 6;
      else if (buf[end - 8] === 10) len = 7;
      else {
        start = end - 9;
        while (start >= 0 && buf[start] !== 10) start--;
        start++; len = end - start;
      }
      if (len <= 7) start = end - len;
    } else {
      start = end - 1;
      while (start >= 0 && buf[start] !== 10) start--;
      start++; len = end - start;
    }
    let isNew, a = 0, b = 0;
    if (len <= 2) {
      const idx = len === 0 ? 0 : len === 1 ? 1 + buf[start] : 257 + ((buf[start] << 8) | buf[start + 1]);
      isNew = !small[idx]; small[idx] = 1;
    } else if (len <= 7) {
      if (start + 8 <= n) {
        a = dv.getInt32(start, true);
        if (len === 3) a &= 16777215;
        b = ((len + 1) << 24) | (len > 4 ? dv.getUint32(start + 4, true) & (len === 5 ? 255 : len === 6 ? 65535 : 16777215) : 0);
      } else {
        a = buf[start] | (buf[start + 1] << 8) | (buf[start + 2] << 16);
        b = (len + 1) << 24;
        if (len > 3) a |= buf[start + 3] << 24;
        if (len > 4) b |= buf[start + 4];
        if (len > 5) b |= buf[start + 5] << 8;
        if (len > 6) b |= buf[start + 6] << 16;
      }
      let h = Math.imul(a ^ b, 2654435761) >>> shift;
      while (true) {
        const i = h << 1, kb = keys[i + 1];
        if (!kb) {
          keys[i] = a; keys[i + 1] = b; isNew = true;
          if (++shortCount > shortLimit) growShort();
          break;
        }
        if (kb === b && keys[i] === a) { isNew = false; break; }
        h = (h + 1) & mask;
      }
    } else {
      let hash = len | 0, i = start;
      const e = start + len;
      for (; i + 4 <= e; i += 4) hash = Math.imul(hash ^ dv.getInt32(i, true), 2654435761);
      if (i < e) hash = Math.imul(hash ^ dv.getInt32(e - 4, true), 2654435761);
      let h = hash >>> lshift;
      while (true) {
        if (!locc[h]) {
          locc[h] = 1; llen[h] = len; lhash[h] = hash;
          loff[h] = dest - len - term; isNew = true;
          if (++longCount > longLimit) growLong();
          break;
        }
        if (lhash[h] === hash && llen[h] === len) {
          let eq = true;
          const o = loff[h];
          let j = 0;
          for (; j + 4 <= len; j += 4) {
            if (dv.getInt32(o + j, true) !== dv.getInt32(start + j, true)) { eq = false; break; }
          }
          if (eq && j < len && dv.getInt32(o + len - 4, true) !== dv.getInt32(start + len - 4, true)) eq = false;
          if (eq) { isNew = false; break; }
        }
        h = (h + 1) & lmask;
      }
    }
    if (isNew) {
      dest -= len + term;
      if (len === 2) { if (term) buf[dest + 2] = 10; buf[dest + 1] = buf[start + 1]; buf[dest] = buf[start]; }
      else if (len >= 3 && len <= 7) {
        dv.setInt32(dest, a, true);
        if (len > 4) buf[dest + 4] = b & 255;
        if (len > 5) buf[dest + 5] = (b >> 8) & 255;
        if (len > 6) buf[dest + 6] = (b >> 16) & 255;
        if (term) buf[dest + len] = 10;
      } else if (len > 7 && (start - dest === 0 || start - dest >= 8)) {
        for (let i = len - 4; i > 0; i -= 4) dv.setInt32(dest + i, dv.getInt32(start + i, true), true);
        dv.setInt32(dest, dv.getInt32(start, true), true);
        if (term) buf[dest + len] = 10;
      } else {
        for (let i = len - 1; i >= 0; i--) buf[dest + i] = buf[start + i];
        if (term) buf[dest + len] = 10;
      }
    }
    term = 1;
    if (start === 0) break;
    end = start - 1;
  }
  return buf.subarray(dest);
}
try {
  const fd = openSync(inPath, "r");
  const n = fstatSync(fd).size;
  const wasmBytes = Buffer.from(
  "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" +
  "gAALQX8hBQsgBQs=" , "base64");
  const mod = new WebAssembly.Module(wasmBytes);
  let memory;
  const inst = new WebAssembly.Instance(mod, {
    env: {
      js_grow: (pages) => {
        try { return memory.grow(pages); } catch { return -1; }
      },
    },
  });
  memory = inst.exports.memory;
  const inOff = inst.exports.__heap_base.value;
  let size = 1024;
  while (size < n / 8 && size < 4194304) size <<= 1;
  let lsize = 1024;
  while (lsize < n / 32 && lsize < 2097152) lsize <<= 1;
  const heapBase = (inOff + n + 7) & ~7;
  const need = heapBase + 65792 + size * 8 + lsize * 13 + 65536;
  const curPages = memory.buffer.byteLength >> 16;
  const needPages = Math.ceil(need / 65536);
  if (needPages > curPages) memory.grow(needPages - curPages);
  const view = new Uint8Array(memory.buffer);
  let got = 0;
  while (got < n) {
    const r = readSync(fd, view, inOff + got, n - got, got);
    if (r <= 0) break;
    got += r;
  }
  closeSync(fd);
  const dest = inst.exports.dedup(inOff, got, heapBase, memory.buffer.byteLength);
  if (dest < 0) throw new Error("dedup allocation failed");
  writeFileSync(outPath, new Uint8Array(memory.buffer, inOff + dest, got - dest));
} catch {
  writeFileSync(outPath, dedupJS(readFileSync(inPath)));
}
