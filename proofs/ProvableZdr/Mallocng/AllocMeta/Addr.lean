import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Llama2c.Img.Evals166

/-!
# `__malloc_alloc_meta`: its RIP-relative operands

Each `(%rip)` operand of `alloc_meta` (instruction `k`, displacement `j`) is a word of `ctx` or
`libc.auxv`, by computation on the placement.
-/

namespace ProvableZdr.Mallocng.AM

open X86Proofs X86Proofs.VM ProvableZdr.Llama2c.Img

theorem rip38 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 163 + 11 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 38) =
      ctxAddr + BitVec.ofNat 64 0x10 := by decide +kernel

theorem rip37 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 161 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 37) =
      ctxAddr + BitVec.ofNat 64 0x10 := by decide +kernel

theorem rip36 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 158 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 36) =
      ctxAddr + BitVec.ofNat 64 0x38 := by decide +kernel

theorem rip34 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 151 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 34) =
      ctxAddr + BitVec.ofNat 64 0x398 := by decide +kernel

theorem rip32 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 148 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 32) =
      ctxAddr + BitVec.ofNat 64 0x398 := by decide +kernel

theorem rip31 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 138 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 31) =
      ctxAddr + BitVec.ofNat 64 0x398 := by decide +kernel

theorem rip27 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 120 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 27) =
      ctxAddr + BitVec.ofNat 64 0x0 := by decide +kernel

theorem rip28 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 121 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 28) =
      ctxAddr + BitVec.ofNat 64 0x40 := by decide +kernel

theorem rip29 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 123 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 29) =
      ctxAddr + BitVec.ofNat 64 0x40 := by decide +kernel

theorem rip30 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 125 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 30) =
      ctxAddr + BitVec.ofNat 64 0x40 := by decide +kernel

theorem rip24 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 114 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 24) =
      ctxAddr + BitVec.ofNat 64 0x28 := by decide +kernel

theorem rip25 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 115 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 25) =
      ctxAddr + BitVec.ofNat 64 0x48 := by decide +kernel

theorem rip26 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 116 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 26) =
      ctxAddr + BitVec.ofNat 64 0x40 := by decide +kernel

theorem rip21 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 107 + 8 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 21) =
      ctxAddr + BitVec.ofNat 64 0x30 := by decide +kernel

theorem rip22 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 108 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 22) =
      ctxAddr + BitVec.ofNat 64 0x48 := by decide +kernel

theorem rip23 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 109 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 23) =
      ctxAddr + BitVec.ofNat 64 0x28 := by decide +kernel

theorem rip19 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 92 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 19) =
      ctxAddr + BitVec.ofNat 64 0x30 := by decide +kernel

theorem rip17 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 88 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 17) =
      ctxAddr + BitVec.ofNat 64 0x28 := by decide +kernel

theorem rip18 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 89 + 11 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 18) =
      ctxAddr + BitVec.ofNat 64 0x398 := by decide +kernel

theorem rip16 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 77 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 16) =
      ctxAddr + BitVec.ofNat 64 0x398 := by decide +kernel

theorem rip15 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 74 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 15) =
      ctxAddr + BitVec.ofNat 64 0x28 := by decide +kernel

theorem rip13 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 64 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 13) =
      ctxAddr + BitVec.ofNat 64 0x48 := by decide +kernel

theorem rip12 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 61 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 12) =
      ctxAddr + BitVec.ofNat 64 0x28 := by decide +kernel

theorem rip10 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 55 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 10) =
      ctxAddr + BitVec.ofNat 64 0x20 := by decide +kernel

theorem rip11 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 58 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 11) =
      ctxAddr + BitVec.ofNat 64 0x18 := by decide +kernel

theorem rip9 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 53 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 9) =
      ctxAddr + BitVec.ofNat 64 0x18 := by decide +kernel

theorem rip8 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 50 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 8) =
      ctxAddr + BitVec.ofNat 64 0x20 := by decide +kernel

theorem rip6 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 46 + 10 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 6) =
      ctxAddr + BitVec.ofNat 64 0x8 := by decide +kernel

theorem rip7 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 48 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 7) =
      ctxAddr + BitVec.ofNat 64 0x0 := by decide +kernel

theorem rip5 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 44 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 5) =
      libcAuxvAddr := by decide +kernel

theorem rip3 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 28 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 3) =
      libcAuxvAddr := by decide +kernel

theorem rip2 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 17 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 2) =
      ctxAddr + BitVec.ofNat 64 0x10 := by decide +kernel

theorem rip1 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 7 + 7 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 1) =
      ctxAddr + BitVec.ofNat 64 0x10 := by decide +kernel

theorem rip0 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 4 + 6 +
    BitVec.signExtend 64 (place___malloc_alloc_meta.rel32 Fn.__malloc_alloc_meta.code 0) =
      ctxAddr + BitVec.ofNat 64 0x8 := by decide +kernel

end ProvableZdr.Mallocng.AM
