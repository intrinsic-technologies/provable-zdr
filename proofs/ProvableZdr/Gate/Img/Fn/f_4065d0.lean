/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_4065d0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x80, 0x3F, 0x00, 0x74, 0x01, 0xC3, 0xC6, 0x47, 0x21, 0x00, 0xC6, 0x47, 0x22, 0x00, 0xC6, 0x47,
    0x23, 0x00, 0xC6, 0x47, 0x24, 0x00, 0xC6, 0x47, 0x25, 0x00, 0xC6, 0x47, 0x26, 0x00, 0xC6, 0x47,
    0x27, 0x00, 0xC6, 0x47, 0x28, 0x00, 0xC6, 0x47, 0x29, 0x00, 0xC6, 0x47, 0x2A, 0x00, 0xC6, 0x47,
    0x2B, 0x00, 0xC6, 0x47, 0x2C, 0x00, 0xC6, 0x47, 0x2D, 0x00, 0xC6, 0x47, 0x2E, 0x00, 0xC6, 0x47,
    0x2F, 0x00, 0xC6, 0x47, 0x30, 0x00, 0xC6, 0x47, 0x31, 0x00, 0xC6, 0x47, 0x32, 0x00, 0xC6, 0x47,
    0x33, 0x00, 0xC6, 0x47, 0x34, 0x00, 0xC6, 0x47, 0x35, 0x00, 0xC6, 0x47, 0x36, 0x00, 0xC6, 0x47,
    0x37, 0x00, 0xC6, 0x47, 0x38, 0x00, 0xC6, 0x47, 0x39, 0x00, 0xC6, 0x47, 0x3A, 0x00, 0xC6, 0x47,
    0x3B, 0x00, 0xC6, 0x47, 0x3C, 0x00, 0xC6, 0x47, 0x01, 0x00, 0xC6, 0x47, 0x02, 0x00, 0xC6, 0x47,
    0x03, 0x00, 0xC6, 0x47, 0x04, 0x00, 0xC6, 0x47, 0x05, 0x00, 0xC6, 0x47, 0x06, 0x00, 0xC6, 0x47,
    0x07, 0x00, 0xC6, 0x47, 0x08, 0x00, 0xC6, 0x47, 0x09, 0x00, 0xC6, 0x47, 0x0A, 0x00, 0xC6, 0x47,
    0x0B, 0x00, 0xC6, 0x47, 0x0C, 0x00, 0xC6, 0x47, 0x0D, 0x00, 0xC6, 0x47, 0x0E, 0x00, 0xC6, 0x47,
    0x0F, 0x00, 0xC6, 0x47, 0x10, 0x00, 0xC6, 0x47, 0x11, 0x00, 0xC6, 0x47, 0x12, 0x00, 0xC6, 0x47,
    0x13, 0x00, 0xC6, 0x47, 0x14, 0x00, 0xC6, 0x47, 0x15, 0x00, 0xC6, 0x47, 0x16, 0x00, 0xC6, 0x47,
    0x17, 0x00, 0xC6, 0x47, 0x18, 0x00, 0xC6, 0x47, 0x19, 0x00, 0xC6, 0x47, 0x1A, 0x00, 0xC6, 0x47,
    0x1B, 0x00, 0xC6, 0x47, 0x1C, 0x00, 0xC6, 0x47, 0x1D, 0x00, 0xC6, 0x47, 0x1E, 0x00, 0xC6, 0x47,
    0x1F, 0x00, 0xC6, 0x47, 0x20, 0x00, 0xC3]
  instrs := [(0x0, 3), (0x3, 2), (0x5, 1), (0x6, 4), (0xa, 4), (0xe, 4), (0x12, 4), (0x16, 4),
    (0x1a, 4), (0x1e, 4), (0x22, 4), (0x26, 4), (0x2a, 4), (0x2e, 4), (0x32, 4), (0x36, 4),
    (0x3a, 4), (0x3e, 4), (0x42, 4), (0x46, 4), (0x4a, 4), (0x4e, 4), (0x52, 4), (0x56, 4),
    (0x5a, 4), (0x5e, 4), (0x62, 4), (0x66, 4), (0x6a, 4), (0x6e, 4), (0x72, 4), (0x76, 4),
    (0x7a, 4), (0x7e, 4), (0x82, 4), (0x86, 4), (0x8a, 4), (0x8e, 4), (0x92, 4), (0x96, 4),
    (0x9a, 4), (0x9e, 4), (0xa2, 4), (0xa6, 4), (0xaa, 4), (0xae, 4), (0xb2, 4), (0xb6, 4),
    (0xba, 4), (0xbe, 4), (0xc2, 4), (0xc6, 4), (0xca, 4), (0xce, 4), (0xd2, 4), (0xd6, 4),
    (0xda, 4), (0xde, 4), (0xe2, 4), (0xe6, 4), (0xea, 4), (0xee, 4), (0xf2, 4), (0xf6, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x6 (.node 0x16 (.node 0x36 (.node 0x76
    (.node 0xf6 .nil .nil) .nil) (.node 0xb6 .nil .nil)) (.node 0x56 (.node 0x96 .nil .nil)
    (.node 0xd6 .nil .nil))) (.node 0x26 (.node 0x46 (.node 0x86 .nil .nil)
    (.node 0xc6 .nil .nil)) (.node 0x66 (.node 0xa6 .nil .nil) (.node 0xe6 .nil .nil))))
    (.node 0xe (.node 0x1e (.node 0x3e (.node 0x7e .nil .nil) (.node 0xbe .nil .nil)) (.node 0x5e
    (.node 0x9e .nil .nil) (.node 0xde .nil .nil))) (.node 0x2e (.node 0x4e (.node 0x8e .nil .nil)
    (.node 0xce .nil .nil)) (.node 0x6e (.node 0xae .nil .nil) (.node 0xee .nil .nil)))))
    (.node 0x5 (.node 0xa (.node 0x1a (.node 0x3a (.node 0x7a .nil .nil) (.node 0xba .nil .nil))
    (.node 0x5a (.node 0x9a .nil .nil) (.node 0xda .nil .nil))) (.node 0x2a (.node 0x4a
    (.node 0x8a .nil .nil) (.node 0xca .nil .nil)) (.node 0x6a (.node 0xaa .nil .nil)
    (.node 0xea .nil .nil)))) (.node 0x12 (.node 0x22 (.node 0x42 (.node 0x82 .nil .nil)
    (.node 0xc2 .nil .nil)) (.node 0x62 (.node 0xa2 .nil .nil) (.node 0xe2 .nil .nil)))
    (.node 0x32 (.node 0x52 (.node 0x92 .nil .nil) (.node 0xd2 .nil .nil)) (.node 0x72
    (.node 0xb2 .nil .nil) (.node 0xf2 .nil .nil))))))
  firsts := (.node 0x0 (.node 0x2 .nil .nil) (.node 0x3 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def counts_b2_3 : List Nat := [3]

noncomputable def counts_b2_2 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ counts_b2_3

noncomputable def counts_b2_1 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ counts_b2_2

noncomputable def counts_b2 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ counts_b2_1

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [3] .nil .nil) (.node counts_b2 .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff .nil .nil) (.node 0x6c00807fc0ffff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2_3 (π : Placement) : Body LinuxUser.KernelData 115 :=
  .letOp (n := 115) (.out (π.pc code 63) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 116) (.out (π.pc code 63) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 117) (.exec (π.pc code 63) (ForAllInputs (DataRetPre (π.pc code 63))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 116), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 118) (some ⟨115, by decide⟩)))))

@[cfg_block] noncomputable def b2_2 (π : Placement) : Body LinuxUser.KernelData 95 :=
  .letOp (n := 95) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.base 7 (.d8 0xd)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 43) (.base 7 (.d8 0xd)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 96) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 7 (.d8 0xe)) s ((π.pc code 44) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 44) (.base 7 (.d8 0xe)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 97) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.base 7 (.d8 0xf)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 45) (.base 7 (.d8 0xf)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 98) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 46) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 46) (.base 7 (.d8 0x10)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 99) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 7 (.d8 0x11)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 47) (.base 7 (.d8 0x11)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 100) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.base 7 (.d8 0x12)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 48) (.base 7 (.d8 0x12)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 101) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.base 7 (.d8 0x13)) s ((π.pc code 49) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 49) (.base 7 (.d8 0x13)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 102) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.base 7 (.d8 0x14)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 50) (.base 7 (.d8 0x14)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 103) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.base 7 (.d8 0x15)) s ((π.pc code 51) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 51) (.base 7 (.d8 0x15)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 104) (.exec (π.pc code 52) (ForAllInputs (DataStorePre (π.pc code 52) (fun s => AddrMode.addr (.base 7 (.d8 0x16)) s ((π.pc code 52) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 52) (.base 7 (.d8 0x16)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 105) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 7 (.d8 0x17)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 53) (.base 7 (.d8 0x17)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 106) (.exec (π.pc code 54) (ForAllInputs (DataStorePre (π.pc code 54) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 54) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 54) (.base 7 (.d8 0x18)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 107) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.base 7 (.d8 0x19)) s ((π.pc code 55) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 55) (.base 7 (.d8 0x19)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 108) (.exec (π.pc code 56) (ForAllInputs (DataStorePre (π.pc code 56) (fun s => AddrMode.addr (.base 7 (.d8 0x1a)) s ((π.pc code 56) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 56) (.base 7 (.d8 0x1a)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 109) (.exec (π.pc code 57) (ForAllInputs (DataStorePre (π.pc code 57) (fun s => AddrMode.addr (.base 7 (.d8 0x1b)) s ((π.pc code 57) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 57) (.base 7 (.d8 0x1b)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 110) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.base 7 (.d8 0x1c)) s ((π.pc code 58) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 58) (.base 7 (.d8 0x1c)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 111) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 7 (.d8 0x1d)) s ((π.pc code 59) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 59) (.base 7 (.d8 0x1d)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 112) (.exec (π.pc code 60) (ForAllInputs (DataStorePre (π.pc code 60) (fun s => AddrMode.addr (.base 7 (.d8 0x1e)) s ((π.pc code 60) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 60) (.base 7 (.d8 0x1e)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 113) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.base 7 (.d8 0x1f)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 61) (.base 7 (.d8 0x1f)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 114) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 62) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 62) (.base 7 (.d8 0x20)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (b2_3 π))))))))))))))))))))

@[cfg_block] noncomputable def b2_1 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 7 (.d8 0x35)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 23) (.base 7 (.d8 0x35)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 76) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 7 (.d8 0x36)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 24) (.base 7 (.d8 0x36)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 77) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 7 (.d8 0x37)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 25) (.base 7 (.d8 0x37)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 78) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 26) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 26) (.base 7 (.d8 0x38)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 79) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 7 (.d8 0x39)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 27) (.base 7 (.d8 0x39)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 80) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.base 7 (.d8 0x3a)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 28) (.base 7 (.d8 0x3a)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 81) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 7 (.d8 0x3b)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 29) (.base 7 (.d8 0x3b)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 82) (.exec (π.pc code 30) (ForAllInputs (DataStorePre (π.pc code 30) (fun s => AddrMode.addr (.base 7 (.d8 0x3c)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 30) (.base 7 (.d8 0x3c)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 83) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 7 (.d8 0x1)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 31) (.base 7 (.d8 0x1)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 84) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 7 (.d8 0x2)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 32) (.base 7 (.d8 0x2)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 85) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.base 7 (.d8 0x3)) s ((π.pc code 33) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 33) (.base 7 (.d8 0x3)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 86) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.base 7 (.d8 0x4)) s ((π.pc code 34) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 34) (.base 7 (.d8 0x4)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 87) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.base 7 (.d8 0x5)) s ((π.pc code 35) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 35) (.base 7 (.d8 0x5)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 88) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.base 7 (.d8 0x6)) s ((π.pc code 36) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 36) (.base 7 (.d8 0x6)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 89) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.base 7 (.d8 0x7)) s ((π.pc code 37) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 37) (.base 7 (.d8 0x7)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 90) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 38) (.base 7 (.d8 0x8)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 91) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 7 (.d8 0x9)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 39) (.base 7 (.d8 0x9)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 92) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 7 (.d8 0xa)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 40) (.base 7 (.d8 0xa)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 93) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 7 (.d8 0xb)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 41) (.base 7 (.d8 0xb)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 94) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 7 (.d8 0xc)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 42) (.base 7 (.d8 0xc)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (b2_2 π))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 3) (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d8 0x21)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 3) (.base 7 (.d8 0x21)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x22)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 4) (.base 7 (.d8 0x22)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x23)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 5) (.base 7 (.d8 0x23)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 6) (ForAllInputs (DataStorePre (π.pc code 6) (fun s => AddrMode.addr (.base 7 (.d8 0x24)) s ((π.pc code 6) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 6) (.base 7 (.d8 0x24)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.base 7 (.d8 0x25)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 7) (.base 7 (.d8 0x25)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0x26)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 8) (.base 7 (.d8 0x26)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.base 7 (.d8 0x27)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 9) (.base 7 (.d8 0x27)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 10) (.base 7 (.d8 0x28)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x29)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 11) (.base 7 (.d8 0x29)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.base 7 (.d8 0x2a)) s ((π.pc code 12) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 12) (.base 7 (.d8 0x2a)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d8 0x2b)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 13) (.base 7 (.d8 0x2b)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 7 (.d8 0x2c)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 14) (.base 7 (.d8 0x2c)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 7 (.d8 0x2d)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 15) (.base 7 (.d8 0x2d)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 7 (.d8 0x2e)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 16) (.base 7 (.d8 0x2e)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 7 (.d8 0x2f)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 17) (.base 7 (.d8 0x2f)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.base 7 (.d8 0x30)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 18) (.base 7 (.d8 0x30)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 7 (.d8 0x31)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 19) (.base 7 (.d8 0x31)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.base 7 (.d8 0x32)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 20) (.base 7 (.d8 0x32)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.base 7 (.d8 0x33)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 21) (.base 7 (.d8 0x33)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 7 (.d8 0x34)) s ((π.pc code 22) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 22) (.base 7 (.d8 0x34)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (b2_1 π))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 2) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 2) (ForAllInputs (DataRetPre (π.pc code 2))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (cmpM8Imm8Effect (π.pc code 0) 3 (.base 7 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 0) 3 (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_4065d0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4065d0 : Nat := 0
noncomputable abbrev block_0x4065d5 : Nat := 1
noncomputable abbrev block_0x4065d6 : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_4065d0
