/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.pop_arg

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x83, 0xEE, 0x09, 0x48, 0x89, 0xD0, 0x83, 0xFE, 0x11, 0x0F, 0x87, 0x64, 0x01, 0x00, 0x00, 0x48,
    0x8D, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0x14, 0xB1, 0x48, 0x01, 0xCA, 0xFF, 0xE2, 0x8B,
    0x10, 0x83, 0xFA, 0x2F, 0x77, 0x12, 0x89, 0xD1, 0x83, 0xC2, 0x08, 0x48, 0x03, 0x48, 0x10, 0x89,
    0x10, 0x48, 0x63, 0x01, 0x48, 0x89, 0x07, 0xC3, 0x48, 0x8B, 0x48, 0x08, 0x48, 0x8D, 0x51, 0x08,
    0x48, 0x89, 0x50, 0x08, 0xEB, 0xEB, 0x8B, 0x10, 0x83, 0xFA, 0x2F, 0x77, 0x11, 0x89, 0xD1, 0x83,
    0xC2, 0x08, 0x48, 0x03, 0x48, 0x10, 0x89, 0x10, 0x8B, 0x01, 0x48, 0x89, 0x07, 0xC3, 0x48, 0x8B,
    0x48, 0x08, 0x48, 0x8D, 0x51, 0x08, 0x48, 0x89, 0x50, 0x08, 0xEB, 0xEC, 0x8B, 0x10, 0x83, 0xFA,
    0x2F, 0x77, 0x13, 0x89, 0xD1, 0x83, 0xC2, 0x08, 0x48, 0x03, 0x48, 0x10, 0x89, 0x10, 0x48, 0x0F,
    0xBF, 0x01, 0x48, 0x89, 0x07, 0xC3, 0x48, 0x8B, 0x48, 0x08, 0x48, 0x8D, 0x51, 0x08, 0x48, 0x89,
    0x50, 0x08, 0xEB, 0xEA, 0x8B, 0x10, 0x83, 0xFA, 0x2F, 0x77, 0x12, 0x89, 0xD1, 0x83, 0xC2, 0x08,
    0x48, 0x03, 0x48, 0x10, 0x89, 0x10, 0x0F, 0xB7, 0x01, 0x48, 0x89, 0x07, 0xC3, 0x48, 0x8B, 0x48,
    0x08, 0x48, 0x8D, 0x51, 0x08, 0x48, 0x89, 0x50, 0x08, 0xEB, 0xEB, 0x8B, 0x10, 0x83, 0xFA, 0x2F,
    0x77, 0x13, 0x89, 0xD1, 0x83, 0xC2, 0x08, 0x48, 0x03, 0x48, 0x10, 0x89, 0x10, 0x48, 0x0F, 0xBE,
    0x01, 0x48, 0x89, 0x07, 0xC3, 0x48, 0x8B, 0x48, 0x08, 0x48, 0x8D, 0x51, 0x08, 0x48, 0x89, 0x50,
    0x08, 0xEB, 0xEA, 0x8B, 0x10, 0x83, 0xFA, 0x2F, 0x77, 0x12, 0x89, 0xD1, 0x83, 0xC2, 0x08, 0x48,
    0x03, 0x48, 0x10, 0x89, 0x10, 0x0F, 0xB6, 0x01, 0x48, 0x89, 0x07, 0xC3, 0x48, 0x8B, 0x48, 0x08,
    0x48, 0x8D, 0x51, 0x08, 0x48, 0x89, 0x50, 0x08, 0xEB, 0xEB, 0x8B, 0x10, 0x83, 0xFA, 0x2F, 0x77,
    0x12, 0x89, 0xD1, 0x83, 0xC2, 0x08, 0x48, 0x03, 0x48, 0x10, 0x89, 0x10, 0x48, 0x8B, 0x01, 0x48,
    0x89, 0x07, 0xC3, 0x48, 0x8B, 0x48, 0x08, 0x48, 0x8D, 0x51, 0x08, 0x48, 0x89, 0x50, 0x08, 0xEB,
    0xEB, 0x8B, 0x50, 0x04, 0x81, 0xFA, 0xAF, 0x00, 0x00, 0x00, 0x77, 0x11, 0x89, 0xD1, 0x83, 0xC2,
    0x10, 0x48, 0x03, 0x48, 0x10, 0x89, 0x50, 0x04, 0xDD, 0x01, 0xDB, 0x3F, 0xC3, 0x48, 0x8B, 0x48,
    0x08, 0x48, 0x8D, 0x51, 0x08, 0x48, 0x89, 0x50, 0x08, 0xEB, 0xED, 0x48, 0x8B, 0x48, 0x08, 0x48,
    0x8D, 0x51, 0x0F, 0x48, 0x83, 0xE2, 0xF0, 0x48, 0x8D, 0x4A, 0x10, 0x48, 0x89, 0x48, 0x08, 0xDB,
    0x2A, 0xDB, 0x3F, 0xC3]
  instrs := [(0x0, 3), (0x3, 3), (0x6, 3), (0x9, 6), (0xf, 7), (0x16, 4), (0x1a, 3), (0x1d, 2),
    (0x1f, 2), (0x21, 3), (0x24, 2), (0x26, 2), (0x28, 3), (0x2b, 4), (0x2f, 2), (0x31, 3),
    (0x34, 3), (0x37, 1), (0x38, 4), (0x3c, 4), (0x40, 4), (0x44, 2), (0x46, 2), (0x48, 3),
    (0x4b, 2), (0x4d, 2), (0x4f, 3), (0x52, 4), (0x56, 2), (0x58, 2), (0x5a, 3), (0x5d, 1),
    (0x5e, 4), (0x62, 4), (0x66, 4), (0x6a, 2), (0x6c, 2), (0x6e, 3), (0x71, 2), (0x73, 2),
    (0x75, 3), (0x78, 4), (0x7c, 2), (0x7e, 4), (0x82, 3), (0x85, 1), (0x86, 4), (0x8a, 4),
    (0x8e, 4), (0x92, 2), (0x94, 2), (0x96, 3), (0x99, 2), (0x9b, 2), (0x9d, 3), (0xa0, 4),
    (0xa4, 2), (0xa6, 3), (0xa9, 3), (0xac, 1), (0xad, 4), (0xb1, 4), (0xb5, 4), (0xb9, 2),
    (0xbb, 2), (0xbd, 3), (0xc0, 2), (0xc2, 2), (0xc4, 3), (0xc7, 4), (0xcb, 2), (0xcd, 4),
    (0xd1, 3), (0xd4, 1), (0xd5, 4), (0xd9, 4), (0xdd, 4), (0xe1, 2), (0xe3, 2), (0xe5, 3),
    (0xe8, 2), (0xea, 2), (0xec, 3), (0xef, 4), (0xf3, 2), (0xf5, 3), (0xf8, 3), (0xfb, 1),
    (0xfc, 4), (0x100, 4), (0x104, 4), (0x108, 2), (0x10a, 2), (0x10c, 3), (0x10f, 2), (0x111, 2),
    (0x113, 3), (0x116, 4), (0x11a, 2), (0x11c, 3), (0x11f, 3), (0x122, 1), (0x123, 4), (0x127, 4),
    (0x12b, 4), (0x12f, 2), (0x131, 3), (0x134, 6), (0x13a, 2), (0x13c, 2), (0x13e, 3), (0x141, 4),
    (0x145, 3), (0x148, 2), (0x14a, 2), (0x14d, 4), (0x151, 4), (0x155, 4), (0x159, 2), (0x15b, 4),
    (0x15f, 4), (0x163, 4), (0x167, 4), (0x16b, 4), (0x16f, 2), (0x173, 1)]
  relocs := [⟨0x12, .pc32, ".rodata", 2724⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x1d (.node 0x31 (.node 0x5d
    (.node 0xb9 .nil .nil) (.node 0x111 .nil .nil)) (.node 0x8a (.node 0xe5 .nil .nil)
    (.node 0x141 .nil .nil))) (.node 0x48 (.node 0x73 (.node 0xcd .nil .nil)
    (.node 0x127 .nil .nil)) (.node 0xa0 (.node 0xfb .nil .nil) (.node 0x15b .nil .nil))))
    (.node 0x26 (.node 0x3c (.node 0x6a (.node 0xc2 .nil .nil) (.node 0x11c .nil .nil))
    (.node 0x96 (.node 0xef .nil .nil) (.node 0x14d .nil .nil))) (.node 0x52 (.node 0x7e
    (.node 0xd9 .nil .nil) (.node 0x134 .nil .nil)) (.node 0xac (.node 0x108 .nil .nil)
    (.node 0x16b .nil .nil))))) (.node 0x16 (.node 0x21 (.node 0x37 (.node 0x62
    (.node 0xbd .nil .nil) (.node 0x116 .nil .nil)) (.node 0x92 (.node 0xea .nil .nil)
    (.node 0x148 .nil .nil))) (.node 0x4d (.node 0x78 (.node 0xd4 .nil .nil)
    (.node 0x12f .nil .nil)) (.node 0xa6 (.node 0x100 .nil .nil) (.node 0x163 .nil .nil))))
    (.node 0x2b (.node 0x44 (.node 0x6e (.node 0xc7 .nil .nil) (.node 0x122 .nil .nil))
    (.node 0x9b (.node 0xf5 .nil .nil) (.node 0x155 .nil .nil))) (.node 0x58 (.node 0x85
    (.node 0xe1 .nil .nil) (.node 0x13c .nil .nil)) (.node 0xb1 (.node 0x10c .nil .nil)
    (.node 0x173 .nil .nil)))))) (.node 0x6 (.node 0xf (.node 0x1f (.node 0x34 (.node 0x5e
    (.node 0xbb .nil .nil) (.node 0x113 .nil .nil)) (.node 0x8e (.node 0xe8 .nil .nil)
    (.node 0x145 .nil .nil))) (.node 0x4b (.node 0x75 (.node 0xd1 .nil .nil)
    (.node 0x12b .nil .nil)) (.node 0xa4 (.node 0xfc .nil .nil) (.node 0x15f .nil .nil))))
    (.node 0x28 (.node 0x40 (.node 0x6c (.node 0xc4 .nil .nil) (.node 0x11f .nil .nil))
    (.node 0x99 (.node 0xf3 .nil .nil) (.node 0x151 .nil .nil))) (.node 0x56 (.node 0x82
    (.node 0xdd .nil .nil) (.node 0x13a .nil .nil)) (.node 0xad (.node 0x10a .nil .nil)
    (.node 0x16f .nil .nil))))) (.node 0x1a (.node 0x24 (.node 0x38 (.node 0x66
    (.node 0xc0 .nil .nil) (.node 0x11a .nil .nil)) (.node 0x94 (.node 0xec .nil .nil)
    (.node 0x14a .nil .nil))) (.node 0x4f (.node 0x7c (.node 0xd5 .nil .nil)
    (.node 0x131 .nil .nil)) (.node 0xa9 (.node 0x104 .nil .nil) (.node 0x167 .nil .nil))))
    (.node 0x2f (.node 0x46 (.node 0x71 (.node 0xcb .nil .nil) (.node 0x123 .nil .nil))
    (.node 0x9d (.node 0xf8 .nil .nil) (.node 0x159 .nil .nil))) (.node 0x5a (.node 0x86
    (.node 0xe3 .nil .nil) (.node 0x13e .nil .nil)) (.node 0xb5 (.node 0x10f .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x4 (.node 0xb (.node 0x19 (.node 0x35 (.node 0x6d .nil .nil) .nil)
    (.node 0x51 .nil .nil)) (.node 0x27 (.node 0x43 (.node 0x7d .nil .nil) .nil)
    (.node 0x5f .nil .nil))) (.node 0x12 (.node 0x20 (.node 0x3c (.node 0x73 .nil .nil) .nil)
    (.node 0x58 .nil .nil)) (.node 0x2e (.node 0x4a .nil .nil) (.node 0x66 .nil .nil))))
    (.node 0x8 (.node 0xf (.node 0x1d (.node 0x39 (.node 0x71 .nil .nil) .nil)
    (.node 0x55 .nil .nil)) (.node 0x2b (.node 0x47 .nil .nil) (.node 0x63 .nil .nil)))
    (.node 0x16 (.node 0x24 (.node 0x40 (.node 0x77 .nil .nil) .nil) (.node 0x5c .nil .nil))
    (.node 0x32 (.node 0x4e .nil .nil) (.node 0x6a .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 3, 1] (.node [2, 2, 2, 2] (.node [2, 2, 2, 1] (.node [2, 2, 2, 1]
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 1] .nil .nil))
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 1] (.node [3] .nil .nil) .nil)
    (.node [2, 2, 2, 1] .nil .nil))) (.node [2, 2, 1, 0] (.node [2, 2, 1, 0] (.node [2, 2, 1, 0]
    (.node [2, 2, 1, 0] .nil .nil) .nil) (.node [2, 2, 1, 0] .nil .nil)) (.node [2, 2, 1, 0]
    (.node [2, 2, 1, 0] .nil .nil) (.node [2, 2, 1, 0] .nil .nil)))) (.node [2, 3, 1]
    (.node [2, 1, 3] (.node [2, 1, 3] (.node [2, 1, 3] (.node [1, 1] .nil .nil) .nil)
    (.node [2, 1, 3] .nil .nil)) (.node [2, 1, 3] (.node [2, 1, 3] .nil .nil)
    (.node [2, 1, 3] .nil .nil))) (.node [2, 3, 1] (.node [2, 3, 1] (.node [2, 3, 1]
    (.node [2, 2, 2, 2, 1, 1] .nil .nil) .nil) (.node [2, 3, 1] .nil .nil)) (.node [2, 3, 1]
    (.node [2, 3, 1] .nil .nil) (.node [2, 3, 1] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0fffd (.node 0xdff0000000005 .nil .nil) .nil)
    (.node 0x6dff81ffc0fffd .nil .nil)) (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0fffd .nil .nil)))
    (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fff9
    (.node 0xdff0000000001 .nil .nil) .nil) (.node 0x6dff81ffc0fff9 .nil .nil))
    (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fff9 .nil .nil)
    (.node 0x6dff81ffc0fff9 .nil .nil)))) (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0xdff0000000002 .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil))) (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fff9
    (.node 0x6dff81ffc0fff9 (.node 0x1 .nil .nil) .nil) (.node 0x6dff81ffc0fff9 .nil .nil))
    (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fff9 .nil .nil) (.node 0xdff0000000001 .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 125) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 125) (ForAllInputs (DataRetPre (π.pc code 125))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 119) (movR64M64Effect (π.pc code 119) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 119) (ForAllInputs (DataLoadPre (π.pc code 119) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 119) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 119) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 120) (leaR64Effect (π.pc code 120) 2 (.base 1 (.d8 0xf))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (leaR64Effect (π.pc code 120) 2 (.base 1 (.d8 0xf))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 121) (andR64Imm8Effect (π.pc code 121) 2 0xf0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (andR64Imm8Effect (π.pc code 121) 2 0xf0) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 122) (leaR64Effect (π.pc code 122) 1 (.base 2 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (leaR64Effect (π.pc code 122) 1 (.base 2 (.d8 0x10))) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 123) (ForAllInputs (DataStorePre (π.pc code 123) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 123) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 123) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[61, 0]
    (cutBlock (π.pc code 124))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (movR64M64Effect (π.pc code 115) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 115) (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 115) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 115) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 116) (leaR64Effect (π.pc code 116) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (leaR64Effect (π.pc code 116) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 117) (ForAllInputs (DataStorePre (π.pc code 117) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 117) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 117) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 55), (2, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] 60⟩))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 113) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 113) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 113) + BitVec.ofNat 64 2)) 8))) (fld64Effect (π.pc code 113) 2 (.base 1 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 1] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 1]
    (cutBlock (π.pc code 114))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (movR32R32Effect (π.pc code 109) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR32R32Effect (π.pc code 109) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 110) (addR32Imm8Effect (π.pc code 110) 3 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (addR32Imm8Effect (π.pc code 110) 3 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 111) (addR64M64Effect (π.pc code 111) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 111) (ForAllInputs (DataLoadPre (π.pc code 111) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 111) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 111) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 112) (ForAllInputs (DataStorePre (π.pc code 112) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 112) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 112) 2 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 59), (2, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] 62⟩))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movR32M32LowEffect (π.pc code 106) 2 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 106) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 106) 2 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 107) (cmpR32Imm32Effect (π.pc code 107) 6 2 0xaf) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 107) (cmpR32Imm32Effect (π.pc code 107) 6 2 0xaf) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (cmpR32Imm32Effect (π.pc code 107) 6 2 0xaf) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 33, RegMap.args [(0, 0), (2, 55), (16, 57), (19, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] 61⟩ ⟨.local 31, RegMap.args [(0, 0), (2, 55), (16, 57), (19, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] 61⟩)))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 102) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 102) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 103) (leaR64Effect (π.pc code 103) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (leaR64Effect (π.pc code 103) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 104) (ForAllInputs (DataStorePre (π.pc code 104) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 104) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 104) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (movR64M64Effect (π.pc code 99) 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 99) (ForAllInputs (DataLoadPre (π.pc code 99) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 99) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 99) 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 100) (ForAllInputs (DataStorePre (π.pc code 100) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 100) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 100) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 101) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 101) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 101) (ForAllInputs (DataRetPre (π.pc code 101))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (movR32R32Effect (π.pc code 95) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (movR32R32Effect (π.pc code 95) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 96) (addR32Imm8Effect (π.pc code 96) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (addR32Imm8Effect (π.pc code 96) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 97) (addR64M64Effect (π.pc code 97) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 97) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 97) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 98) (ForAllInputs (DataStorePre (π.pc code 98) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 98) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 98) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (movR32M32LowEffect (π.pc code 92) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 92) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 92) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 29, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 27, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (movR64M64Effect (π.pc code 88) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 88) (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 88) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 88) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 89) (leaR64Effect (π.pc code 89) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR64Effect (π.pc code 89) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 90) (ForAllInputs (DataStorePre (π.pc code 90) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 90) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 90) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (movzxR32M8Effect (π.pc code 85) 3 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 85) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 85) 3 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 86) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 86) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 87) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 87) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 87) (ForAllInputs (DataRetPre (π.pc code 87))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (movR32R32Effect (π.pc code 81) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movR32R32Effect (π.pc code 81) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 82) (addR32Imm8Effect (π.pc code 82) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (addR32Imm8Effect (π.pc code 82) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 83) (addR64M64Effect (π.pc code 83) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 83) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 83) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 84) (ForAllInputs (DataStorePre (π.pc code 84) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 84) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 84) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (movR32M32LowEffect (π.pc code 78) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 78) (ForAllInputs (DataLoadPre (π.pc code 78) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 78) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 78) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR32Imm8Effect (π.pc code 79) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 25, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 23, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movR64M64Effect (π.pc code 74) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 74) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 74) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 75) (leaR64Effect (π.pc code 75) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (leaR64Effect (π.pc code 75) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 76) (ForAllInputs (DataStorePre (π.pc code 76) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 76) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 76) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (movsxR64M8Effect (π.pc code 71) 4 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 71) (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 71) + BitVec.ofNat 64 4)) 1)) (movsxR64M8Effect (π.pc code 71) 4 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 72) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 72) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 73) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 73) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 73) (ForAllInputs (DataRetPre (π.pc code 73))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movR32R32Effect (π.pc code 67) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movR32R32Effect (π.pc code 67) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 68) (addR32Imm8Effect (π.pc code 68) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (addR32Imm8Effect (π.pc code 68) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 69) (addR64M64Effect (π.pc code 69) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 69) (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 69) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 69) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 70) (ForAllInputs (DataStorePre (π.pc code 70) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 70) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 70) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movR32M32LowEffect (π.pc code 64) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 64) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 64) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 65) (cmpR32Imm8Effect (π.pc code 65) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 65) (cmpR32Imm8Effect (π.pc code 65) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpR32Imm8Effect (π.pc code 65) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 21, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 19, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (movR64M64Effect (π.pc code 60) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 60) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 60) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 61) (leaR64Effect (π.pc code 61) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (leaR64Effect (π.pc code 61) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 62) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 62) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movzxR32M16Effect (π.pc code 57) 3 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 57) + BitVec.ofNat 64 3)) 2)) (movzxR32M16Effect (π.pc code 57) 3 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 58) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 58) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 59) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 59) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 59) (ForAllInputs (DataRetPre (π.pc code 59))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR32R32Effect (π.pc code 53) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32R32Effect (π.pc code 53) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 54) (addR32Imm8Effect (π.pc code 54) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (addR32Imm8Effect (π.pc code 54) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 55) (addR64M64Effect (π.pc code 55) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 55) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 55) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 56) (ForAllInputs (DataStorePre (π.pc code 56) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 56) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 56) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movR32M32LowEffect (π.pc code 50) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 50) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 50) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 51) (cmpR32Imm8Effect (π.pc code 51) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 51) (cmpR32Imm8Effect (π.pc code 51) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpR32Imm8Effect (π.pc code 51) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 17, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 15, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 46) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 46) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 47) (leaR64Effect (π.pc code 47) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (leaR64Effect (π.pc code 47) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 48) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movsxR64M16Effect (π.pc code 43) 4 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 43) + BitVec.ofNat 64 4)) 2)) (movsxR64M16Effect (π.pc code 43) 4 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 44) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 44) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 45) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 45) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 45) (ForAllInputs (DataRetPre (π.pc code 45))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR32R32Effect (π.pc code 39) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR32R32Effect (π.pc code 39) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 40) (addR32Imm8Effect (π.pc code 40) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (addR32Imm8Effect (π.pc code 40) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 41) (addR64M64Effect (π.pc code 41) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 41) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 42) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 42) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (movR32M32LowEffect (π.pc code 36) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 36) (ForAllInputs (DataLoadPre (π.pc code 36) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 36) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 36) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 37) (cmpR32Imm8Effect (π.pc code 37) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 37) (cmpR32Imm8Effect (π.pc code 37) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (cmpR32Imm8Effect (π.pc code 37) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 11, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR64M64Effect (π.pc code 32) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 32) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 33) (leaR64Effect (π.pc code 33) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (leaR64Effect (π.pc code 33) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 34) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 34) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR32M32LowEffect (π.pc code 29) 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 29) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 29) 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 30) (ForAllInputs (DataStorePre (π.pc code 30) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 30) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 30) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 31) (ForAllInputs (DataRetPre (π.pc code 31))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR32R32Effect (π.pc code 25) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32R32Effect (π.pc code 25) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 26) (addR32Imm8Effect (π.pc code 26) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR32Imm8Effect (π.pc code 26) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 27) (addR64M64Effect (π.pc code 27) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 27) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 28) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 28) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR32M32LowEffect (π.pc code 22) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 22) (ForAllInputs (DataLoadPre (π.pc code 22) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 22) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 22) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 23) (cmpR32Imm8Effect (π.pc code 23) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 23) (cmpR32Imm8Effect (π.pc code 23) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpR32Imm8Effect (π.pc code 23) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 9, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 7, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 18) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 20) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movsxdR64M32Effect (π.pc code 15) 3 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 15) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 15) 3 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 16) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 16) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 17) (ForAllInputs (DataRetPre (π.pc code 17))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR32R32Effect (π.pc code 11) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32R32Effect (π.pc code 11) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 12) (addR32Imm8Effect (π.pc code 12) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (addR32Imm8Effect (π.pc code 12) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 13) (addR64M64Effect (π.pc code 13) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 13) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 14) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 14) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR32M32LowEffect (π.pc code 8) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 8) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 8) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 9) (cmpR32Imm8Effect (π.pc code 9) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 9) (cmpR32Imm8Effect (π.pc code 9) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm8Effect (π.pc code 9) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 5) (movsxdR64M32Effect (π.pc code 5) 4 2 (.sib 1 (some 6) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 6] []) (.reg (.gpr 2))) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 1 (some 6) 2 .none) s ((π.pc code 5) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 5) 4 2 (.sib 1 (some 6) 2 .none)) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.out (π.pc code 6) (addR64R64Effect (π.pc code 6) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (addR64R64Effect (π.pc code 6) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 7) (jmpR64Effect 2) (EffectPart.reads (.target) [.gpr 2] []) (.target)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 7) (ForAllInputs (DataJmpRegPre (π.pc code 7) 2)) (jmpR64Effect 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.terminate (.switchBr ⟨61, by decide⟩ (VM.tableEdges π code [26, 2, 6, 10, 14, 18, 22, 30, 34] (RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63)))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR32Imm8Effect (π.pc code 0) 3 6 0x9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR32Imm8Effect (π.pc code 0) 3 6 0x9) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (cmpR32Imm8Effect (π.pc code 2) 3 6 0x11) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 2) (cmpR32Imm8Effect (π.pc code 2) 3 6 0x11) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (cmpR32Imm8Effect (π.pc code 2) 3 6 0x11) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 35, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 1, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) .nil .nil) (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil)) (.node (b12 π)
    (.node (b20 π) .nil .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node
    (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"pop_arg", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40904f : Nat := 0
noncomputable abbrev block_0x40905e : Nat := 1
noncomputable abbrev block_0x40906e : Nat := 2
noncomputable abbrev block_0x409075 : Nat := 3
noncomputable abbrev block_0x409080 : Nat := 4
noncomputable abbrev block_0x409087 : Nat := 5
noncomputable abbrev block_0x409095 : Nat := 6
noncomputable abbrev block_0x40909c : Nat := 7
noncomputable abbrev block_0x4090a7 : Nat := 8
noncomputable abbrev block_0x4090ad : Nat := 9
noncomputable abbrev block_0x4090bb : Nat := 10
noncomputable abbrev block_0x4090c2 : Nat := 11
noncomputable abbrev block_0x4090cd : Nat := 12
noncomputable abbrev block_0x4090d5 : Nat := 13
noncomputable abbrev block_0x4090e3 : Nat := 14
noncomputable abbrev block_0x4090ea : Nat := 15
noncomputable abbrev block_0x4090f5 : Nat := 16
noncomputable abbrev block_0x4090fc : Nat := 17
noncomputable abbrev block_0x40910a : Nat := 18
noncomputable abbrev block_0x409111 : Nat := 19
noncomputable abbrev block_0x40911c : Nat := 20
noncomputable abbrev block_0x409124 : Nat := 21
noncomputable abbrev block_0x409132 : Nat := 22
noncomputable abbrev block_0x409139 : Nat := 23
noncomputable abbrev block_0x409144 : Nat := 24
noncomputable abbrev block_0x40914b : Nat := 25
noncomputable abbrev block_0x409159 : Nat := 26
noncomputable abbrev block_0x409160 : Nat := 27
noncomputable abbrev block_0x40916b : Nat := 28
noncomputable abbrev block_0x409172 : Nat := 29
noncomputable abbrev block_0x409180 : Nat := 30
noncomputable abbrev block_0x40918b : Nat := 31
noncomputable abbrev block_0x409197 : Nat := 32
noncomputable abbrev block_0x40919c : Nat := 33
noncomputable abbrev block_0x4091aa : Nat := 34
noncomputable abbrev block_0x4091c2 : Nat := 35

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 36 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 36 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.pop_arg
