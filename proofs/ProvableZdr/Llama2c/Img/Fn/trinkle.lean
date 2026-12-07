/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bsf
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.trinkle

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xFD, 0x41, 0x54, 0x45, 0x89, 0xCC, 0x55, 0xBD,
    0x01, 0x00, 0x00, 0x00, 0x53, 0x48, 0x81, 0xEC, 0xE8, 0x03, 0x00, 0x00, 0x4D, 0x8B, 0x38, 0x48,
    0x8B, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x48, 0x48, 0xF7, 0xDE, 0x48,
    0x89, 0x7C, 0x24, 0x30, 0x44, 0x8B, 0xB4, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24,
    0x20, 0x49, 0x8B, 0x40, 0x08, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89, 0x4C, 0x24, 0x18, 0x48,
    0x89, 0x44, 0x24, 0x08, 0x48, 0x89, 0x7C, 0x24, 0x50, 0x48, 0x89, 0x74, 0x24, 0x40, 0xEB, 0x32,
    0x48, 0x8B, 0x7C, 0x24, 0x08, 0xB9, 0x40, 0x00, 0x00, 0x00, 0x29, 0xC1, 0x4C, 0x89, 0xF8, 0x48,
    0x89, 0xFE, 0x48, 0xD3, 0xE6, 0x89, 0xD1, 0x48, 0xD3, 0xEF, 0x48, 0xD3, 0xE8, 0x48, 0x89, 0x7C,
    0x24, 0x08, 0x48, 0x09, 0xC6, 0x49, 0x89, 0xF7, 0x48, 0x83, 0xC5, 0x01, 0x49, 0x89, 0xDD, 0x45,
    0x31, 0xF6, 0x89, 0x6C, 0x24, 0x3C, 0x49, 0x83, 0xFF, 0x01, 0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x7C, 0x24, 0x20, 0x49, 0x63, 0xC4, 0x4C, 0x89, 0xEB, 0x48, 0x8B, 0x54, 0x24, 0x18,
    0x48, 0x8D, 0x0C, 0xC5, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x30, 0x48, 0x2B, 0x1C,
    0xC7, 0x48, 0x8B, 0x44, 0x24, 0x10, 0x48, 0x89, 0x4C, 0x24, 0x28, 0x48, 0x89, 0xDF, 0xFF, 0xD0,
    0x85, 0xC0, 0x0F, 0x8E, 0xD1, 0x00, 0x00, 0x00, 0x41, 0x83, 0xE6, 0x01, 0x75, 0x58, 0x41, 0x83,
    0xFC, 0x01, 0x7E, 0x52, 0x48, 0x8B, 0x74, 0x24, 0x20, 0x48, 0x8B, 0x54, 0x24, 0x28, 0x48, 0x8B,
    0x4C, 0x24, 0x40, 0x48, 0x89, 0xC8, 0x48, 0x2B, 0x44, 0x16, 0xF0, 0x49, 0x8D, 0x7C, 0x0D, 0x00,
    0x48, 0x89, 0xDE, 0x4D, 0x8D, 0x74, 0x05, 0x00, 0x48, 0x8B, 0x54, 0x24, 0x18, 0x48, 0x8B, 0x44,
    0x24, 0x10, 0xFF, 0xD0, 0x85, 0xC0, 0x0F, 0x89, 0xA4, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x54, 0x24,
    0x18, 0x48, 0x8B, 0x44, 0x24, 0x10, 0x48, 0x89, 0xDE, 0x4C, 0x89, 0xF7, 0xFF, 0xD0, 0x85, 0xC0,
    0x0F, 0x89, 0x8A, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x74, 0x24, 0x50, 0x49, 0x8D, 0x47, 0xFF, 0x48,
    0x89, 0x1C, 0xEE, 0x48, 0x0F, 0xBC, 0xC0, 0x89, 0xC2, 0x85, 0xC0, 0x75, 0x17, 0x48, 0x8B, 0x44,
    0x24, 0x08, 0x48, 0x0F, 0xBC, 0xC0, 0x83, 0xC0, 0x40, 0x89, 0xC2, 0x83, 0xF8, 0x40, 0x0F, 0x84,
    0x24, 0xFF, 0xFF, 0xFF, 0x41, 0x01, 0xD4, 0x83, 0xF8, 0x3F, 0x0F, 0x86, 0xF0, 0xFE, 0xFF, 0xFF,
    0x4C, 0x8B, 0x7C, 0x24, 0x08, 0x8D, 0x48, 0xC0, 0x48, 0x83, 0xC5, 0x01, 0x45, 0x31, 0xF6, 0x89,
    0x6C, 0x24, 0x3C, 0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00, 0x49, 0xD3, 0xEF, 0x49,
    0x83, 0xFF, 0x01, 0x74, 0x33, 0x49, 0x89, 0xDD, 0xE9, 0x03, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0x7C,
    0x24, 0x08, 0x00, 0x0F, 0x85, 0xF7, 0xFE, 0xFF, 0xFF, 0x45, 0x85, 0xF6, 0x74, 0x12, 0x48, 0x81,
    0xC4, 0xE8, 0x03, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3,
    0x4C, 0x89, 0xEB, 0x48, 0x8D, 0x74, 0x24, 0x50, 0x4C, 0x8B, 0x74, 0x24, 0x48, 0x8B, 0x54, 0x24,
    0x3C, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x4C, 0x24, 0x20, 0x45, 0x89,
    0xE0, 0x4C, 0x89, 0xF6, 0x48, 0x8B, 0x4C, 0x24, 0x18, 0x48, 0x8B, 0x54, 0x24, 0x10, 0x48, 0x89,
    0xDF, 0x48, 0x81, 0xC4, 0xE8, 0x03, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E,
    0x41, 0x5F, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 3), (0x9, 2), (0xb, 3), (0xe, 1), (0xf, 5),
    (0x14, 1), (0x15, 7), (0x1c, 3), (0x1f, 8), (0x27, 5), (0x2c, 3), (0x2f, 5), (0x34, 8),
    (0x3c, 5), (0x41, 4), (0x45, 5), (0x4a, 5), (0x4f, 5), (0x54, 5), (0x59, 5), (0x5e, 2),
    (0x60, 5), (0x65, 5), (0x6a, 2), (0x6c, 3), (0x6f, 3), (0x72, 3), (0x75, 2), (0x77, 3),
    (0x7a, 3), (0x7d, 5), (0x82, 3), (0x85, 3), (0x88, 4), (0x8c, 3), (0x8f, 3), (0x92, 4),
    (0x96, 4), (0x9a, 6), (0xa0, 5), (0xa5, 3), (0xa8, 3), (0xab, 5), (0xb0, 8), (0xb8, 5),
    (0xbd, 4), (0xc1, 5), (0xc6, 5), (0xcb, 3), (0xce, 2), (0xd0, 2), (0xd2, 6), (0xd8, 4),
    (0xdc, 2), (0xde, 4), (0xe2, 2), (0xe4, 5), (0xe9, 5), (0xee, 5), (0xf3, 3), (0xf6, 5),
    (0xfb, 5), (0x100, 3), (0x103, 5), (0x108, 5), (0x10d, 5), (0x112, 2), (0x114, 2), (0x116, 6),
    (0x11c, 5), (0x121, 5), (0x126, 3), (0x129, 3), (0x12c, 2), (0x12e, 2), (0x130, 6), (0x136, 5),
    (0x13b, 4), (0x13f, 4), (0x143, 4), (0x147, 2), (0x149, 2), (0x14b, 2), (0x14d, 5), (0x152, 4),
    (0x156, 3), (0x159, 2), (0x15b, 3), (0x15e, 6), (0x164, 3), (0x167, 3), (0x16a, 6), (0x170, 5),
    (0x175, 3), (0x178, 4), (0x17c, 3), (0x17f, 4), (0x183, 9), (0x18c, 3), (0x18f, 4), (0x193, 2),
    (0x195, 3), (0x198, 5), (0x19d, 6), (0x1a3, 6), (0x1a9, 3), (0x1ac, 2), (0x1ae, 7), (0x1b5, 1),
    (0x1b6, 1), (0x1b7, 2), (0x1b9, 2), (0x1bb, 2), (0x1bd, 2), (0x1bf, 1), (0x1c0, 3), (0x1c3, 5),
    (0x1c8, 5), (0x1cd, 4), (0x1d1, 3), (0x1d4, 5), (0x1d9, 5), (0x1de, 3), (0x1e1, 3), (0x1e4, 5),
    (0x1e9, 5), (0x1ee, 3), (0x1f1, 7), (0x1f8, 1), (0x1f9, 1), (0x1fa, 2), (0x1fc, 2), (0x1fe, 2),
    (0x200, 2), (0x202, 5)]
  relocs := [⟨0x1d5, .plt32, "cycle", (-4)⟩, ⟨0x203, .plt32, "sift", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xf (.node 0x34 (.node 0x77 (.node 0xf6
    (.node 0x1e4 .nil .nil) .nil) (.node 0x170 .nil .nil)) (.node 0xb8 (.node 0x136 .nil .nil)
    (.node 0x1b5 .nil .nil))) (.node 0x5e (.node 0x92 (.node 0x116 (.node 0x1fe .nil .nil) .nil)
    (.node 0x193 .nil .nil)) (.node 0xd8 (.node 0x152 .nil .nil) (.node 0x1c3 .nil .nil))))
    (.node 0x1f (.node 0x4a (.node 0x85 (.node 0x108 (.node 0x1f8 .nil .nil) .nil)
    (.node 0x17f .nil .nil)) (.node 0xcb (.node 0x147 .nil .nil) (.node 0x1bb .nil .nil)))
    (.node 0x6c (.node 0xa5 (.node 0x129 .nil .nil) (.node 0x1a3 .nil .nil)) (.node 0xe4
    (.node 0x15e .nil .nil) (.node 0x1d4 .nil .nil))))) (.node 0xb (.node 0x15 (.node 0x41
    (.node 0x7d (.node 0x100 (.node 0x1ee .nil .nil) .nil) (.node 0x178 .nil .nil)) (.node 0xc1
    (.node 0x13f .nil .nil) (.node 0x1b7 .nil .nil))) (.node 0x65 (.node 0x9a (.node 0x121
    (.node 0x202 .nil .nil) .nil) (.node 0x198 .nil .nil)) (.node 0xde (.node 0x159 .nil .nil)
    (.node 0x1cd .nil .nil)))) (.node 0x2c (.node 0x54 (.node 0x8c (.node 0x112
    (.node 0x1fa .nil .nil) .nil) (.node 0x18c .nil .nil)) (.node 0xd0 (.node 0x14b .nil .nil)
    (.node 0x1bf .nil .nil))) (.node 0x72 (.node 0xab (.node 0x12e .nil .nil)
    (.node 0x1ac .nil .nil)) (.node 0xee (.node 0x167 .nil .nil) (.node 0x1de .nil .nil))))))
    (.node 0x4 (.node 0x9 (.node 0x14 (.node 0x3c (.node 0x7a (.node 0xfb
    (.node 0x1e9 .nil .nil) .nil) (.node 0x175 .nil .nil)) (.node 0xbd (.node 0x13b .nil .nil)
    (.node 0x1b6 .nil .nil))) (.node 0x60 (.node 0x96 (.node 0x11c (.node 0x200 .nil .nil) .nil)
    (.node 0x195 .nil .nil)) (.node 0xdc (.node 0x156 .nil .nil) (.node 0x1c8 .nil .nil))))
    (.node 0x27 (.node 0x4f (.node 0x88 (.node 0x10d (.node 0x1f9 .nil .nil) .nil)
    (.node 0x183 .nil .nil)) (.node 0xce (.node 0x149 .nil .nil) (.node 0x1bd .nil .nil)))
    (.node 0x6f (.node 0xa8 (.node 0x12c .nil .nil) (.node 0x1a9 .nil .nil)) (.node 0xe9
    (.node 0x164 .nil .nil) (.node 0x1d9 .nil .nil))))) (.node 0xe (.node 0x1c (.node 0x45
    (.node 0x82 (.node 0x103 (.node 0x1f1 .nil .nil) .nil) (.node 0x17c .nil .nil)) (.node 0xc6
    (.node 0x143 .nil .nil) (.node 0x1b9 .nil .nil))) (.node 0x6a (.node 0xa0
    (.node 0x126 .nil .nil) (.node 0x19d .nil .nil)) (.node 0xe2 (.node 0x15b .nil .nil)
    (.node 0x1d1 .nil .nil)))) (.node 0x2f (.node 0x59 (.node 0x8f (.node 0x114
    (.node 0x1fc .nil .nil) .nil) (.node 0x18f .nil .nil)) (.node 0xd2 (.node 0x14d .nil .nil)
    (.node 0x1c0 .nil .nil))) (.node 0x75 (.node 0xb0 (.node 0x130 .nil .nil)
    (.node 0x1ae .nil .nil)) (.node 0xf3 (.node 0x16a .nil .nil) (.node 0x1e1 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0xc (.node 0x24 (.node 0x37 (.node 0x5c .nil .nil)
    (.node 0x7c .nil .nil)) (.node 0x48 (.node 0x6c .nil .nil) .nil)) (.node 0x2a (.node 0x3b
    (.node 0x68 .nil .nil) .nil) (.node 0x4f (.node 0x76 .nil .nil) .nil))) (.node 0x18
    (.node 0x27 (.node 0x39 (.node 0x5f .nil .nil) .nil) (.node 0x4d (.node 0x6e .nil .nil) .nil))
    (.node 0x35 (.node 0x46 (.node 0x6a .nil .nil) .nil) (.node 0x56 (.node 0x78 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0]
    (.node [2, 2, 2] (.node [2, 1] (.node [2, 3, 1] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0] .nil .nil)) (.node [2, 2, 2, 2, 4]
    (.node [2, 1] .nil .nil) .nil)) (.node [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 4]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4] (.node [2, 0] .nil .nil) .nil)
    (.node [2, 2, 1, 2, 2, 2, 1] (.node [2, 2] .nil .nil) .nil)))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2] (.node [1, 2, 1] (.node [4, 1]
    (.node [2, 2, 2, 2, 1, 1, 2, 2, 1] .nil .nil) .nil) (.node [2, 1]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil)) (.node [4, 1] (.node [2, 1]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 3] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0bff7 (.node 0x6dff81ffc09fff (.node 0x6dff81ffc0ffba
    (.node 0x6dff81ffc0bf7d .nil .nil) (.node 0x6dff81ffc05c19 .nil .nil)) (.node 0x6dff81ffc0ff3a
    (.node 0x6dff81ffc0fff7 .nil .nil) .nil)) (.node 0x6dff81ffc0ff30 (.node 0x6dff81ffc0bf38
    (.node 0x6dff81ffc0df38 .nil .nil) .nil) (.node 0x6dff81ffc0bfba
    (.node 0x6dff81ffc0bf33 .nil .nil) .nil))) (.node 0x6dff81ffc09f3d (.node 0x6dff81ffc0fff7
    (.node 0x6dff81ffc0bfba (.node 0x6dff81ffc03f79 .nil .nil) .nil) (.node 0x6dff81ffc0bfbb
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0fff7 .nil .nil) .nil) (.node 0x6dff81ffc0bffa
    (.node 0x6dff81ffc0bf7b .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (movR64M64Effect (π.pc code 124) 9 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 124) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 124) 9 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 125) (movR32R32Effect (π.pc code 125) 3 8 12) (EffectPart.reads (.reg (.gpr 8)) [.gpr 12] []) (.reg (.gpr 8))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (movR32R32Effect (π.pc code 125) 3 8 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 126) (movR64R64Effect (π.pc code 126) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR64R64Effect (π.pc code 126) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 127) (movR64M64Effect (π.pc code 127) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 127) (ForAllInputs (DataLoadPre (π.pc code 127) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 127) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 127) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 128) (movR64M64Effect (π.pc code 128) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 128) (ForAllInputs (DataLoadPre (π.pc code 128) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 128) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 128) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 129) (movR64R64Effect (π.pc code 129) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (movR64R64Effect (π.pc code 129) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 67) (.out (π.pc code 130) (addR64Imm32Effect (π.pc code 130) 4 0x3e8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (addR64Imm32Effect (π.pc code 130) 4 0x3e8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 131) (popR64Effect (π.pc code 131) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 131) (popR64Effect (π.pc code 131) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 131) (ForAllInputs (DataPopPre (π.pc code 131))) (popR64Effect (π.pc code 131) 1 3) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 132) (popR64Effect (π.pc code 132) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 132) (popR64Effect (π.pc code 132) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 132) (ForAllInputs (DataPopPre (π.pc code 132))) (popR64Effect (π.pc code 132) 1 5) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[73]
    (.letOp (n := 76) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 133) (ForAllInputs (DataPopPre (π.pc code 133))) (popR64Effect (π.pc code 133) 2 12) (Reg.operands [.gpr 4] [])) #v[73]
    (.letOp (n := 78) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[76]
    (.letOp (n := 79) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[76]
    (.letOp (n := 80) (.exec (π.pc code 134) (ForAllInputs (DataPopPre (π.pc code 134))) (popR64Effect (π.pc code 134) 2 13) (Reg.operands [.gpr 4] [])) #v[76]
    (.letOp (n := 81) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[79]
    (.letOp (n := 82) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[79]
    (.letOp (n := 83) (.exec (π.pc code 135) (ForAllInputs (DataPopPre (π.pc code 135))) (popR64Effect (π.pc code 135) 2 14) (Reg.operands [.gpr 4] [])) #v[79]
    (.letOp (n := 84) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[82]
    (.letOp (n := 85) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[82]
    (.letOp (n := 86) (.exec (π.pc code 136) (ForAllInputs (DataPopPre (π.pc code 136))) (popR64Effect (π.pc code 136) 2 15) (Reg.operands [.gpr 4] [])) #v[82]
    (.terminate (.br ⟨.fn "sift", RegMap.args [(0, 0), (1, 61), (2, 63), (3, 69), (4, 85), (5, 72), (6, 59), (7, 65), (8, 57), (9, 55), (10, 10), (11, 11), (12, 75), (13, 78), (14, 81), (15, 84), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩)))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movR64M64Effect (π.pc code 120) 14 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 120) (ForAllInputs (DataLoadPre (π.pc code 120) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 120) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 120) 14 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 121) (movR32M32LowEffect (π.pc code 121) 2 (.sib 4 none 0 (.d8 0x3c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 121) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 121) 2 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 122) (movR64R64Effect (π.pc code 122) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (movR64R64Effect (π.pc code 122) 7 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 123) (callEffect (fun _ => (π.sym "cycle")) (π.pc code 124)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 123) (ForAllInputs (DataPushPre (π.pc code 123))) (callEffect (fun _ => (π.sym "cycle")) (π.pc code 124)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 124⟩) #v[]
    (.terminate (.call ⟨.fn "cycle", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (movR64R64Effect (π.pc code 118) 3 13) (EffectPart.reads (.reg (.gpr 3)) [.gpr 13] []) (.reg (.gpr 3))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (movR64R64Effect (π.pc code 118) 3 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 119) (leaR64Effect (π.pc code 119) 6 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (leaR64Effect (π.pc code 119) 6 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (addR64Imm32Effect (π.pc code 110) 4 0x3e8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (addR64Imm32Effect (π.pc code 110) 4 0x3e8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 111) (popR64Effect (π.pc code 111) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 111) (popR64Effect (π.pc code 111) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 111) (ForAllInputs (DataPopPre (π.pc code 111))) (popR64Effect (π.pc code 111) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 112) (popR64Effect (π.pc code 112) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 112) (popR64Effect (π.pc code 112) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 112) (ForAllInputs (DataPopPre (π.pc code 112))) (popR64Effect (π.pc code 112) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 113) (popR64Effect (π.pc code 113) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 113) (popR64Effect (π.pc code 113) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 113) (ForAllInputs (DataPopPre (π.pc code 113))) (popR64Effect (π.pc code 113) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 114) (popR64Effect (π.pc code 114) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 114) (popR64Effect (π.pc code 114) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 114) (ForAllInputs (DataPopPre (π.pc code 114))) (popR64Effect (π.pc code 114) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 115) (popR64Effect (π.pc code 115) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 115) (popR64Effect (π.pc code 115) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 115) (ForAllInputs (DataPopPre (π.pc code 115))) (popR64Effect (π.pc code 115) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 116) (popR64Effect (π.pc code 116) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 116) (popR64Effect (π.pc code 116) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 116) (ForAllInputs (DataPopPre (π.pc code 116))) (popR64Effect (π.pc code 116) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 117) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 117) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 117) (ForAllInputs (DataRetPre (π.pc code 117))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (testR32R32Effect (π.pc code 108) 3 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (testR32R32Effect (π.pc code 108) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (cmpMImm8Effect (π.pc code 106) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 106) + BitVec.ofNat 64 6)) 8)) (cmpMImm8Effect (π.pc code 106) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (movR64R64Effect (π.pc code 104) 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR64R64Effect (π.pc code 104) 13 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 5, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (movR64M64Effect (π.pc code 95) 15 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 95) (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 95) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 95) 15 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 96) (leaR32Effect (π.pc code 96) 3 1 (.base 0 (.d8 0xc0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (leaR32Effect (π.pc code 96) 3 1 (.base 0 (.d8 0xc0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 97) (addR64Imm8Effect (π.pc code 97) 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (addR64Imm8Effect (π.pc code 97) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 98) (xorR32R32Effect (π.pc code 98) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (xorR32R32Effect (π.pc code 98) 3 14 14) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 99) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 99) 5 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 64) (.exec (π.pc code 100) (ForAllInputs (DataStorePre (π.pc code 100) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 100) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 100) (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 101) (shrR64ClEffect (π.pc code 101) 3 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[55, 57]
    (.letOp (n := 66) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (shrR64ClEffect (π.pc code 101) 3 15) (Reg.operands [.gpr 15, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 57]
    (.letOp (n := 67) (.out (π.pc code 102) (cmpR64Imm8Effect (π.pc code 102) 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (cmpR64Imm8Effect (π.pc code 102) 15 0x1) (Reg.operands [.gpr 15] [])) #v[65]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 22, RegMap.args [(0, 0), (1, 57), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 65), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 57), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 65), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (addR32R32Effect (π.pc code 92) 3 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 2] []) (.reg (.gpr 12))) #v[12, 2]
    (.letOp (n := 56) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (addR32R32Effect (π.pc code 92) 3 12 2) (Reg.operands [.gpr 12, .gpr 2] [])) #v[12, 2]
    (.letOp (n := 57) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 0 0x3f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 0 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (cmpR32Imm8Effect (π.pc code 93) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 2, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 16, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (movR64M64Effect (π.pc code 86) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 86) (ForAllInputs (DataLoadPre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 86) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 86) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 87) (bsfR64R64Effect (π.pc code 87) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (bsfR64R64Effect (π.pc code 87) 4 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.out (π.pc code 88) (addR32Imm8Effect (π.pc code 88) 3 0 0x40) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (addR32Imm8Effect (π.pc code 88) 3 0 0x40) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 89) (movR32R32Effect (π.pc code 89) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (movR32R32Effect (π.pc code 89) 2 2 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 90) (cmpR32Imm8Effect (π.pc code 90) 3 0 0x40) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (cmpR32Imm8Effect (π.pc code 90) 3 0 0x40) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 3, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 15, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (leaR64Effect (π.pc code 79) 6 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (leaR64Effect (π.pc code 79) 6 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 80) (leaR64Effect (π.pc code 80) 0 (.base 15 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR64Effect (π.pc code 80) 0 (.base 15 (.d8 0xff))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.sib 6 (some 5) 3 .none) s ((π.pc code 81) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 81) 3 (.sib 6 (some 5) 3 .none)) (Reg.operands [.gpr 3, .gpr 6, .gpr 5] [])) #v[3, 55, 5]
    (.letOp (n := 60) (.out (π.pc code 82) (bsfR64R64Effect (π.pc code 82) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[57, 57]
    (.letOp (n := 61) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (bsfR64R64Effect (π.pc code 82) 4 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.letOp (n := 62) (.out (π.pc code 83) (movR32R32Effect (π.pc code 83) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32R32Effect (π.pc code 83) 2 2 0) (Reg.operands [.gpr 0] [])) #v[60]
    (.letOp (n := 64) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[60, 60]
    (.letOp (n := 65) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (testR32R32Effect (π.pc code 84) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[60, 60]
    (.letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 15, RegMap.args [(0, 60), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 14, RegMap.args [(0, 60), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (testR32R32Effect (π.pc code 77) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (testR32R32Effect (π.pc code 77) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movR64M64Effect (π.pc code 72) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 72) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 72) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 73) (movR64M64Effect (π.pc code 73) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 73) (ForAllInputs (DataLoadPre (π.pc code 73) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 73) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 73) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 74) (movR64R64Effect (π.pc code 74) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR64R64Effect (π.pc code 74) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 75) (movR64R64Effect (π.pc code 75) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movR64R64Effect (π.pc code 75) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 76) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 77)) (EffectPart.reads (.target) [.gpr 4, .gpr 0] []) (.target)) #v[4, 57]
    (.letOp (n := 64) (.out (π.pc code 76) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 77)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[4, 57]
    (.letOp (n := 65) (.exec (π.pc code 76) (ForAllInputs (DataCallPre (π.pc code 76) (fun s => (Operand.reg 0 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 77)) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.letOp (n := 66) (.const ⟨64, π.pc code 77⟩) #v[]
    (.terminate (.switchCall ⟨63, by decide⟩ (VM.functionEdges π ["wrapper_cmp"] (RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 64), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67)) { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (testR32R32Effect (π.pc code 70) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (testR32R32Effect (π.pc code 70) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 6 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 59) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 59) 6 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 60) (movR64M64Effect (π.pc code 60) 2 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 60) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 60) 2 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 1 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 61) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 61) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 62) (movR64R64Effect (π.pc code 62) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movR64R64Effect (π.pc code 62) 0 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 63) (subR64M64Effect (π.pc code 63) 0 (.sib 6 (some 2) 0 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6, .gpr 2] []) (.reg (.gpr 0))) #v[61, 55, 57]
    (.letOp (n := 64) (.exec (π.pc code 63) (ForAllInputs (DataLoadPre (π.pc code 63) (fun s => AddrMode.addr (.sib 6 (some 2) 0 (.d8 0xf0)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 8)) (subR64M64Effect (π.pc code 63) 0 (.sib 6 (some 2) 0 (.d8 0xf0))) (Reg.operands [.gpr 0, .gpr 6, .gpr 2] [])) #v[61, 55, 57]
    (.letOp (n := 65) (.out (π.pc code 64) (leaR64Effect (π.pc code 64) 7 (.sib 13 (some 1) 0 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13, .gpr 1] []) (.reg (.gpr 7))) #v[13, 59]
    (.letOp (n := 66) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (leaR64Effect (π.pc code 64) 7 (.sib 13 (some 1) 0 (.d8 0x0))) (Reg.operands [.gpr 13, .gpr 1] [])) #v[13, 59]
    (.letOp (n := 67) (.out (π.pc code 65) (movR64R64Effect (π.pc code 65) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 68) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movR64R64Effect (π.pc code 65) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 69) (.out (π.pc code 66) (leaR64Effect (π.pc code 66) 14 (.sib 13 (some 0) 0 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 13, .gpr 0] []) (.reg (.gpr 14))) #v[13, 63]
    (.letOp (n := 70) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (leaR64Effect (π.pc code 66) 14 (.sib 13 (some 0) 0 (.d8 0x0))) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 63]
    (.letOp (n := 71) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 67) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 67) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.out (π.pc code 68) (movR64M64Effect (π.pc code 68) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 68) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 68) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 75) (.out (π.pc code 69) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 70)) (EffectPart.reads (.target) [.gpr 4, .gpr 0] []) (.target)) #v[4, 73]
    (.letOp (n := 76) (.out (π.pc code 69) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 70)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[4, 73]
    (.letOp (n := 77) (.exec (π.pc code 69) (ForAllInputs (DataCallPre (π.pc code 69) (fun s => (Operand.reg 0 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 70)) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 73]
    (.letOp (n := 78) (.const ⟨64, π.pc code 70⟩) #v[]
    (.terminate (.switchCall ⟨75, by decide⟩ (VM.functionEdges π ["wrapper_cmp"] (RegMap.args [(0, 73), (1, 59), (2, 71), (3, 3), (4, 76), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79)) { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 78) })))))))))))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (cmpR32Imm8Effect (π.pc code 57) 4 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 57) (cmpR32Imm8Effect (π.pc code 57) 4 12 0x1) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 57) (.out (π.pc code 57) (cmpR32Imm8Effect (π.pc code 57) 4 12 0x1) (EffectPart.reads (.flag .OF) [.gpr 12] []) (.flag .OF)) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (cmpR32Imm8Effect (π.pc code 57) 4 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (andR32Imm8Effect (π.pc code 55) 4 14 0x1) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (andR32Imm8Effect (π.pc code 55) 4 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (testR32R32Effect (π.pc code 53) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 53) (testR32R32Effect (π.pc code 53) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 53) (testR32R32Effect (π.pc code 53) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (testR32R32Effect (π.pc code 53) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movR64M64Effect (π.pc code 42) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 42) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 42) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 43) (movsxdR64R32Effect (π.pc code 43) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movsxdR64R32Effect (π.pc code 43) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 3 13) (EffectPart.reads (.reg (.gpr 3)) [.gpr 13] []) (.reg (.gpr 3))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 3 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 45) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 46) (leaR64Effect (π.pc code 46) 1 (.abs (some 0) 3 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (leaR64Effect (π.pc code 46) 1 (.abs (some 0) 3 0x0)) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 6 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 47) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 47) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 48) (subR64M64Effect (π.pc code 48) 3 (.sib 7 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 7, .gpr 0] []) (.reg (.gpr 3))) #v[59, 55, 57]
    (.letOp (n := 68) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.sib 7 (some 0) 3 .none) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 48) 3 (.sib 7 (some 0) 3 .none)) (Reg.operands [.gpr 3, .gpr 7, .gpr 0] [])) #v[59, 55, 57]
    (.letOp (n := 69) (.out (π.pc code 49) (movR64M64Effect (π.pc code 49) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 49) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 49) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 50) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 50) 1 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 72) (.out (π.pc code 51) (movR64R64Effect (π.pc code 51) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[67]
    (.letOp (n := 73) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR64R64Effect (π.pc code 51) 7 3) (Reg.operands [.gpr 3] [])) #v[67]
    (.letOp (n := 74) (.out (π.pc code 52) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 53)) (EffectPart.reads (.target) [.gpr 4, .gpr 0] []) (.target)) #v[4, 69]
    (.letOp (n := 75) (.out (π.pc code 52) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[4, 69]
    (.letOp (n := 76) (.exec (π.pc code 52) (ForAllInputs (DataCallPre (π.pc code 52) (fun s => (Operand.reg 0 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 53)) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 69]
    (.letOp (n := 77) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.switchCall ⟨74, by decide⟩ (VM.functionEdges π ["wrapper_cmp"] (RegMap.args [(0, 69), (1, 63), (2, 61), (3, 67), (4, 75), (5, 5), (6, 65), (7, 72), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78)) { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 77) }))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 39) 5 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 56) (.out (π.pc code 40) (cmpR64Imm8Effect (π.pc code 40) 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (cmpR64Imm8Effect (π.pc code 40) 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (addR64Imm8Effect (π.pc code 36) 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (addR64Imm8Effect (π.pc code 36) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 13 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 38) (xorR32R32Effect (π.pc code 38) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (xorR32R32Effect (π.pc code 38) 3 14 14) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR64M64Effect (π.pc code 24) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataLoadPre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 24) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 24) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 25) (movR32Imm32Effect (π.pc code 25) 5 1 0x40) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32Imm32Effect (π.pc code 25) 5 1 0x40) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 26) (subR32R32Effect (π.pc code 26) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (subR32R32Effect (π.pc code 26) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 6 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 29) (shlR64ClEffect (π.pc code 29) 3 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[63, 59]
    (.letOp (n := 66) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (shlR64ClEffect (π.pc code 29) 3 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63, 59]
    (.letOp (n := 67) (.out (π.pc code 30) (movR32R32Effect (π.pc code 30) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR32R32Effect (π.pc code 30) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 69) (.out (π.pc code 31) (shrR64ClEffect (π.pc code 31) 3 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55, 67]
    (.letOp (n := 70) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (shrR64ClEffect (π.pc code 31) 3 7) (Reg.operands [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 67]
    (.letOp (n := 71) (.out (π.pc code 32) (shrR64ClEffect (π.pc code 32) 3 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61, 67]
    (.letOp (n := 72) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (shrR64ClEffect (π.pc code 32) 3 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61, 67]
    (.letOp (n := 73) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 33) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 33) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[69, 4]
    (.letOp (n := 74) (.out (π.pc code 34) (orR64R64Effect (π.pc code 34) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[65, 71]
    (.letOp (n := 75) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (orR64R64Effect (π.pc code 34) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[65, 71]
    (.letOp (n := 76) (.out (π.pc code 35) (movR64R64Effect (π.pc code 35) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[74]
    (.letOp (n := 77) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64R64Effect (π.pc code 35) 15 6) (Reg.operands [.gpr 6] [])) #v[74]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 71), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 74), (7, 69), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 12) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 56) (.out (π.pc code 13) (negR64Effect (π.pc code 13) 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (negR64Effect (π.pc code 13) 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 14) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 59) (.out (π.pc code 15) (movR32M32Effect (π.pc code 15) 14 (.sib 4 none 0 (.d32 0x420))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x420)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 15) 14 (.sib 4 none 0 (.d32 0x420))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 16) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 62) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 0 (.base 8 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 63) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 8 (.d8 0x8)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 17) 0 (.base 8 (.d8 0x8))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 64) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 18) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 65) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 19) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 19) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 66) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 20) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[62, 4]
    (.letOp (n := 67) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 21) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 21) 7 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 68) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 22) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 22) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[56, 4]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 62), (1, 1), (2, 2), (4, 4), (5, 5), (6, 56), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32R32Effect (π.pc code 5) 3 12 9) (EffectPart.reads (.reg (.gpr 12)) [.gpr 9] []) (.reg (.gpr 12))) #v[9]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 3 12 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (movR32Imm32Effect (π.pc code 7) 5 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32Imm32Effect (π.pc code 7) 5 5 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm32Effect (π.pc code 9) 4 0x3e8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm32Effect (π.pc code 9) 4 0x3e8) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 15 (.base 8 .none)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 8] []) (.reg (.gpr 15))) #v[8]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 8 .none) s ((π.pc code 10) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 10) 15 (.base 8 .none)) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 77) (.out (π.pc code 11) (movR64M64Effect (π.pc code 11) 0 (.sib 4 none 0 (.d32 0x428))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x428)) s ((π.pc code 11) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 11) 0 (.sib 4 none 0 (.d32 0x428))) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 77), (1, 1), (2, 2), (3, 3), (4, 73), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 61), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node
    (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"trinkle", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x41040a : Nat := 0
noncomputable abbrev block_0x410431 : Nat := 1
noncomputable abbrev block_0x41046a : Nat := 2
noncomputable abbrev block_0x410492 : Nat := 3
noncomputable abbrev block_0x41049c : Nat := 4
noncomputable abbrev block_0x4104aa : Nat := 5
noncomputable abbrev block_0x4104da : Nat := 6
noncomputable abbrev block_0x4104e2 : Nat := 7
noncomputable abbrev block_0x4104e8 : Nat := 8
noncomputable abbrev block_0x4104ee : Nat := 9
noncomputable abbrev block_0x41051e : Nat := 10
noncomputable abbrev block_0x410526 : Nat := 11
noncomputable abbrev block_0x410538 : Nat := 12
noncomputable abbrev block_0x410540 : Nat := 13
noncomputable abbrev block_0x410557 : Nat := 14
noncomputable abbrev block_0x41056e : Nat := 15
noncomputable abbrev block_0x41057a : Nat := 16
noncomputable abbrev block_0x41059f : Nat := 17
noncomputable abbrev block_0x4105a7 : Nat := 18
noncomputable abbrev block_0x4105b3 : Nat := 19
noncomputable abbrev block_0x4105b8 : Nat := 20
noncomputable abbrev block_0x4105ca : Nat := 21
noncomputable abbrev block_0x4105d2 : Nat := 22
noncomputable abbrev block_0x4105e3 : Nat := 23

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 24 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 24 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.trinkle
