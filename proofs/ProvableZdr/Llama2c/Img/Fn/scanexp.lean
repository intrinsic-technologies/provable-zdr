/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.scanexp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xFD, 0x41, 0x54, 0x55, 0x89, 0xF5, 0x53, 0x48, 0x8B, 0x47,
    0x08, 0x48, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x42, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89,
    0x57, 0x08, 0x0F, 0xB6, 0x18, 0x8D, 0x43, 0xD5, 0x83, 0xE0, 0xFD, 0x75, 0x72, 0x49, 0x8B, 0x45,
    0x08, 0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x2C, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89,
    0x55, 0x08, 0x0F, 0xB6, 0x10, 0x8D, 0x42, 0xD0, 0x83, 0xF8, 0x09, 0x77, 0x25, 0x45, 0x31, 0xE4,
    0x83, 0xFB, 0x2D, 0x48, 0x63, 0xDA, 0x41, 0x0F, 0x94, 0xC4, 0xEB, 0x4E, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x63, 0xD8, 0xEB, 0xBF, 0x4C, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xC2,
    0xEB, 0xD3, 0x85, 0xED, 0x74, 0x38, 0x49, 0x83, 0xBD, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x10,
    0x49, 0x8B, 0x45, 0x08, 0x48, 0x83, 0xE8, 0x01, 0x48, 0x83, 0xE8, 0x01, 0x49, 0x89, 0x45, 0x08,
    0x48, 0xBD, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0xE9, 0xEF, 0x00, 0x00, 0x00, 0x8D,
    0x43, 0xD0, 0x83, 0xF8, 0x09, 0x77, 0x07, 0x45, 0x31, 0xE4, 0x31, 0xED, 0xEB, 0x1E, 0x49, 0x83,
    0xBD, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0xD8, 0x49, 0x8B, 0x45, 0x08, 0xEB, 0xCA, 0x4C, 0x89,
    0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0xD8, 0x8D, 0x43, 0xD0, 0x83, 0xF8, 0x09, 0x77,
    0x2A, 0x81, 0xFD, 0xCB, 0xCC, 0xCC, 0x0C, 0x7F, 0x22, 0x8D, 0x44, 0xAD, 0x00, 0x8D, 0x6C, 0x43,
    0xD0, 0x49, 0x8B, 0x45, 0x08, 0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xD0, 0x48, 0x8D,
    0x50, 0x01, 0x49, 0x89, 0x55, 0x08, 0x0F, 0xB6, 0x18, 0xEB, 0xCE, 0x49, 0xBE, 0xAD, 0x47, 0xE1,
    0x7A, 0x14, 0xAE, 0x47, 0x01, 0x48, 0x63, 0xED, 0xEB, 0x0E, 0x4C, 0x89, 0xEF, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x63, 0xD8, 0x8D, 0x43, 0xD0, 0x83, 0xF8, 0x09, 0x77, 0x55, 0x4C, 0x39, 0xF5,
    0x7F, 0x31, 0x48, 0x8D, 0x44, 0xAD, 0x00, 0x48, 0x8D, 0x6C, 0x43, 0xD0, 0x49, 0x8B, 0x45, 0x08,
    0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xD1, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89, 0x55,
    0x08, 0x0F, 0xB6, 0x18, 0xEB, 0xCF, 0x4C, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xC3,
    0x8D, 0x43, 0xD0, 0x83, 0xF8, 0x09, 0x77, 0x1A, 0x49, 0x8B, 0x45, 0x08, 0x49, 0x3B, 0x85, 0xB8,
    0x00, 0x00, 0x00, 0x74, 0xE1, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89, 0x55, 0x08, 0x0F, 0xB6, 0x18,
    0xEB, 0xDE, 0x49, 0x83, 0xBD, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x49, 0x83, 0x6D, 0x08,
    0x01, 0x48, 0x89, 0xE8, 0x48, 0xF7, 0xD8, 0x45, 0x85, 0xE4, 0x48, 0x0F, 0x45, 0xE8, 0x5B, 0x48,
    0x89, 0xE8, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0xC3]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 3), (0x7, 2), (0x9, 1), (0xa, 2), (0xc, 1), (0xd, 4),
    (0x11, 7), (0x18, 2), (0x1a, 4), (0x1e, 4), (0x22, 3), (0x25, 3), (0x28, 3), (0x2b, 2),
    (0x2d, 4), (0x31, 7), (0x38, 2), (0x3a, 4), (0x3e, 4), (0x42, 3), (0x45, 3), (0x48, 3),
    (0x4b, 2), (0x4d, 3), (0x50, 3), (0x53, 3), (0x56, 4), (0x5a, 2), (0x5c, 5), (0x61, 3),
    (0x64, 2), (0x66, 3), (0x69, 5), (0x6e, 2), (0x70, 2), (0x72, 2), (0x74, 2), (0x76, 8),
    (0x7e, 2), (0x80, 4), (0x84, 4), (0x88, 4), (0x8c, 4), (0x90, 10), (0x9a, 5), (0x9f, 3),
    (0xa2, 3), (0xa5, 2), (0xa7, 3), (0xaa, 2), (0xac, 2), (0xae, 8), (0xb6, 2), (0xb8, 4),
    (0xbc, 2), (0xbe, 3), (0xc1, 5), (0xc6, 3), (0xc9, 3), (0xcc, 3), (0xcf, 2), (0xd1, 6),
    (0xd7, 2), (0xd9, 4), (0xdd, 4), (0xe1, 4), (0xe5, 7), (0xec, 2), (0xee, 4), (0xf2, 4),
    (0xf6, 3), (0xf9, 2), (0xfb, 10), (0x105, 3), (0x108, 2), (0x10a, 3), (0x10d, 5), (0x112, 3),
    (0x115, 3), (0x118, 3), (0x11b, 2), (0x11d, 3), (0x120, 2), (0x122, 5), (0x127, 5), (0x12c, 4),
    (0x130, 7), (0x137, 2), (0x139, 4), (0x13d, 4), (0x141, 3), (0x144, 2), (0x146, 3), (0x149, 5),
    (0x14e, 2), (0x150, 3), (0x153, 3), (0x156, 2), (0x158, 4), (0x15c, 7), (0x163, 2), (0x165, 4),
    (0x169, 4), (0x16d, 3), (0x170, 2), (0x172, 8), (0x17a, 2), (0x17c, 5), (0x181, 3), (0x184, 3),
    (0x187, 3), (0x18a, 4), (0x18e, 1), (0x18f, 3), (0x192, 1), (0x193, 2), (0x195, 2), (0x197, 2),
    (0x199, 1)]
  relocs := [⟨0x5d, .plt32, "__shgetc", (-4)⟩, ⟨0x6a, .plt32, "__shgetc", (-4)⟩,
    ⟨0xc2, .plt32, "__shgetc", (-4)⟩, ⟨0x10e, .plt32, "__shgetc", (-4)⟩,
    ⟨0x14a, .plt32, "__shgetc", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0xd (.node 0x2b (.node 0x61
    (.node 0xd1 .nil .nil) (.node 0x149 .nil .nil)) (.node 0x9f (.node 0x112 .nil .nil)
    (.node 0x184 .nil .nil))) (.node 0x48 (.node 0x76 (.node 0xf2 .nil .nil)
    (.node 0x165 .nil .nil)) (.node 0xb8 (.node 0x12c .nil .nil) (.node 0x197 .nil .nil))))
    (.node 0x1e (.node 0x3a (.node 0x6e (.node 0xe1 .nil .nil) (.node 0x156 .nil .nil))
    (.node 0xaa (.node 0x11d .nil .nil) (.node 0x18f .nil .nil))) (.node 0x53 (.node 0x88
    (.node 0x105 .nil .nil) (.node 0x172 .nil .nil)) (.node 0xc6 (.node 0x13d .nil .nil) .nil))))
    (.node 0xa (.node 0x18 (.node 0x31 (.node 0x66 (.node 0xd9 .nil .nil) (.node 0x150 .nil .nil))
    (.node 0xa5 (.node 0x118 .nil .nil) (.node 0x18a .nil .nil))) (.node 0x4d (.node 0x80
    (.node 0xf9 .nil .nil) (.node 0x16d .nil .nil)) (.node 0xbe (.node 0x137 .nil .nil) .nil)))
    (.node 0x25 (.node 0x42 (.node 0x72 (.node 0xec .nil .nil) (.node 0x15c .nil .nil))
    (.node 0xae (.node 0x122 .nil .nil) (.node 0x193 .nil .nil))) (.node 0x5a (.node 0x90
    (.node 0x10a .nil .nil) (.node 0x17c .nil .nil)) (.node 0xcc (.node 0x144 .nil .nil) .nil)))))
    (.node 0x4 (.node 0x9 (.node 0x11 (.node 0x2d (.node 0x64 (.node 0xd7 .nil .nil)
    (.node 0x14e .nil .nil)) (.node 0xa2 (.node 0x115 .nil .nil) (.node 0x187 .nil .nil)))
    (.node 0x4b (.node 0x7e (.node 0xf6 .nil .nil) (.node 0x169 .nil .nil)) (.node 0xbc
    (.node 0x130 .nil .nil) (.node 0x199 .nil .nil)))) (.node 0x22 (.node 0x3e (.node 0x70
    (.node 0xe5 .nil .nil) (.node 0x158 .nil .nil)) (.node 0xac (.node 0x120 .nil .nil)
    (.node 0x192 .nil .nil))) (.node 0x56 (.node 0x8c (.node 0x108 .nil .nil)
    (.node 0x17a .nil .nil)) (.node 0xc9 (.node 0x141 .nil .nil) .nil)))) (.node 0xc (.node 0x1a
    (.node 0x38 (.node 0x69 (.node 0xdd .nil .nil) (.node 0x153 .nil .nil)) (.node 0xa7
    (.node 0x11b .nil .nil) (.node 0x18e .nil .nil))) (.node 0x50 (.node 0x84
    (.node 0xfb .nil .nil) (.node 0x170 .nil .nil)) (.node 0xc1 (.node 0x139 .nil .nil) .nil)))
    (.node 0x28 (.node 0x45 (.node 0x74 (.node 0xee .nil .nil) (.node 0x163 .nil .nil))
    (.node 0xb6 (.node 0x127 .nil .nil) (.node 0x195 .nil .nil))) (.node 0x5c (.node 0x9a
    (.node 0x10d .nil .nil) (.node 0x181 .nil .nil)) (.node 0xcf (.node 0x146 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x10 (.node 0x1e (.node 0x2d (.node 0x50 .nil .nil) .nil)
    (.node 0x3c (.node 0x62 .nil .nil) .nil)) (.node 0x25 (.node 0x35 (.node 0x5a .nil .nil) .nil)
    (.node 0x46 (.node 0x6d .nil .nil) .nil))) (.node 0x16 (.node 0x21 (.node 0x32
    (.node 0x53 .nil .nil) .nil) (.node 0x3f (.node 0x67 .nil .nil) .nil)) (.node 0x29 (.node 0x39
    (.node 0x60 .nil .nil) .nil) (.node 0x4d (.node 0x72 .nil .nil) .nil)))) (.node 0xd
    (.node 0x13 (.node 0x1f (.node 0x2f (.node 0x51 .nil .nil) .nil) (.node 0x3d
    (.node 0x64 .nil .nil) .nil)) (.node 0x27 (.node 0x37 (.node 0x5e .nil .nil) .nil) (.node 0x4a
    (.node 0x6e .nil .nil) .nil))) (.node 0x19 (.node 0x23 (.node 0x33
    (.node 0x55 .nil .nil) .nil) (.node 0x41 (.node 0x6b .nil .nil) .nil)) (.node 0x2b (.node 0x3b
    (.node 0x61 .nil .nil) .nil) (.node 0x4f .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 1, 2] (.node [2, 2, 1] (.node [3] (.node [2, 0]
    (.node [2] .nil .nil) .nil) (.node [2] (.node [3, 1] .nil .nil) .nil)) (.node [2, 1]
    (.node [2, 1] (.node [2, 1, 2, 0] .nil .nil) .nil) (.node [2, 1, 2, 0]
    (.node [1] .nil .nil) .nil))) (.node [2, 3, 1] (.node [2, 3] (.node [2]
    (.node [4, 1] .nil .nil) .nil) (.node [4, 1] (.node [2, 1, 2, 0] .nil .nil) .nil))
    (.node [2, 2] (.node [2, 3] (.node [2] .nil .nil) .nil) (.node [2, 3]
    (.node [3, 2, 3, 3, 3, 3, 3] .nil .nil) .nil)))) (.node [2, 2, 1] (.node [2, 1, 2]
    (.node [2, 0] (.node [2, 3, 1] (.node [3, 1] .nil .nil) .nil) (.node [3, 1]
    (.node [2, 2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2, 0] (.node [2, 3] .nil .nil) .nil)
    (.node [2, 2, 0] (.node [2, 2, 2, 2] .nil .nil) .nil))) (.node [2, 2, 2, 2, 0] (.node [2, 0]
    (.node [2, 0] (.node [2, 2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 1]
    (.node [2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2] (.node [2] .nil .nil) .nil)
    (.node [2] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fff3 (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc08fd6 (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0aff6 (.node 0x6dff81ffc0afd6
    (.node 0x6dff81ffc0fff3 .nil .nil) .nil) (.node 0x6dff81ffc0fff3
    (.node 0x6dff81ffc0bff6 .nil .nil) .nil))) (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0efdf (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fff3 .nil .nil) .nil)) (.node 0x6dff81ffc0afd6 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0fff7 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc08ff6 .nil .nil) .nil)))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0effb
    (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0efde (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe .nil .nil) .nil)) (.node 0x6dff81ffc0afd6
    (.node 0x6dff81ffc0afd6 (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0bfff
    (.node 0x6dff81ffc09ff6 .nil .nil) .nil))) (.node 0x6dff81ffc0efdf (.node 0x6dff81ffc0effb
    (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0bff6 .nil .nil) .nil)) (.node 0x6dff81ffc0afd7 (.node 0x6dff81ffc0fff7
    (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0fff7 .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (popR64Effect (π.pc code 114) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 114) (popR64Effect (π.pc code 114) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 114) (ForAllInputs (DataPopPre (π.pc code 114))) (popR64Effect (π.pc code 114) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 115) (movR64R64Effect (π.pc code 115) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (movR64R64Effect (π.pc code 115) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 60) (.out (π.pc code 116) (popR64Effect (π.pc code 116) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 61) (.out (π.pc code 116) (popR64Effect (π.pc code 116) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 62) (.exec (π.pc code 116) (ForAllInputs (DataPopPre (π.pc code 116))) (popR64Effect (π.pc code 116) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 63) (.out (π.pc code 117) (popR64Effect (π.pc code 117) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 117) (popR64Effect (π.pc code 117) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 117) (ForAllInputs (DataPopPre (π.pc code 117))) (popR64Effect (π.pc code 117) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 118) (popR64Effect (π.pc code 118) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 118) (popR64Effect (π.pc code 118) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 118) (ForAllInputs (DataPopPre (π.pc code 118))) (popR64Effect (π.pc code 118) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 119) (popR64Effect (π.pc code 119) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 119) (popR64Effect (π.pc code 119) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 119) (ForAllInputs (DataPopPre (π.pc code 119))) (popR64Effect (π.pc code 119) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 120) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[70]
    (.letOp (n := 73) (.out (π.pc code 120) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 120) (ForAllInputs (DataRetPre (π.pc code 120))) (retEffect) (Reg.operands [.gpr 4] [])) #v[70]
    (.terminate (.ret (RegMap.args [(0, 58), (1, 1), (2, 2), (3, 55), (4, 73), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75) (some ⟨72, by decide⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (movR64R64Effect (π.pc code 110) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (movR64R64Effect (π.pc code 110) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 111) (negR64Effect (π.pc code 111) 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (negR64Effect (π.pc code 111) 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 112) (testR32R32Effect (π.pc code 112) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 60) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (testR32R32Effect (π.pc code 112) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 61) (.out (π.pc code 113) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 113) 4 5 0)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 5))) #v[5, 57, 59]
    (.letOp (n := 62) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 113) 4 5 0)) (Reg.operands [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[5, 57, 59]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 109) (ForAllInputs (DataRmwPre (π.pc code 109) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 109) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 109) 5 64 (.base 13 (.d8 0x8)) 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 44, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 107) (cmpMImm8Effect (π.pc code 107) 8 64 (.base 13 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.base 13 (.d32 0xc0)) s ((π.pc code 107) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 107) 8 64 (.base 13 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 44, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 43, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (leaR64Effect (π.pc code 103) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (leaR64Effect (π.pc code 103) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 104) (ForAllInputs (DataStorePre (π.pc code 104) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 104) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 104) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 58) (.out (π.pc code 105) (movzxR32M8Effect (π.pc code 105) 3 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 105) (ForAllInputs (DataLoadPre (π.pc code 105) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 105) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 105) 3 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (movR64M64Effect (π.pc code 100) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 100) (ForAllInputs (DataLoadPre (π.pc code 100) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 100) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 100) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 101) (cmpR64M64Effect (π.pc code 101) 0 (.base 13 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[55, 13]
    (.letOp (n := 58) (.exec (π.pc code 101) (ForAllInputs (DataLoadPre (π.pc code 101) (fun s => AddrMode.addr (.base 13 (.d32 0xb8)) s ((π.pc code 101) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 101) 0 (.base 13 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 36, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 41, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (cmpR32Imm8Effect (π.pc code 98) 3 0 0x9) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 98) (cmpR32Imm8Effect (π.pc code 98) 3 0 0x9) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (cmpR32Imm8Effect (π.pc code 98) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (leaR32Effect (π.pc code 97) 3 0 (.base 3 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (leaR32Effect (π.pc code 97) 3 0 (.base 3 (.d8 0xd0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 39, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (movR32R32Effect (π.pc code 96) 2 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (movR32R32Effect (π.pc code 96) 2 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (movR64R64Effect (π.pc code 94) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movR64R64Effect (π.pc code 94) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 95) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 96)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 95) (ForAllInputs (DataPushPre (π.pc code 95))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 96)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 96⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (leaR64Effect (π.pc code 90) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (leaR64Effect (π.pc code 90) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 91) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 91) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 58) (.out (π.pc code 92) (movzxR32M8Effect (π.pc code 92) 3 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 92) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 92) 3 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (leaR64Effect (π.pc code 85) 0 (.sib 5 (some 5) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 5] []) (.reg (.gpr 0))) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (leaR64Effect (π.pc code 85) 0 (.sib 5 (some 5) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 86) (leaR64Effect (π.pc code 86) 5 (.sib 3 (some 0) 1 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3, .gpr 0] []) (.reg (.gpr 5))) #v[3, 55]
    (.letOp (n := 58) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (leaR64Effect (π.pc code 86) 5 (.sib 3 (some 0) 1 (.d8 0xd0))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 55]
    (.letOp (n := 59) (.out (π.pc code 87) (movR64M64Effect (π.pc code 87) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 87) (ForAllInputs (DataLoadPre (π.pc code 87) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 87) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 87) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 88) (cmpR64M64Effect (π.pc code 88) 0 (.base 13 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 88) (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.base 13 (.d32 0xb8)) s ((π.pc code 88) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 88) 0 (.base 13 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 29, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 35, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (cmpR64R64Effect (π.pc code 83) 5 14) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 14] []) (.flag .ZF)) #v[5, 14]
    (.letOp (n := 56) (.out (π.pc code 83) (cmpR64R64Effect (π.pc code 83) 5 14) (EffectPart.reads (.flag .SF) [.gpr 5, .gpr 14] []) (.flag .SF)) #v[5, 14]
    (.letOp (n := 57) (.out (π.pc code 83) (cmpR64R64Effect (π.pc code 83) 5 14) (EffectPart.reads (.flag .OF) [.gpr 5, .gpr 14] []) (.flag .OF)) #v[5, 14]
    (.letOp (n := 58) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (cmpR64R64Effect (π.pc code 83) 5 14) (Reg.operands [.gpr 5, .gpr 14] [])) #v[5, 14]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (cmpR32Imm8Effect (π.pc code 81) 3 0 0x9) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 81) (cmpR32Imm8Effect (π.pc code 81) 3 0 0x9) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (cmpR32Imm8Effect (π.pc code 81) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (leaR32Effect (π.pc code 80) 3 0 (.base 3 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR32Effect (π.pc code 80) 3 0 (.base 3 (.d8 0xd0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (movsxdR64R32Effect (π.pc code 79) 3 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movsxdR64R32Effect (π.pc code 79) 3 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movR64R64Effect (π.pc code 77) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR64R64Effect (π.pc code 77) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 78) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 79)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 78) (ForAllInputs (DataPushPre (π.pc code 78))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 79)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 79⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movR64Imm64Effect (π.pc code 74) 14 0x147ae147ae147ad) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR64Imm64Effect (π.pc code 74) 14 0x147ae147ae147ad) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 75) (movsxdR64R32Effect (π.pc code 75) 3 5 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movsxdR64R32Effect (π.pc code 75) 3 5 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (leaR64Effect (π.pc code 70) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (leaR64Effect (π.pc code 70) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 71) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 71) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 58) (.out (π.pc code 72) (movzxR32M8Effect (π.pc code 72) 3 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 72) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 72) 3 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (leaR32Effect (π.pc code 65) 4 0 (.sib 5 (some 5) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 5] []) (.reg (.gpr 0))) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (leaR32Effect (π.pc code 65) 4 0 (.sib 5 (some 5) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 66) (leaR32Effect (π.pc code 66) 4 5 (.sib 3 (some 0) 1 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3, .gpr 0] []) (.reg (.gpr 5))) #v[3, 55]
    (.letOp (n := 58) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (leaR32Effect (π.pc code 66) 4 5 (.sib 3 (some 0) 1 (.d8 0xd0))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 55]
    (.letOp (n := 59) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 67) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 67) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 68) (cmpR64M64Effect (π.pc code 68) 0 (.base 13 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 13 (.d32 0xb8)) s ((π.pc code 68) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 68) 0 (.base 13 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 21, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 27, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (cmpR32Imm32Effect (π.pc code 63) 6 5 0xccccccb) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.out (π.pc code 63) (cmpR32Imm32Effect (π.pc code 63) 6 5 0xccccccb) (EffectPart.reads (.flag .SF) [.gpr 5] []) (.flag .SF)) #v[5]
    (.letOp (n := 57) (.out (π.pc code 63) (cmpR32Imm32Effect (π.pc code 63) 6 5 0xccccccb) (EffectPart.reads (.flag .OF) [.gpr 5] []) (.flag .OF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (cmpR32Imm32Effect (π.pc code 63) 6 5 0xccccccb) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (cmpR32Imm8Effect (π.pc code 61) 3 0 0x9) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 61) (cmpR32Imm8Effect (π.pc code 61) 3 0 0x9) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (cmpR32Imm8Effect (π.pc code 61) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (leaR32Effect (π.pc code 60) 3 0 (.base 3 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (leaR32Effect (π.pc code 60) 3 0 (.base 3 (.d8 0xd0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movsxdR64R32Effect (π.pc code 59) 3 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movsxdR64R32Effect (π.pc code 59) 3 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movR64R64Effect (π.pc code 57) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR64R64Effect (π.pc code 57) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64M64Effect (π.pc code 55) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 55) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 55) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (cmpMImm8Effect (π.pc code 53) 8 64 (.base 13 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.base 13 (.d32 0xc0)) s ((π.pc code 53) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 53) 8 64 (.base 13 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (xorR32R32Effect (π.pc code 51) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (xorR32R32Effect (π.pc code 51) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (xorR32R32Effect (π.pc code 50) 3 12 12) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (xorR32R32Effect (π.pc code 50) 3 12 12) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (leaR32Effect (π.pc code 47) 3 0 (.base 3 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (leaR32Effect (π.pc code 47) 3 0 (.base 3 (.d8 0xd0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 48) (cmpR32Imm8Effect (π.pc code 48) 3 0 0x9) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 48) (cmpR32Imm8Effect (π.pc code 48) 3 0 0x9) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (cmpR32Imm8Effect (π.pc code 48) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64Imm64Effect (π.pc code 45) 5 0x8000000000000000) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64Imm64Effect (π.pc code 45) 5 0x8000000000000000) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 45, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (subR64Imm8Effect (π.pc code 43) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (subR64Imm8Effect (π.pc code 43) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 44) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 44) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[55, 13]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movR64M64Effect (π.pc code 41) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 41) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 42) (subR64Imm8Effect (π.pc code 42) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (subR64Imm8Effect (π.pc code 42) 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (cmpMImm8Effect (π.pc code 39) 8 64 (.base 13 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 13 (.d32 0xc0)) s ((π.pc code 39) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 39) 8 64 (.base 13 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (testR32R32Effect (π.pc code 37) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (testR32R32Effect (π.pc code 37) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 19, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32R32Effect (π.pc code 35) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32R32Effect (π.pc code 35) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 34) (ForAllInputs (DataPushPre (π.pc code 34))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movsxdR64R32Effect (π.pc code 31) 3 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movsxdR64R32Effect (π.pc code 31) 3 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 31)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataPushPre (π.pc code 30))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 31)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 31⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (xorR32R32Effect (π.pc code 25) 3 12 12) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (xorR32R32Effect (π.pc code 25) 3 12 12) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 3 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR32Imm8Effect (π.pc code 26) 3 3 0x2d) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 27) (movsxdR64R32Effect (π.pc code 27) 3 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movsxdR64R32Effect (π.pc code 27) 3 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 28) (atFlags (condHolds 4) (setccR8Effect (π.pc code 28) 4 12)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 12))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 28) 4 12)) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (leaR32Effect (π.pc code 22) 3 0 (.base 2 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR32Effect (π.pc code 22) 3 0 (.base 2 (.d8 0xd0))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 23) (cmpR32Imm8Effect (π.pc code 23) 3 0 0x9) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 23) (cmpR32Imm8Effect (π.pc code 23) 3 0 0x9) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpR32Imm8Effect (π.pc code 23) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 20) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 58) (.out (π.pc code 21) (movzxR32M8Effect (π.pc code 21) 3 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 21) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 21) 3 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 16) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 17) (cmpR64M64Effect (π.pc code 17) 0 (.base 13 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[55, 13]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 13 (.d32 0xb8)) s ((π.pc code 17) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 17) 0 (.base 13 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 9, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR32Effect (π.pc code 13) 3 0 (.base 3 (.d8 0xd5))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR32Effect (π.pc code 13) 3 0 (.base 3 (.d8 0xd5))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 14) (andR32Imm8Effect (π.pc code 14) 3 0 0xfd) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (andR32Imm8Effect (π.pc code 14) 3 0 0xfd) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 11) 2 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 12) (movzxR32M8Effect (π.pc code 12) 3 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 12) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 12) 3 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[55, 13]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[57, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32R32Effect (π.pc code 5) 2 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 2 5 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 7) 0 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (cmpR64M64Effect (π.pc code 8) 0 (.base 7 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[69, 7]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d32 0xb8)) s ((π.pc code 8) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 8) 0 (.base 7 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[69, 7]
    (.letOp (n := 73) (.pure (condOp 4)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 7, RegMap.args [(0, 69), (1, 1), (2, 2), (3, 3), (4, 67), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 1, RegMap.args [(0, 69), (1, 1), (2, 2), (3, 3), (4, 67), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) (.node (b43 π) .nil .nil) .nil)))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π)
    (.node (b41 π) .nil .nil) .nil)) (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil)
    (.node (b29 π) (.node (b45 π) .nil .nil) .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) (.node (b40 π) .nil .nil) .nil))
    (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) (.node
    (b44 π) .nil .nil) .nil))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node
    (b34 π) .nil .nil) .nil) (.node (b26 π) (.node (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node
    (b22 π) (.node (b38 π) .nil .nil) .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"scanexp", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40cb36 : Nat := 0
noncomputable abbrev block_0x40cb50 : Nat := 1
noncomputable abbrev block_0x40cb5b : Nat := 2
noncomputable abbrev block_0x40cb63 : Nat := 3
noncomputable abbrev block_0x40cb70 : Nat := 4
noncomputable abbrev block_0x40cb7b : Nat := 5
noncomputable abbrev block_0x40cb83 : Nat := 6
noncomputable abbrev block_0x40cb92 : Nat := 7
noncomputable abbrev block_0x40cb97 : Nat := 8
noncomputable abbrev block_0x40cb9c : Nat := 9
noncomputable abbrev block_0x40cba4 : Nat := 10
noncomputable abbrev block_0x40cba8 : Nat := 11
noncomputable abbrev block_0x40cbac : Nat := 12
noncomputable abbrev block_0x40cbb6 : Nat := 13
noncomputable abbrev block_0x40cbbe : Nat := 14
noncomputable abbrev block_0x40cbc6 : Nat := 15
noncomputable abbrev block_0x40cbd5 : Nat := 16
noncomputable abbrev block_0x40cbdd : Nat := 17
noncomputable abbrev block_0x40cbe0 : Nat := 18
noncomputable abbrev block_0x40cbe4 : Nat := 19
noncomputable abbrev block_0x40cbee : Nat := 20
noncomputable abbrev block_0x40cbf4 : Nat := 21
noncomputable abbrev block_0x40cbfc : Nat := 22
noncomputable abbrev block_0x40cbff : Nat := 23
noncomputable abbrev block_0x40cc02 : Nat := 24
noncomputable abbrev block_0x40cc07 : Nat := 25
noncomputable abbrev block_0x40cc0f : Nat := 26
noncomputable abbrev block_0x40cc24 : Nat := 27
noncomputable abbrev block_0x40cc31 : Nat := 28
noncomputable abbrev block_0x40cc40 : Nat := 29
noncomputable abbrev block_0x40cc48 : Nat := 30
noncomputable abbrev block_0x40cc4b : Nat := 31
noncomputable abbrev block_0x40cc4e : Nat := 32
noncomputable abbrev block_0x40cc53 : Nat := 33
noncomputable abbrev block_0x40cc58 : Nat := 34
noncomputable abbrev block_0x40cc6f : Nat := 35
noncomputable abbrev block_0x40cc7c : Nat := 36
noncomputable abbrev block_0x40cc84 : Nat := 37
noncomputable abbrev block_0x40cc86 : Nat := 38
noncomputable abbrev block_0x40cc89 : Nat := 39
noncomputable abbrev block_0x40cc8e : Nat := 40
noncomputable abbrev block_0x40cc9b : Nat := 41
noncomputable abbrev block_0x40cca8 : Nat := 42
noncomputable abbrev block_0x40ccb2 : Nat := 43
noncomputable abbrev block_0x40ccb7 : Nat := 44
noncomputable abbrev block_0x40ccc4 : Nat := 45

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 46 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 46 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.scanexp
