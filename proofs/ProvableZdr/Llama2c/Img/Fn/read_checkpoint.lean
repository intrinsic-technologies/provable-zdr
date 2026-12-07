/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.read_checkpoint

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x49, 0x89, 0xCF, 0x41, 0x56, 0x4D, 0x89, 0xC6, 0x41, 0x55, 0x4D, 0x89, 0xCD, 0x41,
    0x54, 0x49, 0x89, 0xF4, 0xBE, 0x10, 0x30, 0x41, 0x00, 0x55, 0x48, 0x89, 0xFD, 0x53, 0x48, 0x83,
    0xEC, 0x28, 0x48, 0x89, 0x54, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F,
    0x84, 0x77, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x14, 0x48, 0x89, 0xC1, 0xBA, 0x01, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xC3, 0xBE, 0x04, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x83, 0xF8, 0x01, 0x0F, 0x85, 0x49, 0x01, 0x00, 0x00, 0x81, 0x7C, 0x24, 0x14, 0x32, 0x34, 0x6B,
    0x61, 0x0F, 0x85, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x18, 0x48, 0x89, 0xD9, 0xBA,
    0x01, 0x00, 0x00, 0x00, 0xBE, 0x04, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xF8, 0x01, 0x0F, 0x85, 0x1A, 0x01, 0x00, 0x00, 0x8B, 0x54, 0x24, 0x18, 0x83, 0xFA, 0x02, 0x0F,
    0x85, 0x81, 0x01, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xBE, 0x1C, 0x00,
    0x00, 0x00, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x01, 0x0F, 0x85,
    0xEE, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x13, 0x48, 0x89, 0xD9, 0xBA, 0x01, 0x00, 0x00,
    0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x01, 0x0F,
    0x85, 0xCD, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x1C, 0x48, 0x89, 0xD9, 0xBA, 0x01, 0x00,
    0x00, 0x00, 0xBE, 0x04, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x01,
    0x0F, 0x85, 0xAC, 0x00, 0x00, 0x00, 0x8B, 0x44, 0x24, 0x1C, 0xBA, 0x02, 0x00, 0x00, 0x00, 0x31,
    0xF6, 0x48, 0x89, 0xDF, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x49, 0x89, 0x45, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x31, 0xF6, 0x48, 0x89, 0xEF, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41,
    0x89, 0x07, 0x41, 0x89, 0xC0, 0x83, 0xF8, 0xFF, 0x0F, 0x84, 0xB3, 0x00, 0x00, 0x00, 0x49, 0x8B,
    0x75, 0x00, 0x45, 0x31, 0xC9, 0xB9, 0x02, 0x00, 0x00, 0x00, 0x31, 0xFF, 0xBA, 0x01, 0x00, 0x00,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0x06, 0x48, 0x83, 0xF8, 0xFF, 0x74, 0x6D, 0x0F,
    0xB6, 0x4C, 0x24, 0x13, 0x48, 0x8B, 0x7C, 0x24, 0x08, 0x4C, 0x89, 0xE6, 0x48, 0x8D, 0x90, 0x00,
    0x01, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x28, 0x5B, 0x5D, 0x41, 0x5C,
    0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0xBA, 0x11, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00,
    0x00, 0xBF, 0x2A, 0x30, 0x41, 0x00, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x89, 0xEA, 0xBE, 0x13, 0x30, 0x41, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x4A, 0x30, 0x41,
    0x00, 0xBA, 0x0D, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x0D, 0x00, 0x00,
    0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0xBF, 0x3C, 0x30, 0x41, 0x00, 0xBA, 0x0D, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xBE, 0x80, 0x31,
    0x41, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 3), (0xa, 2), (0xc, 3), (0xf, 2), (0x11, 3),
    (0x14, 5), (0x19, 1), (0x1a, 3), (0x1d, 1), (0x1e, 4), (0x22, 5), (0x27, 5), (0x2c, 3),
    (0x2f, 6), (0x35, 5), (0x3a, 3), (0x3d, 5), (0x42, 3), (0x45, 5), (0x4a, 5), (0x4f, 4),
    (0x53, 6), (0x59, 8), (0x61, 6), (0x67, 5), (0x6c, 3), (0x6f, 5), (0x74, 5), (0x79, 5),
    (0x7e, 4), (0x82, 6), (0x88, 4), (0x8c, 3), (0x8f, 6), (0x95, 3), (0x98, 5), (0x9d, 5),
    (0xa2, 3), (0xa5, 5), (0xaa, 4), (0xae, 6), (0xb4, 5), (0xb9, 3), (0xbc, 5), (0xc1, 5),
    (0xc6, 5), (0xcb, 4), (0xcf, 6), (0xd5, 5), (0xda, 3), (0xdd, 5), (0xe2, 5), (0xe7, 5),
    (0xec, 4), (0xf0, 6), (0xf6, 4), (0xfa, 5), (0xff, 2), (0x101, 3), (0x104, 6), (0x10a, 5),
    (0x10f, 3), (0x112, 5), (0x117, 3), (0x11a, 4), (0x11e, 5), (0x123, 2), (0x125, 3), (0x128, 2),
    (0x12a, 5), (0x12f, 3), (0x132, 3), (0x135, 3), (0x138, 6), (0x13e, 4), (0x142, 3), (0x145, 5),
    (0x14a, 2), (0x14c, 5), (0x151, 5), (0x156, 3), (0x159, 4), (0x15d, 2), (0x15f, 5), (0x164, 5),
    (0x169, 3), (0x16c, 7), (0x173, 5), (0x178, 4), (0x17c, 1), (0x17d, 1), (0x17e, 2), (0x180, 2),
    (0x182, 2), (0x184, 2), (0x186, 1), (0x187, 5), (0x18c, 5), (0x191, 5), (0x196, 7), (0x19d, 5),
    (0x1a2, 5), (0x1a7, 5), (0x1ac, 7), (0x1b3, 3), (0x1b6, 5), (0x1bb, 2), (0x1bd, 5), (0x1c2, 5),
    (0x1c7, 5), (0x1cc, 5), (0x1d1, 5), (0x1d6, 5), (0x1db, 7), (0x1e2, 5), (0x1e7, 5), (0x1ec, 5),
    (0x1f1, 5), (0x1f6, 5), (0x1fb, 5), (0x200, 7), (0x207, 5), (0x20c, 5), (0x211, 5), (0x216, 7),
    (0x21d, 5), (0x222, 2), (0x224, 5), (0x229, 5), (0x22e, 5), (0x233, 11)]
  relocs := [⟨0x28, .plt32, "fopen", (-4)⟩, ⟨0x4b, .plt32, "fread", (-4)⟩,
    ⟨0x7a, .plt32, "fread", (-4)⟩, ⟨0xa6, .plt32, "fread", (-4)⟩, ⟨0xc7, .plt32, "fread", (-4)⟩,
    ⟨0xe8, .plt32, "fread", (-4)⟩, ⟨0x106, .pc32, "GS", (-4)⟩, ⟨0x10b, .plt32, "fseek", (-4)⟩,
    ⟨0x113, .plt32, "ftell", (-4)⟩, ⟨0x11f, .plt32, "fclose", (-4)⟩, ⟨0x12b, .plt32, "open", (-4)⟩,
    ⟨0x152, .plt32, "__mmap", (-4)⟩, ⟨0x174, .plt32, "memory_map_weights", (-4)⟩,
    ⟨0x199, .pc32, "stderr", (-4)⟩, ⟨0x19e, .plt32, "fwrite", (-4)⟩, ⟨0x1a8, .plt32, "exit", (-4)⟩,
    ⟨0x1af, .pc32, "stderr", (-4)⟩, ⟨0x1be, .plt32, "fprintf", (-4)⟩, ⟨0x1c8, .plt32, "exit", (-4)⟩,
    ⟨0x1de, .pc32, "stderr", (-4)⟩, ⟨0x1e3, .plt32, "fwrite", (-4)⟩, ⟨0x1ed, .plt32, "exit", (-4)⟩,
    ⟨0x203, .pc32, "stderr", (-4)⟩, ⟨0x208, .plt32, "fwrite", (-4)⟩, ⟨0x212, .plt32, "exit", (-4)⟩,
    ⟨0x219, .pc32, "stderr", (-4)⟩, ⟨0x225, .plt32, "fprintf", (-4)⟩, ⟨0x22f, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x11 (.node 0x2c (.node 0x79 (.node 0x10a
    (.node 0x216 .nil .nil) .nil) (.node 0x180 .nil .nil)) (.node 0xc1 (.node 0x145 .nil .nil)
    (.node 0x1c2 .nil .nil))) (.node 0x4f (.node 0x9d (.node 0x128 .nil .nil)
    (.node 0x19d .nil .nil)) (.node 0xe7 (.node 0x164 .nil .nil) (.node 0x1ec .nil .nil))))
    (.node 0x1d (.node 0x3d (.node 0x8c (.node 0x11a (.node 0x229 .nil .nil) .nil)
    (.node 0x187 .nil .nil)) (.node 0xd5 (.node 0x156 .nil .nil) (.node 0x1d6 .nil .nil)))
    (.node 0x67 (.node 0xae (.node 0x135 .nil .nil) (.node 0x1b3 .nil .nil)) (.node 0xfa
    (.node 0x178 .nil .nil) (.node 0x200 .nil .nil))))) (.node 0xc (.node 0x19 (.node 0x35
    (.node 0x82 (.node 0x112 (.node 0x222 .nil .nil) .nil) (.node 0x184 .nil .nil)) (.node 0xcb
    (.node 0x14c .nil .nil) (.node 0x1cc .nil .nil))) (.node 0x59 (.node 0xa5
    (.node 0x12f .nil .nil) (.node 0x1a7 .nil .nil)) (.node 0xf0 (.node 0x16c .nil .nil)
    (.node 0x1f6 .nil .nil)))) (.node 0x22 (.node 0x45 (.node 0x95 (.node 0x123
    (.node 0x233 .nil .nil) .nil) (.node 0x191 .nil .nil)) (.node 0xdd (.node 0x15d .nil .nil)
    (.node 0x1e2 .nil .nil))) (.node 0x6f (.node 0xb9 (.node 0x13e .nil .nil)
    (.node 0x1bb .nil .nil)) (.node 0x101 (.node 0x17d .nil .nil) (.node 0x20c .nil .nil))))))
    (.node 0x5 (.node 0xa (.node 0x14 (.node 0x2f (.node 0x7e (.node 0x10f
    (.node 0x21d .nil .nil) .nil) (.node 0x182 .nil .nil)) (.node 0xc6 (.node 0x14a .nil .nil)
    (.node 0x1c7 .nil .nil))) (.node 0x53 (.node 0xa2 (.node 0x12a .nil .nil)
    (.node 0x1a2 .nil .nil)) (.node 0xec (.node 0x169 .nil .nil) (.node 0x1f1 .nil .nil))))
    (.node 0x1e (.node 0x42 (.node 0x8f (.node 0x11e (.node 0x22e .nil .nil) .nil)
    (.node 0x18c .nil .nil)) (.node 0xda (.node 0x159 .nil .nil) (.node 0x1db .nil .nil)))
    (.node 0x6c (.node 0xb4 (.node 0x138 .nil .nil) (.node 0x1b6 .nil .nil)) (.node 0xff
    (.node 0x17c .nil .nil) (.node 0x207 .nil .nil))))) (.node 0xf (.node 0x1a (.node 0x3a
    (.node 0x88 (.node 0x117 (.node 0x224 .nil .nil) .nil) (.node 0x186 .nil .nil)) (.node 0xcf
    (.node 0x151 .nil .nil) (.node 0x1d1 .nil .nil))) (.node 0x61 (.node 0xaa
    (.node 0x132 .nil .nil) (.node 0x1ac .nil .nil)) (.node 0xf6 (.node 0x173 .nil .nil)
    (.node 0x1fb .nil .nil)))) (.node 0x27 (.node 0x4a (.node 0x98 (.node 0x125 .nil .nil)
    (.node 0x196 .nil .nil)) (.node 0xe2 (.node 0x15f .nil .nil) (.node 0x1e7 .nil .nil)))
    (.node 0x74 (.node 0xbc (.node 0x142 .nil .nil) (.node 0x1bd .nil .nil)) (.node 0x104
    (.node 0x17e .nil .nil) (.node 0x211 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0xf (.node 0x17 (.node 0x22 (.node 0x40 (.node 0x7f .nil .nil) .nil)
    (.node 0x63 .nil .nil)) (.node 0x31 (.node 0x4d .nil .nil) (.node 0x71 .nil .nil)))
    (.node 0x1b (.node 0x2a (.node 0x45 (.node 0x85 .nil .nil) .nil) (.node 0x6a .nil .nil))
    (.node 0x38 (.node 0x56 .nil .nil) (.node 0x78 .nil .nil)))) (.node 0x11 (.node 0x19
    (.node 0x25 (.node 0x42 (.node 0x83 .nil .nil) .nil) (.node 0x68 .nil .nil)) (.node 0x33
    (.node 0x53 .nil .nil) (.node 0x76 .nil .nil))) (.node 0x20 (.node 0x2c (.node 0x49 .nil .nil)
    (.node 0x6f .nil .nil)) (.node 0x3a (.node 0x5b .nil .nil) (.node 0x7d .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3] (.node [2, 1] (.node [2, 1]
    (.node [2, 2, 1] (.node [2, 3] (.node [2, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [2, 1] (.node [2, 2, 2, 2, 2, 3] .nil .nil)
    (.node [2, 2, 2, 2, 3] .nil .nil))) (.node [2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 3]
    (.node [1] .nil .nil) .nil) (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 2, 2, 3] .nil .nil) (.node [2, 2, 2, 2, 3] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 2, 3] (.node [2, 1, 3]
    (.node [2, 3] .nil .nil) .nil) (.node [2, 3] .nil .nil)) (.node [2, 2, 2, 2, 3]
    (.node [1, 2, 1] .nil .nil) (.node [2, 3] .nil .nil))) (.node [2, 1] (.node [2, 2, 2, 2, 3]
    (.node [1, 2, 2, 1] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 2, 2, 2, 1, 3]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) (.node [2, 3] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3e .nil .nil) .nil)
    (.node 0x6dff81ffc0ff39 .nil .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fd39 .nil .nil)
    (.node 0x6dff81ffc0ff39 .nil .nil))) (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff7f
    (.node 0x6c00807fc0f33e (.node 0x0 .nil .nil) .nil) (.node 0x6dff81ffc0ff3a .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff39 .nil .nil)
    (.node 0x6dff81ffc0ff39 .nil .nil)))) (.node 0x6dff81ffc0ff31 (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff39 .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0fe39 .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff3a
    (.node 0x6dff81ffc00fd7 .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 133)

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 131) (movR32Imm32Effect (π.pc code 131) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (movR32Imm32Effect (π.pc code 131) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 132) (callEffect (fun _ => (π.sym "exit")) (π.pc code 133)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 132) (ForAllInputs (DataPushPre (π.pc code 132))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 133)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 133⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 127) (movR64M64Effect (π.pc code 127) 7 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 127) (ForAllInputs (DataLoadPre (π.pc code 127) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 127) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 127) 7 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 128) (movR32Imm32Effect (π.pc code 128) 5 6 0x413180) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (movR32Imm32Effect (π.pc code 128) 5 6 0x413180) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 129) (xorR32R32Effect (π.pc code 129) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (xorR32R32Effect (π.pc code 129) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 130) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 131)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 130) (ForAllInputs (DataPushPre (π.pc code 130))) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 131)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 131⟩) #v[]
    (.terminate (.call ⟨.fn "fprintf", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 32, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (movR32Imm32Effect (π.pc code 125) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (movR32Imm32Effect (π.pc code 125) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 126) (callEffect (fun _ => (π.sym "exit")) (π.pc code 127)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 126) (ForAllInputs (DataPushPre (π.pc code 126))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 127)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 127⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movR32Imm32Effect (π.pc code 120) 5 7 0x41303c) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR32Imm32Effect (π.pc code 120) 5 7 0x41303c) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 121) (movR32Imm32Effect (π.pc code 121) 5 2 0xd) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (movR32Imm32Effect (π.pc code 121) 5 2 0xd) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 122) (movR32Imm32Effect (π.pc code 122) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (movR32Imm32Effect (π.pc code 122) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 123) (movR64M64Effect (π.pc code 123) 1 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 123) (ForAllInputs (DataLoadPre (π.pc code 123) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 123) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 123) 1 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 124) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 125)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 124) (ForAllInputs (DataPushPre (π.pc code 124))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 125)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 125⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (movR32Imm32Effect (π.pc code 118) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (movR32Imm32Effect (π.pc code 118) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 119) (callEffect (fun _ => (π.sym "exit")) (π.pc code 120)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 119) (ForAllInputs (DataPushPre (π.pc code 119))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 120)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 120⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (movR32Imm32Effect (π.pc code 113) 5 7 0x41304a) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (movR32Imm32Effect (π.pc code 113) 5 7 0x41304a) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 114) (movR32Imm32Effect (π.pc code 114) 5 2 0xd) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (movR32Imm32Effect (π.pc code 114) 5 2 0xd) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 115) (movR32Imm32Effect (π.pc code 115) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (movR32Imm32Effect (π.pc code 115) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 116) (movR64M64Effect (π.pc code 116) 1 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 116) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 116) 1 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 117) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 118)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 117) (ForAllInputs (DataPushPre (π.pc code 117))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 118)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 118⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 28, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (movR32Imm32Effect (π.pc code 111) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movR32Imm32Effect (π.pc code 111) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 112) (callEffect (fun _ => (π.sym "exit")) (π.pc code 113)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 112) (ForAllInputs (DataPushPre (π.pc code 112))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 113)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 113⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 27, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movR64M64Effect (π.pc code 106) 7 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 106) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 106) 7 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 107) (movR64R64Effect (π.pc code 107) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (movR64R64Effect (π.pc code 107) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 108) (movR32Imm32Effect (π.pc code 108) 5 6 0x413013) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movR32Imm32Effect (π.pc code 108) 5 6 0x413013) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 109) (xorR32R32Effect (π.pc code 109) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (xorR32R32Effect (π.pc code 109) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 110) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 111)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 110) (ForAllInputs (DataPushPre (π.pc code 110))) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 111)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 111⟩) #v[]
    (.terminate (.call ⟨.fn "fprintf", RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 26, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (movR32Imm32Effect (π.pc code 104) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR32Imm32Effect (π.pc code 104) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 105) (callEffect (fun _ => (π.sym "exit")) (π.pc code 106)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 105) (ForAllInputs (DataPushPre (π.pc code 105))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 106)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 106⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (movR32Imm32Effect (π.pc code 99) 5 2 0x11) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR32Imm32Effect (π.pc code 99) 5 2 0x11) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 100) (movR32Imm32Effect (π.pc code 100) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR32Imm32Effect (π.pc code 100) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 101) (movR32Imm32Effect (π.pc code 101) 5 7 0x41302a) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (movR32Imm32Effect (π.pc code 101) 5 7 0x41302a) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 1 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 102) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 102) 1 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 103) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 104)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 103) (ForAllInputs (DataPushPre (π.pc code 103))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 104)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 104⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 55), (3, 3), (4, 63), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 91) (addR64Imm8Effect (π.pc code 91) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (addR64Imm8Effect (π.pc code 91) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 92) (popR64Effect (π.pc code 92) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 92) (popR64Effect (π.pc code 92) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 92) (ForAllInputs (DataPopPre (π.pc code 92))) (popR64Effect (π.pc code 92) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 93) (popR64Effect (π.pc code 93) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 93) (popR64Effect (π.pc code 93) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 93) (ForAllInputs (DataPopPre (π.pc code 93))) (popR64Effect (π.pc code 93) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 94) (popR64Effect (π.pc code 94) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 94) (popR64Effect (π.pc code 94) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 94) (ForAllInputs (DataPopPre (π.pc code 94))) (popR64Effect (π.pc code 94) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 95) (popR64Effect (π.pc code 95) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 95) (popR64Effect (π.pc code 95) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 95) (ForAllInputs (DataPopPre (π.pc code 95))) (popR64Effect (π.pc code 95) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 96) (popR64Effect (π.pc code 96) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 96) (popR64Effect (π.pc code 96) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 96) (ForAllInputs (DataPopPre (π.pc code 96))) (popR64Effect (π.pc code 96) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 97) (popR64Effect (π.pc code 97) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 97) (popR64Effect (π.pc code 97) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 97) (ForAllInputs (DataPopPre (π.pc code 97))) (popR64Effect (π.pc code 97) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 98) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 98) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 98) (ForAllInputs (DataRetPre (π.pc code 98))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (movzxR32M8Effect (π.pc code 86) 5 1 (.sib 4 none 0 (.d8 0x13))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 86) (ForAllInputs (DataLoadPre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x13)) s ((π.pc code 86) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 86) 5 1 (.sib 4 none 0 (.d8 0x13))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 87) (movR64M64Effect (π.pc code 87) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 87) (ForAllInputs (DataLoadPre (π.pc code 87) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 87) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 87) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 88) (movR64R64Effect (π.pc code 88) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR64R64Effect (π.pc code 88) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 89) (leaR64Effect (π.pc code 89) 2 (.base 0 (.d32 0x100))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR64Effect (π.pc code 89) 2 (.base 0 (.d32 0x100))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 90) (callEffect (fun _ => (π.sym "memory_map_weights")) (π.pc code 91)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 90) (ForAllInputs (DataPushPre (π.pc code 90))) (callEffect (fun _ => (π.sym "memory_map_weights")) (π.pc code 91)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 91⟩) #v[]
    (.terminate (.call ⟨.fn "memory_map_weights", RegMap.args [(0, 0), (1, 55), (2, 61), (3, 3), (4, 63), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 83) (ForAllInputs (DataStorePre (π.pc code 83) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 83) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 83) 0 (.base 14 .none)) (Reg.operands [.gpr 0, .gpr 14] [])) #v[0, 14]
    (.letOp (n := 56) (.out (π.pc code 84) (cmpR64Imm8Effect (π.pc code 84) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (cmpR64Imm8Effect (π.pc code 84) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 27, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 21, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movR64M64Effect (π.pc code 77) 6 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 77) (ForAllInputs (DataLoadPre (π.pc code 77) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 77) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 77) 6 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 78) (xorR32R32Effect (π.pc code 78) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (xorR32R32Effect (π.pc code 78) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 79) (movR32Imm32Effect (π.pc code 79) 5 1 0x2) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR32Imm32Effect (π.pc code 79) 5 1 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 80) (xorR32R32Effect (π.pc code 80) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (xorR32R32Effect (π.pc code 80) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 81) (movR32Imm32Effect (π.pc code 81) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movR32Imm32Effect (π.pc code 81) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 82) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 83)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 82) (ForAllInputs (DataPushPre (π.pc code 82))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 83)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 83⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 59), (2, 63), (3, 3), (4, 65), (5, 5), (6, 55), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.base 15 .none) s ((π.pc code 73) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 73) 0 (.base 15 .none)) (Reg.operands [.gpr 0, .gpr 15] [])) #v[0, 15]
    (.letOp (n := 56) (.out (π.pc code 74) (movR32R32Effect (π.pc code 74) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR32R32Effect (π.pc code 74) 3 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 75) (cmpR32Imm8Effect (π.pc code 75) 3 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (cmpR32Imm8Effect (π.pc code 75) 3 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 29, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 19, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (xorR32R32Effect (π.pc code 69) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (xorR32R32Effect (π.pc code 69) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 70) (movR64R64Effect (π.pc code 70) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (movR64R64Effect (π.pc code 70) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 71) (xorR32R32Effect (π.pc code 71) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (xorR32R32Effect (π.pc code 71) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 72) (callEffect (fun _ => (π.sym "open")) (π.pc code 73)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 72) (ForAllInputs (DataPushPre (π.pc code 72))) (callEffect (fun _ => (π.sym "open")) (π.pc code 73)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 73⟩) #v[]
    (.terminate (.call ⟨.fn "open", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 18, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movR64R64Effect (π.pc code 66) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movR64R64Effect (π.pc code 66) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 67) (ForAllInputs (DataStorePre (π.pc code 67) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 67) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 67) 0 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[0, 13]
    (.letOp (n := 58) (.out (π.pc code 68) (callEffect (fun _ => (π.sym "fclose")) (π.pc code 69)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 68) (ForAllInputs (DataPushPre (π.pc code 68))) (callEffect (fun _ => (π.sym "fclose")) (π.pc code 69)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 69⟩) #v[]
    (.terminate (.call ⟨.fn "fclose", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movR64R64Effect (π.pc code 64) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR64R64Effect (π.pc code 64) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 65) (callEffect (fun _ => (π.sym "ftell")) (π.pc code 66)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 65) (ForAllInputs (DataPushPre (π.pc code 65))) (callEffect (fun _ => (π.sym "ftell")) (π.pc code 66)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 66⟩) #v[]
    (.terminate (.call ⟨.fn "ftell", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR32M32LowEffect (π.pc code 58) 0 (.sib 4 none 0 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s ((π.pc code 58) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 58) 0 (.sib 4 none 0 (.d8 0x1c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 59) (movR32Imm32Effect (π.pc code 59) 5 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR32Imm32Effect (π.pc code 59) 5 2 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 60) (xorR32R32Effect (π.pc code 60) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (xorR32R32Effect (π.pc code 60) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 61) (movR64R64Effect (π.pc code 61) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR64R64Effect (π.pc code 61) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 62) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 62) 0 (.rip (π.rel32 code 6))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 63) (callEffect (fun _ => (π.sym "fseek")) (π.pc code 64)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 63) (ForAllInputs (DataPushPre (π.pc code 63))) (callEffect (fun _ => (π.sym "fseek")) (π.pc code 64)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 64⟩) #v[]
    (.terminate (.call ⟨.fn "fseek", RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 64), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (cmpR64Imm8Effect (π.pc code 56) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (cmpR64Imm8Effect (π.pc code 56) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 7 (.sib 4 none 0 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 7 (.sib 4 none 0 (.d8 0x1c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 52) (movR64R64Effect (π.pc code 52) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR64R64Effect (π.pc code 52) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 53) (movR32Imm32Effect (π.pc code 53) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32Imm32Effect (π.pc code 53) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 54) (movR32Imm32Effect (π.pc code 54) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32Imm32Effect (π.pc code 54) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 55) (callEffect (fun _ => (π.sym "fread")) (π.pc code 56)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 55) (ForAllInputs (DataPushPre (π.pc code 55))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 56)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 56⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 63), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (cmpR64Imm8Effect (π.pc code 49) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR64Imm8Effect (π.pc code 49) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (leaR64Effect (π.pc code 44) 7 (.sib 4 none 0 (.d8 0x13))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (leaR64Effect (π.pc code 44) 7 (.sib 4 none 0 (.d8 0x13))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 45) (movR64R64Effect (π.pc code 45) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64R64Effect (π.pc code 45) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 46) (movR32Imm32Effect (π.pc code 46) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR32Imm32Effect (π.pc code 46) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 47) (movR32Imm32Effect (π.pc code 47) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32Imm32Effect (π.pc code 47) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 48) (callEffect (fun _ => (π.sym "fread")) (π.pc code 49)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 48) (ForAllInputs (DataPushPre (π.pc code 48))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 49)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 49⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 63), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (cmpR64Imm8Effect (π.pc code 42) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (cmpR64Imm8Effect (π.pc code 42) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 38) (movR32Imm32Effect (π.pc code 38) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32Imm32Effect (π.pc code 38) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 39) (movR32Imm32Effect (π.pc code 39) 5 6 0x1c) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR32Imm32Effect (π.pc code 39) 5 6 0x1c) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 41) (callEffect (fun _ => (π.sym "fread")) (π.pc code 42)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 41) (ForAllInputs (DataPushPre (π.pc code 41))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 42)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 42⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR32M32LowEffect (π.pc code 34) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 34) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 34) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 35) (cmpR32Imm8Effect (π.pc code 35) 3 2 0x2) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (cmpR32Imm8Effect (π.pc code 35) 3 2 0x2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (cmpR64Imm8Effect (π.pc code 32) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (cmpR64Imm8Effect (π.pc code 32) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (leaR64Effect (π.pc code 27) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (leaR64Effect (π.pc code 27) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 29) (movR32Imm32Effect (π.pc code 29) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32Imm32Effect (π.pc code 29) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 30) (movR32Imm32Effect (π.pc code 30) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR32Imm32Effect (π.pc code 30) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 31) (callEffect (fun _ => (π.sym "fread")) (π.pc code 32)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 31) (ForAllInputs (DataPushPre (π.pc code 31))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 32)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 32⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 63), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (cmpMImm32Effect (π.pc code 25) 8 32 (.sib 4 none 0 (.d8 0x14)) 0x616b3432) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 25) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 25) 8 32 (.sib 4 none 0 (.d8 0x14)) 0x616b3432) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (cmpR64Imm8Effect (π.pc code 23) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpR64Imm8Effect (π.pc code 23) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (leaR64Effect (π.pc code 17) 7 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (leaR64Effect (π.pc code 17) 7 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "fread")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 61), (4, 65), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (testR64R64Effect (π.pc code 15) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (testR64R64Effect (π.pc code 15) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 15 1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 1] []) (.reg (.gpr 15))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 15 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 8] []) (.reg (.gpr 14))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 14 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 13 9) (EffectPart.reads (.reg (.gpr 13)) [.gpr 9] []) (.reg (.gpr 13))) #v[9]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 13 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 71) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 6 0x413010) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 6 0x413010) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.out (π.pc code 9) (pushR64Effect (π.pc code 9) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[67, 5]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (pushR64Effect (π.pc code 9) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 75) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 77) (.out (π.pc code 11) (pushR64Effect (π.pc code 11) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[73, 3]
    (.letOp (n := 78) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (pushR64Effect (π.pc code 11) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[73, 3]
    (.letOp (n := 79) (.out (π.pc code 12) (subR64Imm8Effect (π.pc code 12) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[77]
    (.letOp (n := 80) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (subR64Imm8Effect (π.pc code 12) 4 0x28) (Reg.operands [.gpr 4] [])) #v[77]
    (.letOp (n := 81) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 13) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 79]
    (.letOp (n := 82) (.out (π.pc code 14) (callEffect (fun _ => (π.sym "fopen")) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[79]
    (.letOp (n := 83) (.exec (π.pc code 14) (ForAllInputs (DataPushPre (π.pc code 14))) (callEffect (fun _ => (π.sym "fopen")) (π.pc code 15)) (Reg.operands [.gpr 4] [])) #v[79]
    (.letOp (n := 84) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.fn "fopen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 82), (5, 75), (6, 71), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 69), (13, 65), (14, 61), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 84) })))))))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil)
    (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node
    (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node (b21 π) .nil .nil)
    (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node
    (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) .nil .nil)
    (.node (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) (.node
    (b26 π) .nil .nil)) (.node (b14 π) (.node (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"read_checkpoint", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x401f60 : Nat := 0
noncomputable abbrev block_0x401f8c : Nat := 1
noncomputable abbrev block_0x401f95 : Nat := 2
noncomputable abbrev block_0x401faf : Nat := 3
noncomputable abbrev block_0x401fb9 : Nat := 4
noncomputable abbrev block_0x401fc7 : Nat := 5
noncomputable abbrev block_0x401fde : Nat := 6
noncomputable abbrev block_0x401fe8 : Nat := 7
noncomputable abbrev block_0x401ff5 : Nat := 8
noncomputable abbrev block_0x40200a : Nat := 9
noncomputable abbrev block_0x402014 : Nat := 10
noncomputable abbrev block_0x40202b : Nat := 11
noncomputable abbrev block_0x402035 : Nat := 12
noncomputable abbrev block_0x40204c : Nat := 13
noncomputable abbrev block_0x402056 : Nat := 14
noncomputable abbrev block_0x40206f : Nat := 15
noncomputable abbrev block_0x402077 : Nat := 16
noncomputable abbrev block_0x402083 : Nat := 17
noncomputable abbrev block_0x40208f : Nat := 18
noncomputable abbrev block_0x40209e : Nat := 19
noncomputable abbrev block_0x4020b6 : Nat := 20
noncomputable abbrev block_0x4020bf : Nat := 21
noncomputable abbrev block_0x4020d8 : Nat := 22
noncomputable abbrev block_0x4020e7 : Nat := 23
noncomputable abbrev block_0x402102 : Nat := 24
noncomputable abbrev block_0x40210c : Nat := 25
noncomputable abbrev block_0x402122 : Nat := 26
noncomputable abbrev block_0x40212c : Nat := 27
noncomputable abbrev block_0x402147 : Nat := 28
noncomputable abbrev block_0x402151 : Nat := 29
noncomputable abbrev block_0x40216c : Nat := 30
noncomputable abbrev block_0x402176 : Nat := 31
noncomputable abbrev block_0x402189 : Nat := 32
noncomputable abbrev block_0x402193 : Nat := 33

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 34 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 34 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.read_checkpoint
