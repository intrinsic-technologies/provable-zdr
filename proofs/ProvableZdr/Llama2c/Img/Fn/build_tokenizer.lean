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
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.build_tokenizer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x4C, 0x63, 0xEA, 0x41, 0x54, 0x4D, 0x89, 0xEF, 0x55, 0x48,
    0x89, 0xFD, 0x53, 0x48, 0x89, 0xF3, 0x48, 0x83, 0xEC, 0x18, 0x44, 0x89, 0x6F, 0x18, 0x4A, 0x8D,
    0x3C, 0xED, 0x00, 0x00, 0x00, 0x00, 0x49, 0xC1, 0xE5, 0x02, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C,
    0x89, 0xEF, 0x48, 0x89, 0x45, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00,
    0x00, 0x00, 0x00, 0xBE, 0x10, 0x30, 0x41, 0x00, 0x48, 0x89, 0xDF, 0x48, 0x89, 0x45, 0x08, 0x0F,
    0x11, 0x45, 0x20, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x45, 0x10, 0x00,
    0x00, 0x00, 0x00, 0x0F, 0x11, 0x45, 0x30, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F,
    0x11, 0x45, 0x40, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x45, 0x50, 0x66,
    0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x45, 0x60, 0x66, 0x0F, 0x6F, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x0F, 0x11, 0x45, 0x70, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F,
    0x11, 0x85, 0x80, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11,
    0x85, 0x90, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85,
    0xA0, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xB0,
    0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xC0, 0x00,
    0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xD0, 0x00, 0x00,
    0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xE0, 0x00, 0x00, 0x00,
    0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xF0, 0x00, 0x00, 0x00, 0x66,
    0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x00, 0x01, 0x00, 0x00, 0x66, 0x0F,
    0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x10, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x20, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x30, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x40, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x0F, 0x11, 0x85, 0x50, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x0F, 0x11, 0x85, 0x60, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0x11, 0x85, 0x70, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F,
    0x11, 0x85, 0x80, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11,
    0x85, 0x90, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85,
    0xA0, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xB0,
    0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xC0, 0x01,
    0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xD0, 0x01, 0x00,
    0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xE0, 0x01, 0x00, 0x00,
    0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0xF0, 0x01, 0x00, 0x00, 0x66,
    0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x00, 0x02, 0x00, 0x00, 0x66, 0x0F,
    0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x85, 0x10, 0x02, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0x04, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x7D, 0x1C, 0x48,
    0x89, 0xC1, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x49, 0x89, 0xC4, 0xBE, 0x04, 0x00, 0x00, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x01, 0x0F, 0x85, 0xBC, 0x00, 0x00, 0x00, 0x31, 0xDB,
    0x45, 0x85, 0xFF, 0x0F, 0x8E, 0x9A, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x7D, 0x08, 0x4C, 0x89, 0xE1, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xBE, 0x04, 0x00, 0x00,
    0x00, 0x48, 0x01, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x01, 0x0F, 0x85, 0x87,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xE1, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xBE, 0x04, 0x00, 0x00, 0x00,
    0x48, 0x8D, 0x7C, 0x24, 0x0C, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x01, 0x75, 0x6A,
    0x44, 0x8B, 0x7C, 0x24, 0x0C, 0x48, 0x8B, 0x45, 0x00, 0x41, 0x8D, 0x7F, 0x01, 0x4C, 0x8D, 0x34,
    0x58, 0x48, 0x63, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x63, 0xF7, 0x4C, 0x89, 0xE1, 0xBA,
    0x01, 0x00, 0x00, 0x00, 0x49, 0x89, 0x06, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x83, 0xF8, 0x01, 0x75, 0x35, 0x48, 0x8B, 0x55, 0x00, 0x48, 0x63, 0x44, 0x24, 0x0C, 0x48, 0x8B,
    0x14, 0x5A, 0x48, 0x83, 0xC3, 0x04, 0xC6, 0x04, 0x02, 0x00, 0x49, 0x39, 0xDD, 0x0F, 0x85, 0x6D,
    0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x18, 0x5B,
    0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0xBF, 0x6A, 0x30, 0x41, 0x00, 0xBA,
    0x0C, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDA, 0xBE, 0x58, 0x30, 0x41, 0x00, 0x31, 0xC0,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x90]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 3), (0x9, 2), (0xb, 3), (0xe, 1), (0xf, 3),
    (0x12, 1), (0x13, 3), (0x16, 4), (0x1a, 4), (0x1e, 8), (0x26, 4), (0x2a, 5), (0x2f, 3),
    (0x32, 4), (0x36, 5), (0x3b, 8), (0x43, 5), (0x48, 3), (0x4b, 4), (0x4f, 4), (0x53, 8),
    (0x5b, 8), (0x63, 4), (0x67, 8), (0x6f, 4), (0x73, 8), (0x7b, 4), (0x7f, 8), (0x87, 4),
    (0x8b, 8), (0x93, 4), (0x97, 8), (0x9f, 7), (0xa6, 8), (0xae, 7), (0xb5, 8), (0xbd, 7),
    (0xc4, 8), (0xcc, 7), (0xd3, 8), (0xdb, 7), (0xe2, 8), (0xea, 7), (0xf1, 8), (0xf9, 7),
    (0x100, 8), (0x108, 7), (0x10f, 8), (0x117, 7), (0x11e, 8), (0x126, 7), (0x12d, 8), (0x135, 7),
    (0x13c, 8), (0x144, 7), (0x14b, 8), (0x153, 7), (0x15a, 8), (0x162, 7), (0x169, 8), (0x171, 7),
    (0x178, 8), (0x180, 7), (0x187, 8), (0x18f, 7), (0x196, 8), (0x19e, 7), (0x1a5, 8), (0x1ad, 7),
    (0x1b4, 8), (0x1bc, 7), (0x1c3, 8), (0x1cb, 7), (0x1d2, 8), (0x1da, 7), (0x1e1, 8), (0x1e9, 7),
    (0x1f0, 8), (0x1f8, 7), (0x1ff, 8), (0x207, 7), (0x20e, 8), (0x216, 7), (0x21d, 5), (0x222, 3),
    (0x225, 6), (0x22b, 4), (0x22f, 3), (0x232, 5), (0x237, 3), (0x23a, 5), (0x23f, 5), (0x244, 4),
    (0x248, 6), (0x24e, 2), (0x250, 3), (0x253, 6), (0x259, 7), (0x260, 4), (0x264, 3), (0x267, 5),
    (0x26c, 5), (0x271, 3), (0x274, 5), (0x279, 4), (0x27d, 6), (0x283, 3), (0x286, 5), (0x28b, 5),
    (0x290, 5), (0x295, 5), (0x29a, 4), (0x29e, 2), (0x2a0, 5), (0x2a5, 4), (0x2a9, 4), (0x2ad, 4),
    (0x2b1, 3), (0x2b4, 5), (0x2b9, 3), (0x2bc, 3), (0x2bf, 5), (0x2c4, 3), (0x2c7, 3), (0x2ca, 5),
    (0x2cf, 4), (0x2d3, 2), (0x2d5, 4), (0x2d9, 5), (0x2de, 4), (0x2e2, 4), (0x2e6, 4), (0x2ea, 3),
    (0x2ed, 6), (0x2f3, 3), (0x2f6, 5), (0x2fb, 4), (0x2ff, 1), (0x300, 1), (0x301, 2), (0x303, 2),
    (0x305, 2), (0x307, 2), (0x309, 1), (0x30a, 5), (0x30f, 5), (0x314, 5), (0x319, 7), (0x320, 5),
    (0x325, 5), (0x32a, 5), (0x32f, 7), (0x336, 3), (0x339, 5), (0x33e, 2), (0x340, 5), (0x345, 5),
    (0x34a, 5), (0x34f, 1)]
  relocs := [⟨0x2b, .plt32, "malloc", (-4)⟩, ⟨0x37, .plt32, "malloc", (-4)⟩,
    ⟨0x3f, .pc32, ".rodata", 1196⟩, ⟨0x57, .pc32, ".rodata", 1212⟩, ⟨0x6b, .pc32, ".rodata", 1228⟩,
    ⟨0x77, .pc32, ".rodata", 1244⟩, ⟨0x83, .pc32, ".rodata", 1260⟩, ⟨0x8f, .pc32, ".rodata", 1276⟩,
    ⟨0x9b, .pc32, ".rodata", 1292⟩, ⟨0xaa, .pc32, ".rodata", 1308⟩, ⟨0xb9, .pc32, ".rodata", 1324⟩,
    ⟨0xc8, .pc32, ".rodata", 1340⟩, ⟨0xd7, .pc32, ".rodata", 1356⟩, ⟨0xe6, .pc32, ".rodata", 1372⟩,
    ⟨0xf5, .pc32, ".rodata", 1388⟩, ⟨0x104, .pc32, ".rodata", 1404⟩,
    ⟨0x113, .pc32, ".rodata", 1420⟩, ⟨0x122, .pc32, ".rodata", 1436⟩,
    ⟨0x131, .pc32, ".rodata", 1452⟩, ⟨0x140, .pc32, ".rodata", 1468⟩,
    ⟨0x14f, .pc32, ".rodata", 1484⟩, ⟨0x15e, .pc32, ".rodata", 1500⟩,
    ⟨0x16d, .pc32, ".rodata", 1516⟩, ⟨0x17c, .pc32, ".rodata", 1532⟩,
    ⟨0x18b, .pc32, ".rodata", 1548⟩, ⟨0x19a, .pc32, ".rodata", 1564⟩,
    ⟨0x1a9, .pc32, ".rodata", 1580⟩, ⟨0x1b8, .pc32, ".rodata", 1596⟩,
    ⟨0x1c7, .pc32, ".rodata", 1612⟩, ⟨0x1d6, .pc32, ".rodata", 1628⟩,
    ⟨0x1e5, .pc32, ".rodata", 1644⟩, ⟨0x1f4, .pc32, ".rodata", 1660⟩,
    ⟨0x203, .pc32, ".rodata", 1676⟩, ⟨0x212, .pc32, ".rodata", 1692⟩,
    ⟨0x21e, .plt32, "fopen", (-4)⟩, ⟨0x240, .plt32, "fread", (-4)⟩, ⟨0x275, .plt32, "fread", (-4)⟩,
    ⟨0x296, .plt32, "fread", (-4)⟩, ⟨0x2b5, .plt32, "malloc", (-4)⟩, ⟨0x2cb, .plt32, "fread", (-4)⟩,
    ⟨0x2f7, .plt32, "fclose", (-4)⟩, ⟨0x31c, .pc32, "stderr", (-4)⟩,
    ⟨0x321, .plt32, "fwrite", (-4)⟩, ⟨0x32b, .plt32, "exit", (-4)⟩, ⟨0x332, .pc32, "stderr", (-4)⟩,
    ⟨0x341, .plt32, "fprintf", (-4)⟩, ⟨0x34b, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xf (.node 0x2f (.node 0x87 (.node 0x171
    (.node 0x2ca .nil .nil) .nil) (.node 0x244 (.node 0x345 .nil .nil) .nil)) (.node 0xf9
    (.node 0x1e9 (.node 0x303 .nil .nil) .nil) (.node 0x28b .nil .nil))) (.node 0x53 (.node 0xbd
    (.node 0x1ad (.node 0x2ea .nil .nil) .nil) (.node 0x267 .nil .nil)) (.node 0x135 (.node 0x222
    (.node 0x320 .nil .nil) .nil) (.node 0x2ad .nil .nil)))) (.node 0x1a (.node 0x43 (.node 0x9f
    (.node 0x18f (.node 0x2d9 .nil .nil) .nil) (.node 0x253 .nil .nil)) (.node 0x117 (.node 0x207
    (.node 0x30a .nil .nil) .nil) (.node 0x29e .nil .nil))) (.node 0x6f (.node 0xdb (.node 0x1cb
    (.node 0x2fb .nil .nil) .nil) (.node 0x279 .nil .nil)) (.node 0x153 (.node 0x232
    (.node 0x336 .nil .nil) .nil) (.node 0x2bc .nil .nil))))) (.node 0xb (.node 0x13 (.node 0x36
    (.node 0x93 (.node 0x180 (.node 0x2d3 .nil .nil) .nil) (.node 0x24e
    (.node 0x34f .nil .nil) .nil)) (.node 0x108 (.node 0x1f8 (.node 0x307 .nil .nil) .nil)
    (.node 0x295 .nil .nil))) (.node 0x63 (.node 0xcc (.node 0x1bc (.node 0x2f3 .nil .nil) .nil)
    (.node 0x271 .nil .nil)) (.node 0x144 (.node 0x22b (.node 0x32a .nil .nil) .nil)
    (.node 0x2b4 .nil .nil)))) (.node 0x26 (.node 0x4b (.node 0xae (.node 0x19e
    (.node 0x2e2 .nil .nil) .nil) (.node 0x260 .nil .nil)) (.node 0x126 (.node 0x216
    (.node 0x314 .nil .nil) .nil) (.node 0x2a5 .nil .nil))) (.node 0x7b (.node 0xea (.node 0x1da
    (.node 0x300 .nil .nil) .nil) (.node 0x283 .nil .nil)) (.node 0x162 (.node 0x23a
    (.node 0x33e .nil .nil) .nil) (.node 0x2c4 .nil .nil)))))) (.node 0x4 (.node 0x9 (.node 0x12
    (.node 0x32 (.node 0x8b (.node 0x178 (.node 0x2cf .nil .nil) .nil) (.node 0x248
    (.node 0x34a .nil .nil) .nil)) (.node 0x100 (.node 0x1f0 (.node 0x305 .nil .nil) .nil)
    (.node 0x290 .nil .nil))) (.node 0x5b (.node 0xc4 (.node 0x1b4 (.node 0x2ed .nil .nil) .nil)
    (.node 0x26c .nil .nil)) (.node 0x13c (.node 0x225 (.node 0x325 .nil .nil) .nil)
    (.node 0x2b1 .nil .nil)))) (.node 0x1e (.node 0x48 (.node 0xa6 (.node 0x196
    (.node 0x2de .nil .nil) .nil) (.node 0x259 .nil .nil)) (.node 0x11e (.node 0x20e
    (.node 0x30f .nil .nil) .nil) (.node 0x2a0 .nil .nil))) (.node 0x73 (.node 0xe2 (.node 0x1d2
    (.node 0x2ff .nil .nil) .nil) (.node 0x27d .nil .nil)) (.node 0x15a (.node 0x237
    (.node 0x339 .nil .nil) .nil) (.node 0x2bf .nil .nil))))) (.node 0xe (.node 0x16 (.node 0x3b
    (.node 0x97 (.node 0x187 (.node 0x2d5 .nil .nil) .nil) (.node 0x250 .nil .nil)) (.node 0x10f
    (.node 0x1ff (.node 0x309 .nil .nil) .nil) (.node 0x29a .nil .nil))) (.node 0x67 (.node 0xd3
    (.node 0x1c3 (.node 0x2f6 .nil .nil) .nil) (.node 0x274 .nil .nil)) (.node 0x14b (.node 0x22f
    (.node 0x32f .nil .nil) .nil) (.node 0x2b9 .nil .nil)))) (.node 0x2a (.node 0x4f (.node 0xb5
    (.node 0x1a5 (.node 0x2e6 .nil .nil) .nil) (.node 0x264 .nil .nil)) (.node 0x12d (.node 0x21d
    (.node 0x319 .nil .nil) .nil) (.node 0x2a9 .nil .nil))) (.node 0x7f (.node 0xf1 (.node 0x1e1
    (.node 0x301 .nil .nil) .nil) (.node 0x286 .nil .nil)) (.node 0x169 (.node 0x23f
    (.node 0x340 .nil .nil) .nil) (.node 0x2c7 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0xf (.node 0x20 (.node 0x57 (.node 0x72 .nil .nil)
    (.node 0x98 .nil .nil)) (.node 0x64 (.node 0x82 .nil .nil) .nil)) (.node 0x3c (.node 0x5f
    (.node 0x7a .nil .nil) (.node 0x9f .nil .nil)) (.node 0x6b (.node 0x8b .nil .nil) .nil)))
    (.node 0x12 (.node 0x2e (.node 0x59 (.node 0x74 .nil .nil) (.node 0x9a .nil .nil)) (.node 0x65
    (.node 0x89 .nil .nil) .nil)) (.node 0x4a (.node 0x61 (.node 0x80 .nil .nil)
    (.node 0xa1 .nil .nil)) (.node 0x6d (.node 0x93 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 3] (.node [2, 1, 3]
    (.node [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (.node [2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [1] (.node [2, 2, 2, 2, 1, 2, 1] .nil .nil) .nil))
    (.node [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (.node [2, 1]
    (.node [2, 2, 2, 1, 2, 3] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 1]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil)))
    (.node [2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1]
    (.node [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (.node [2, 2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 2, 3] .nil .nil) (.node [2, 2, 2, 2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 2, 3] (.node [2, 3] .nil .nil) .nil))
    (.node [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3] (.node [2, 4, 1] (.node [2, 1] .nil .nil)
    (.node [1] .nil .nil)) (.node [2, 2, 2, 2, 3] (.node [2, 2, 2, 2, 3] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f (.node 0x6dff81ff40ffff (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0ff7a .nil .nil) .nil)) (.node 0x6dff81ff40ffff (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff39 .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil))) (.node 0x6dff81ff40ff3f (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0ef39 (.node 0x6dff81ffc03f7e .nil .nil) (.node 0x6dff81ffc0ff3a .nil .nil))
    (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0ff77 (.node 0x6dff81ffc0ff7b .nil .nil) (.node 0x0 .nil .nil))
    (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff39 .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 161)

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (movR32Imm32Effect (π.pc code 159) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR32Imm32Effect (π.pc code 159) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 160) (callEffect (fun _ => (π.sym "exit")) (π.pc code 161)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 160) (ForAllInputs (DataPushPre (π.pc code 160))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 161)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 161⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 26, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 154) (movR64M64Effect (π.pc code 154) 7 (.rip (π.rel32 code 44))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataLoadPre (π.pc code 154) (fun s => AddrMode.addr (.rip (π.rel32 code 44)) s ((π.pc code 154) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 154) 7 (.rip (π.rel32 code 44))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 155) (movR64R64Effect (π.pc code 155) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR64R64Effect (π.pc code 155) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 156) (movR32Imm32Effect (π.pc code 156) 5 6 0x413058) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (movR32Imm32Effect (π.pc code 156) 5 6 0x413058) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 157) (xorR32R32Effect (π.pc code 157) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (xorR32R32Effect (π.pc code 157) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 158) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 159)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 158) (ForAllInputs (DataPushPre (π.pc code 158))) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 159)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 159⟩) #v[]
    (.terminate (.call ⟨.fn "fprintf", RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 152) (movR32Imm32Effect (π.pc code 152) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (movR32Imm32Effect (π.pc code 152) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 153) (callEffect (fun _ => (π.sym "exit")) (π.pc code 154)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 153) (ForAllInputs (DataPushPre (π.pc code 153))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 154)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 154⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (movR32Imm32Effect (π.pc code 147) 5 7 0x41306a) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (movR32Imm32Effect (π.pc code 147) 5 7 0x41306a) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 148) (movR32Imm32Effect (π.pc code 148) 5 2 0xc) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (movR32Imm32Effect (π.pc code 148) 5 2 0xc) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 149) (movR32Imm32Effect (π.pc code 149) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR32Imm32Effect (π.pc code 149) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 150) (movR64M64Effect (π.pc code 150) 1 (.rip (π.rel32 code 41))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 150) (ForAllInputs (DataLoadPre (π.pc code 150) (fun s => AddrMode.addr (.rip (π.rel32 code 41)) s ((π.pc code 150) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 150) 1 (.rip (π.rel32 code 41))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 151) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 152)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 151) (ForAllInputs (DataPushPre (π.pc code 151))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 152)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 152⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (addR64Imm8Effect (π.pc code 139) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (addR64Imm8Effect (π.pc code 139) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 140) (popR64Effect (π.pc code 140) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 140) (popR64Effect (π.pc code 140) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 140) (ForAllInputs (DataPopPre (π.pc code 140))) (popR64Effect (π.pc code 140) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 141) (popR64Effect (π.pc code 141) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 141) (popR64Effect (π.pc code 141) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 141) (ForAllInputs (DataPopPre (π.pc code 141))) (popR64Effect (π.pc code 141) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 142) (popR64Effect (π.pc code 142) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 142) (popR64Effect (π.pc code 142) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 142) (ForAllInputs (DataPopPre (π.pc code 142))) (popR64Effect (π.pc code 142) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 143) (popR64Effect (π.pc code 143) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 143) (popR64Effect (π.pc code 143) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 143) (ForAllInputs (DataPopPre (π.pc code 143))) (popR64Effect (π.pc code 143) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 144) (popR64Effect (π.pc code 144) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 144) (popR64Effect (π.pc code 144) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 144) (ForAllInputs (DataPopPre (π.pc code 144))) (popR64Effect (π.pc code 144) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 145) (popR64Effect (π.pc code 145) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 145) (popR64Effect (π.pc code 145) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 145) (ForAllInputs (DataPopPre (π.pc code 145))) (popR64Effect (π.pc code 145) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 146) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 146) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 146) (ForAllInputs (DataRetPre (π.pc code 146))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 137) (movR64R64Effect (π.pc code 137) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (movR64R64Effect (π.pc code 137) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 138) (callEffect (fun _ => (π.sym "fclose")) (π.pc code 139)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 138) (ForAllInputs (DataPushPre (π.pc code 138))) (callEffect (fun _ => (π.sym "fclose")) (π.pc code 139)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 139⟩) #v[]
    (.terminate (.call ⟨.fn "fclose", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (movR64M64Effect (π.pc code 130) 2 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 130) (ForAllInputs (DataLoadPre (π.pc code 130) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 130) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 130) 2 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 131) (movsxdR64M32Effect (π.pc code 131) 5 0 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 131) (ForAllInputs (DataLoadPre (π.pc code 131) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 131) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 131) 5 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 132) (movR64M64Effect (π.pc code 132) 2 (.sib 2 (some 3) 1 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 3] []) (.reg (.gpr 2))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 132) (ForAllInputs (DataLoadPre (π.pc code 132) (fun s => AddrMode.addr (.sib 2 (some 3) 1 .none) s ((π.pc code 132) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 132) 2 (.sib 2 (some 3) 1 .none)) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.out (π.pc code 133) (addR64Imm8Effect (π.pc code 133) 3 0x4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (addR64Imm8Effect (π.pc code 133) 3 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 134) (ForAllInputs (DataStorePre (π.pc code 134) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 134) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 134) (.sib 2 (some 0) 0 .none) 0x0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[59, 57]
    (.letOp (n := 64) (.out (π.pc code 135) (cmpR64R64Effect (π.pc code 135) 13 3) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 3] []) (.flag .ZF)) #v[13, 61]
    (.letOp (n := 65) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (cmpR64R64Effect (π.pc code 135) 13 3) (Reg.operands [.gpr 13, .gpr 3] [])) #v[13, 61]
    (.letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 12, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 61), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 20, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 61), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 128) (cmpR64Imm8Effect (π.pc code 128) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (cmpR64Imm8Effect (π.pc code 128) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (movsxdR64R32Effect (π.pc code 122) 3 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (movsxdR64R32Effect (π.pc code 122) 3 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 123) (movR64R64Effect (π.pc code 123) 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (movR64R64Effect (π.pc code 123) 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 124) (movR32Imm32Effect (π.pc code 124) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movR32Imm32Effect (π.pc code 124) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 125) (ForAllInputs (DataStorePre (π.pc code 125) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 125) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 125) 0 (.base 14 .none)) (Reg.operands [.gpr 0, .gpr 14] [])) #v[0, 14]
    (.letOp (n := 62) (.out (π.pc code 126) (movR64R64Effect (π.pc code 126) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR64R64Effect (π.pc code 126) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.out (π.pc code 127) (callEffect (fun _ => (π.sym "fread")) (π.pc code 128)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 127) (ForAllInputs (DataPushPre (π.pc code 127))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 128)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 128⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 64), (5, 5), (6, 55), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 18, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (movR32M32Effect (π.pc code 116) 15 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 116) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 116) 15 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 117) (movR64M64Effect (π.pc code 117) 0 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 117) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 117) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 118) (leaR32Effect (π.pc code 118) 4 7 (.base 15 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (leaR32Effect (π.pc code 118) 4 7 (.base 15 (.d8 0x1))) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 119) (leaR64Effect (π.pc code 119) 14 (.sib 0 (some 3) 1 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 3] []) (.reg (.gpr 14))) #v[57, 3]
    (.letOp (n := 62) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (leaR64Effect (π.pc code 119) 14 (.sib 0 (some 3) 1 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 63) (.out (π.pc code 120) (movsxdR64R32Effect (π.pc code 120) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movsxdR64R32Effect (π.pc code 120) 3 7 7) (Reg.operands [.gpr 7] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 121) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 122)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 121) (ForAllInputs (DataPushPre (π.pc code 121))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 122)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 122⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (cmpR64Imm8Effect (π.pc code 114) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (cmpR64Imm8Effect (π.pc code 114) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (movR64R64Effect (π.pc code 109) 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR64R64Effect (π.pc code 109) 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 110) (movR32Imm32Effect (π.pc code 110) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (movR32Imm32Effect (π.pc code 110) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 111) (movR32Imm32Effect (π.pc code 111) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movR32Imm32Effect (π.pc code 111) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 112) (leaR64Effect (π.pc code 112) 7 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (leaR64Effect (π.pc code 112) 7 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 113) (callEffect (fun _ => (π.sym "fread")) (π.pc code 114)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 113) (ForAllInputs (DataPushPre (π.pc code 113))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 114)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 114⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 107) (cmpR64Imm8Effect (π.pc code 107) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (cmpR64Imm8Effect (π.pc code 107) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (movR64M64Effect (π.pc code 101) 7 (.base 5 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 101) (ForAllInputs (DataLoadPre (π.pc code 101) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 101) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 101) 7 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 102) (movR64R64Effect (π.pc code 102) 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR64R64Effect (π.pc code 102) 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 103) (movR32Imm32Effect (π.pc code 103) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32Imm32Effect (π.pc code 103) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 104) (movR32Imm32Effect (π.pc code 104) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR32Imm32Effect (π.pc code 104) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 105) (addR64R64Effect (π.pc code 105) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 3] []) (.reg (.gpr 7))) #v[55, 3]
    (.letOp (n := 64) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (addR64R64Effect (π.pc code 105) 7 3) (Reg.operands [.gpr 7, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 65) (.out (π.pc code 106) (callEffect (fun _ => (π.sym "fread")) (π.pc code 107)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 106) (ForAllInputs (DataPushPre (π.pc code 106))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 107)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 107⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 65), (5, 5), (6, 61), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (fun _ => nopEffect (π.pc code 100) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (xorR32R32Effect (π.pc code 97) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (xorR32R32Effect (π.pc code 97) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 98) (testR32R32Effect (π.pc code 98) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 58) (.out (π.pc code 98) (testR32R32Effect (π.pc code 98) 3 15 15) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 15] []) (.flag .SF)) #v[15, 15]
    (.letOp (n := 59) (.out (π.pc code 98) (testR32R32Effect (π.pc code 98) 3 15 15) (EffectPart.reads (.flag .OF) [.gpr 15, .gpr 15] []) (.flag .OF)) #v[15, 15]
    (.letOp (n := 60) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (testR32R32Effect (π.pc code 98) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (cmpR64Imm8Effect (π.pc code 95) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (cmpR64Imm8Effect (π.pc code 95) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (leaR64Effect (π.pc code 89) 7 (.base 5 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR64Effect (π.pc code 89) 7 (.base 5 (.d8 0x1c))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 91) (movR32Imm32Effect (π.pc code 91) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movR32Imm32Effect (π.pc code 91) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 92) (movR64R64Effect (π.pc code 92) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (movR64R64Effect (π.pc code 92) 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 93) (movR32Imm32Effect (π.pc code 93) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR32Imm32Effect (π.pc code 93) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 94) (callEffect (fun _ => (π.sym "fread")) (π.pc code 95)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 94) (ForAllInputs (DataPushPre (π.pc code 94))) (callEffect (fun _ => (π.sym "fread")) (π.pc code 95)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 95⟩) #v[]
    (.terminate (.call ⟨.fn "fread", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 65), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (testR64R64Effect (π.pc code 87) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (testR64R64Effect (π.pc code 87) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movdqaXmmM128Effect (π.pc code 74) 8 0 (.rip (π.rel32 code 28))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataAlignedLoadPre (π.pc code 74) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 74) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 74) 8 0 (.rip (π.rel32 code 28))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 75) (ForAllInputs (DataStorePre (π.pc code 75) (fun s => AddrMode.addr (.base 5 (.d32 0x1c0)) s ((π.pc code 75) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 75) 7 0 (.base 5 (.d32 0x1c0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.out (π.pc code 76) (movdqaXmmM128Effect (π.pc code 76) 8 0 (.rip (π.rel32 code 29))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 76) (ForAllInputs (DataAlignedLoadPre (π.pc code 76) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 76) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 76) 8 0 (.rip (π.rel32 code 29))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.base 5 (.d32 0x1d0)) s ((π.pc code 77) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 77) 7 0 (.base 5 (.d32 0x1d0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.letOp (n := 61) (.out (π.pc code 78) (movdqaXmmM128Effect (π.pc code 78) 8 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 78) (ForAllInputs (DataAlignedLoadPre (π.pc code 78) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 78) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 78) 8 0 (.rip (π.rel32 code 30))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 79) (ForAllInputs (DataStorePre (π.pc code 79) (fun s => AddrMode.addr (.base 5 (.d32 0x1e0)) s ((π.pc code 79) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 79) 7 0 (.base 5 (.d32 0x1e0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 64) (.out (π.pc code 80) (movdqaXmmM128Effect (π.pc code 80) 8 0 (.rip (π.rel32 code 31))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 80) (ForAllInputs (DataAlignedLoadPre (π.pc code 80) (fun s => AddrMode.addr (.rip (π.rel32 code 31)) s ((π.pc code 80) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 80) 8 0 (.rip (π.rel32 code 31))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.base 5 (.d32 0x1f0)) s ((π.pc code 81) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 81) 7 0 (.base 5 (.d32 0x1f0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.letOp (n := 67) (.out (π.pc code 82) (movdqaXmmM128Effect (π.pc code 82) 8 0 (.rip (π.rel32 code 32))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 82) (ForAllInputs (DataAlignedLoadPre (π.pc code 82) (fun s => AddrMode.addr (.rip (π.rel32 code 32)) s ((π.pc code 82) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 82) 8 0 (.rip (π.rel32 code 32))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 83) (ForAllInputs (DataStorePre (π.pc code 83) (fun s => AddrMode.addr (.base 5 (.d32 0x200)) s ((π.pc code 83) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 83) 7 0 (.base 5 (.d32 0x200))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 70) (.out (π.pc code 84) (movdqaXmmM128Effect (π.pc code 84) 8 0 (.rip (π.rel32 code 33))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 84) (ForAllInputs (DataAlignedLoadPre (π.pc code 84) (fun s => AddrMode.addr (.rip (π.rel32 code 33)) s ((π.pc code 84) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 84) 8 0 (.rip (π.rel32 code 33))) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.base 5 (.d32 0x210)) s ((π.pc code 85) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 85) 7 0 (.base 5 (.d32 0x210))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.letOp (n := 73) (.out (π.pc code 86) (callEffect (fun _ => (π.sym "fopen")) (π.pc code 87)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 86) (ForAllInputs (DataPushPre (π.pc code 86))) (callEffect (fun _ => (π.sym "fopen")) (π.pc code 87)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 75) (.const ⟨64, π.pc code 87⟩) #v[]
    (.terminate (.call ⟨.fn "fopen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (movdqaXmmM128Effect (π.pc code 60) 8 0 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 60) (ForAllInputs (DataAlignedLoadPre (π.pc code 60) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 60) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 60) 8 0 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.base 5 (.d32 0x150)) s ((π.pc code 61) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 61) 7 0 (.base 5 (.d32 0x150))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.out (π.pc code 62) (movdqaXmmM128Effect (π.pc code 62) 8 0 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 62) (ForAllInputs (DataAlignedLoadPre (π.pc code 62) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 62) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 62) 8 0 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 63) (ForAllInputs (DataStorePre (π.pc code 63) (fun s => AddrMode.addr (.base 5 (.d32 0x160)) s ((π.pc code 63) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 63) 7 0 (.base 5 (.d32 0x160))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.letOp (n := 61) (.out (π.pc code 64) (movdqaXmmM128Effect (π.pc code 64) 8 0 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 64) (ForAllInputs (DataAlignedLoadPre (π.pc code 64) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 64) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 64) 8 0 (.rip (π.rel32 code 23))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 65) (ForAllInputs (DataStorePre (π.pc code 65) (fun s => AddrMode.addr (.base 5 (.d32 0x170)) s ((π.pc code 65) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 65) 7 0 (.base 5 (.d32 0x170))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 64) (.out (π.pc code 66) (movdqaXmmM128Effect (π.pc code 66) 8 0 (.rip (π.rel32 code 24))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 66) (ForAllInputs (DataAlignedLoadPre (π.pc code 66) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 66) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 66) 8 0 (.rip (π.rel32 code 24))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 67) (ForAllInputs (DataStorePre (π.pc code 67) (fun s => AddrMode.addr (.base 5 (.d32 0x180)) s ((π.pc code 67) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 67) 7 0 (.base 5 (.d32 0x180))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.letOp (n := 67) (.out (π.pc code 68) (movdqaXmmM128Effect (π.pc code 68) 8 0 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 68) (ForAllInputs (DataAlignedLoadPre (π.pc code 68) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 68) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 68) 8 0 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 69) (ForAllInputs (DataStorePre (π.pc code 69) (fun s => AddrMode.addr (.base 5 (.d32 0x190)) s ((π.pc code 69) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 69) 7 0 (.base 5 (.d32 0x190))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 70) (.out (π.pc code 70) (movdqaXmmM128Effect (π.pc code 70) 8 0 (.rip (π.rel32 code 26))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 70) (ForAllInputs (DataAlignedLoadPre (π.pc code 70) (fun s => AddrMode.addr (.rip (π.rel32 code 26)) s ((π.pc code 70) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 70) 8 0 (.rip (π.rel32 code 26))) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.base 5 (.d32 0x1a0)) s ((π.pc code 71) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 71) 7 0 (.base 5 (.d32 0x1a0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.letOp (n := 73) (.out (π.pc code 72) (movdqaXmmM128Effect (π.pc code 72) 8 0 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 72) (ForAllInputs (DataAlignedLoadPre (π.pc code 72) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 72) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 72) 8 0 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.base 5 (.d32 0x1b0)) s ((π.pc code 73) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 73) 7 0 (.base 5 (.d32 0x1b0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movdqaXmmM128Effect (π.pc code 46) 8 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 46) (ForAllInputs (DataAlignedLoadPre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 46) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 46) 8 0 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 5 (.d32 0xe0)) s ((π.pc code 47) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 47) 7 0 (.base 5 (.d32 0xe0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.out (π.pc code 48) (movdqaXmmM128Effect (π.pc code 48) 8 0 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 48) (ForAllInputs (DataAlignedLoadPre (π.pc code 48) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 48) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 48) 8 0 (.rip (π.rel32 code 15))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.base 5 (.d32 0xf0)) s ((π.pc code 49) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 49) 7 0 (.base 5 (.d32 0xf0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.letOp (n := 61) (.out (π.pc code 50) (movdqaXmmM128Effect (π.pc code 50) 8 0 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 50) (ForAllInputs (DataAlignedLoadPre (π.pc code 50) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 50) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 50) 8 0 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.base 5 (.d32 0x100)) s ((π.pc code 51) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 51) 7 0 (.base 5 (.d32 0x100))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 64) (.out (π.pc code 52) (movdqaXmmM128Effect (π.pc code 52) 8 0 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 52) (ForAllInputs (DataAlignedLoadPre (π.pc code 52) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 52) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 52) 8 0 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 5 (.d32 0x110)) s ((π.pc code 53) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 53) 7 0 (.base 5 (.d32 0x110))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.letOp (n := 67) (.out (π.pc code 54) (movdqaXmmM128Effect (π.pc code 54) 8 0 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 54) (ForAllInputs (DataAlignedLoadPre (π.pc code 54) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 54) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 54) 8 0 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.base 5 (.d32 0x120)) s ((π.pc code 55) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 55) 7 0 (.base 5 (.d32 0x120))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 70) (.out (π.pc code 56) (movdqaXmmM128Effect (π.pc code 56) 8 0 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 56) (ForAllInputs (DataAlignedLoadPre (π.pc code 56) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 56) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 56) 8 0 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 57) (ForAllInputs (DataStorePre (π.pc code 57) (fun s => AddrMode.addr (.base 5 (.d32 0x130)) s ((π.pc code 57) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 57) 7 0 (.base 5 (.d32 0x130))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.letOp (n := 73) (.out (π.pc code 58) (movdqaXmmM128Effect (π.pc code 58) 8 0 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 58) (ForAllInputs (DataAlignedLoadPre (π.pc code 58) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 58) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 58) 8 0 (.rip (π.rel32 code 20))) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 5 (.d32 0x140)) s ((π.pc code 59) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 59) 7 0 (.base 5 (.d32 0x140))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movdqaXmmM128Effect (π.pc code 32) 8 0 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 32) (ForAllInputs (DataAlignedLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 32) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 32) 8 0 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.base 5 (.d8 0x70)) s ((π.pc code 33) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 33) 4 0 (.base 5 (.d8 0x70))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.out (π.pc code 34) (movdqaXmmM128Effect (π.pc code 34) 8 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 34) (ForAllInputs (DataAlignedLoadPre (π.pc code 34) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 34) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 34) 8 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.base 5 (.d32 0x80)) s ((π.pc code 35) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 35) 7 0 (.base 5 (.d32 0x80))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.letOp (n := 61) (.out (π.pc code 36) (movdqaXmmM128Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 36) (ForAllInputs (DataAlignedLoadPre (π.pc code 36) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 36) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.base 5 (.d32 0x90)) s ((π.pc code 37) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 37) 7 0 (.base 5 (.d32 0x90))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 64) (.out (π.pc code 38) (movdqaXmmM128Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 38) (ForAllInputs (DataAlignedLoadPre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 5 (.d32 0xa0)) s ((π.pc code 39) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 39) 7 0 (.base 5 (.d32 0xa0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.letOp (n := 67) (.out (π.pc code 40) (movdqaXmmM128Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 40) (ForAllInputs (DataAlignedLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 11))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 5 (.d32 0xb0)) s ((π.pc code 41) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 41) 7 0 (.base 5 (.d32 0xb0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 70) (.out (π.pc code 42) (movdqaXmmM128Effect (π.pc code 42) 8 0 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 42) (ForAllInputs (DataAlignedLoadPre (π.pc code 42) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 42) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 42) 8 0 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.base 5 (.d32 0xc0)) s ((π.pc code 43) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 43) 7 0 (.base 5 (.d32 0xc0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.letOp (n := 73) (.out (π.pc code 44) (movdqaXmmM128Effect (π.pc code 44) 8 0 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 44) (ForAllInputs (DataAlignedLoadPre (π.pc code 44) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 44) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 44) 8 0 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.base 5 (.d32 0xd0)) s ((π.pc code 45) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 45) 7 0 (.base 5 (.d32 0xd0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movdqaXmmM128Effect (π.pc code 18) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataAlignedLoadPre (π.pc code 18) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 18) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 18) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 6 0x413010) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 6 0x413010) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 21) 0 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.letOp (n := 62) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 22) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 22) 4 0 (.base 5 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 63) (.out (π.pc code 23) (movdqaXmmM128Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 23) (ForAllInputs (DataAlignedLoadPre (π.pc code 23) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 23) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 24) (.base 5 (.d8 0x10)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 5 (.d8 0x30)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 25) 4 0 (.base 5 (.d8 0x30))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 67) (.out (π.pc code 26) (movdqaXmmM128Effect (π.pc code 26) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 26) (ForAllInputs (DataAlignedLoadPre (π.pc code 26) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 26) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 26) 8 0 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 5 (.d8 0x40)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 27) 4 0 (.base 5 (.d8 0x40))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 70) (.out (π.pc code 28) (movdqaXmmM128Effect (π.pc code 28) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 28) (ForAllInputs (DataAlignedLoadPre (π.pc code 28) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 28) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 28) 8 0 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 5 (.d8 0x50)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 29) 4 0 (.base 5 (.d8 0x50))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.letOp (n := 73) (.out (π.pc code 30) (movdqaXmmM128Effect (π.pc code 30) 8 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 30) (ForAllInputs (DataAlignedLoadPre (π.pc code 30) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 30) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 30) 8 0 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 5 (.d8 0x60)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 31) 4 0 (.base 5 (.d8 0x60))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 16) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.letOp (n := 58) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 15 13) (EffectPart.reads (.reg (.gpr 15)) [.gpr 13] []) (.reg (.gpr 15))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 15 13) (Reg.operands [.gpr 13] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 75) (.out (π.pc code 10) (subR64Imm8Effect (π.pc code 10) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm8Effect (π.pc code 10) 4 0x18) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 77) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 11) 13 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 13, .gpr 7] [])) #v[61, 7]
    (.letOp (n := 78) (.out (π.pc code 12) (leaR64Effect (π.pc code 12) 7 (.abs (some 13) 3 0x0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 79) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR64Effect (π.pc code 12) 7 (.abs (some 13) 3 0x0)) (Reg.operands [.gpr 13] [])) #v[61]
    (.letOp (n := 80) (.out (π.pc code 13) (shlR64Effect (π.pc code 13) 4 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[61]
    (.letOp (n := 81) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (shlR64Effect (π.pc code 13) 4 13 2) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 82) (.out (π.pc code 14) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 83) (.exec (π.pc code 14) (ForAllInputs (DataPushPre (π.pc code 14))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 15)) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 84) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 73), (4, 82), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 80), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 84) })))))))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) .nil .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil)
    (.node (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) .nil .nil) .nil)) (.node (b6 π)
    (.node (b10 π) (.node (b18 π) .nil .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node
    (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"build_tokenizer", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4041e0 : Nat := 0
noncomputable abbrev block_0x40420f : Nat := 1
noncomputable abbrev block_0x40421b : Nat := 2
noncomputable abbrev block_0x40426b : Nat := 3
noncomputable abbrev block_0x4042d1 : Nat := 4
noncomputable abbrev block_0x40433a : Nat := 5
noncomputable abbrev block_0x4043a3 : Nat := 6
noncomputable abbrev block_0x404402 : Nat := 7
noncomputable abbrev block_0x40440b : Nat := 8
noncomputable abbrev block_0x404424 : Nat := 9
noncomputable abbrev block_0x40442e : Nat := 10
noncomputable abbrev block_0x404439 : Nat := 11
noncomputable abbrev block_0x404440 : Nat := 12
noncomputable abbrev block_0x404459 : Nat := 13
noncomputable abbrev block_0x404463 : Nat := 14
noncomputable abbrev block_0x40447a : Nat := 15
noncomputable abbrev block_0x404480 : Nat := 16
noncomputable abbrev block_0x404499 : Nat := 17
noncomputable abbrev block_0x4044af : Nat := 18
noncomputable abbrev block_0x4044b5 : Nat := 19
noncomputable abbrev block_0x4044d3 : Nat := 20
noncomputable abbrev block_0x4044db : Nat := 21
noncomputable abbrev block_0x4044ea : Nat := 22
noncomputable abbrev block_0x404505 : Nat := 23
noncomputable abbrev block_0x40450f : Nat := 24
noncomputable abbrev block_0x404525 : Nat := 25
noncomputable abbrev block_0x40452f : Nat := 26

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 27 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 27 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.build_tokenizer
