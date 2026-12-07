/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Paddd
import X86Proofs.Lift.Generated.Footprints.Pcmpgtb
import X86Proofs.Lift.Generated.Footprints.Pcmpgtw
import X86Proofs.Lift.Generated.Footprints.Pmaddwd
import X86Proofs.Lift.Generated.Footprints.Pmullw
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Pshufd
import X86Proofs.Lift.Generated.Footprints.Psrldq
import X86Proofs.Lift.Generated.Footprints.Psrlq
import X86Proofs.Lift.Generated.Footprints.Punpckhbw
import X86Proofs.Lift.Generated.Footprints.Punpcklbw
import X86Proofs.Lift.Generated.Footprints.Punpcklwd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.matmul

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x49, 0x63, 0xC0, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x89, 0x74,
    0x24, 0xC0, 0x48, 0x89, 0x54, 0x24, 0xC8, 0x85, 0xC0, 0x7E, 0x3C, 0x8B, 0x35, 0x00, 0x00, 0x00,
    0x00, 0x89, 0xCB, 0x89, 0xCA, 0x4C, 0x8D, 0x1C, 0x87, 0x48, 0x89, 0xF9, 0x4C, 0x63, 0xD2, 0x45,
    0x31, 0xC9, 0x29, 0xF3, 0x8D, 0x46, 0xFF, 0x89, 0x5C, 0x24, 0xD0, 0x89, 0x44, 0x24, 0xD4, 0x89,
    0xD8, 0x85, 0xC0, 0x79, 0x1D, 0xC7, 0x01, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC1, 0x04, 0x4D,
    0x01, 0xD1, 0x49, 0x39, 0xCB, 0x75, 0xEA, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41,
    0x5F, 0xC3, 0x48, 0x8B, 0x44, 0x24, 0xC8, 0x41, 0x89, 0xF0, 0x4C, 0x89, 0x5C, 0x24, 0xE8, 0x4C,
    0x63, 0xE6, 0x4C, 0x89, 0x54, 0x24, 0xF0, 0x41, 0xC1, 0xE8, 0x04, 0x66, 0x45, 0x0F, 0xEF, 0xC9,
    0x66, 0x45, 0x0F, 0xEF, 0xC0, 0x4C, 0x8B, 0x68, 0x08, 0x48, 0x8B, 0x44, 0x24, 0xC0, 0x49, 0xC1,
    0xE0, 0x04, 0x48, 0x8B, 0x40, 0x08, 0x48, 0x89, 0x44, 0x24, 0xB8, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x48, 0x89, 0x4C, 0x24, 0xD8, 0x4C, 0x89, 0xCD, 0x31, 0xDB, 0x66, 0x0F, 0xEF, 0xD2, 0x4C, 0x89,
    0x4C, 0x24, 0xE0, 0x66, 0x0F, 0xEF, 0xFF, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x89, 0xDF, 0x89, 0xE8, 0x66, 0x0F, 0xEF, 0xC0, 0x85, 0xF6, 0x0F, 0x8E, 0xA6, 0x02, 0x00, 0x00,
    0x48, 0x8B, 0x4C, 0x24, 0xC0, 0x83, 0x7C, 0x24, 0xD4, 0x0E, 0x4C, 0x8B, 0x19, 0x48, 0x8B, 0x4C,
    0x24, 0xC8, 0x4C, 0x8B, 0x11, 0x0F, 0x86, 0xED, 0x02, 0x00, 0x00, 0x4D, 0x8D, 0x0C, 0x1B, 0x49,
    0x8D, 0x0C, 0x2A, 0x66, 0x0F, 0xEF, 0xC9, 0x31, 0xD2, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0xF3, 0x0F, 0x6F, 0x04, 0x11, 0xF3, 0x45, 0x0F, 0x6F, 0x1C, 0x11, 0x66, 0x0F, 0x6F, 0xF7, 0x66,
    0x0F, 0x6F, 0xEF, 0x48, 0x83, 0xC2, 0x10, 0x66, 0x0F, 0x64, 0xF0, 0x66, 0x41, 0x0F, 0x64, 0xEB,
    0x66, 0x0F, 0x6F, 0xD8, 0x66, 0x41, 0x0F, 0x6F, 0xE3, 0x66, 0x0F, 0x60, 0xDE, 0x66, 0x0F, 0x68,
    0xC6, 0x66, 0x41, 0x0F, 0x6F, 0xF3, 0x66, 0x0F, 0x68, 0xF5, 0x66, 0x0F, 0x60, 0xE5, 0x66, 0x0F,
    0xF5, 0xC6, 0x66, 0x0F, 0xF5, 0xDC, 0x66, 0x0F, 0xFE, 0xC8, 0x66, 0x0F, 0xFE, 0xCB, 0x49, 0x39,
    0xD0, 0x75, 0xAD, 0x66, 0x0F, 0x6F, 0xC1, 0x89, 0xF2, 0x66, 0x0F, 0x73, 0xD8, 0x08, 0x83, 0xE2,
    0xF0, 0x66, 0x0F, 0xFE, 0xC1, 0x41, 0x89, 0xD1, 0x66, 0x0F, 0x6F, 0xD8, 0x66, 0x0F, 0x73, 0xDB,
    0x04, 0x66, 0x0F, 0xFE, 0xC3, 0x66, 0x0F, 0x7E, 0xC1, 0x66, 0x0F, 0x6F, 0xC1, 0x66, 0x0F, 0x73,
    0xD9, 0x08, 0x66, 0x0F, 0xFE, 0xC8, 0x39, 0xF2, 0x0F, 0x84, 0xE0, 0x01, 0x00, 0x00, 0x41, 0x89,
    0xF6, 0x45, 0x29, 0xCE, 0x45, 0x8D, 0x7E, 0xFF, 0x41, 0x83, 0xFF, 0x06, 0x0F, 0x86, 0xBA, 0x00,
    0x00, 0x00, 0x4B, 0x8D, 0x0C, 0x0B, 0x4D, 0x01, 0xD1, 0x66, 0x41, 0x0F, 0x6F, 0xF1, 0xF3, 0x0F,
    0x7E, 0x24, 0x19, 0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x29, 0x66, 0x41, 0x0F, 0x6F, 0xE9, 0x45, 0x89,
    0xF1, 0x41, 0x83, 0xE1, 0xF8, 0x66, 0x0F, 0x64, 0xE8, 0x66, 0x0F, 0x64, 0xF4, 0x66, 0x44, 0x0F,
    0x6F, 0xD4, 0x44, 0x01, 0xCA, 0x66, 0x0F, 0x6F, 0xD8, 0x41, 0x83, 0xE6, 0x07, 0x66, 0x0F, 0x60,
    0xDD, 0x66, 0x44, 0x0F, 0x60, 0xD6, 0x66, 0x0F, 0x60, 0xC5, 0x66, 0x41, 0x0F, 0xD5, 0xDA, 0x66,
    0x0F, 0x60, 0xE6, 0x66, 0x0F, 0x70, 0xC0, 0x4E, 0x66, 0x0F, 0x70, 0xE4, 0x4E, 0x66, 0x0F, 0xD5,
    0xC4, 0x66, 0x41, 0x0F, 0x6F, 0xE0, 0x66, 0x0F, 0x65, 0xE3, 0x66, 0x0F, 0x6F, 0xEB, 0x66, 0x0F,
    0x61, 0xEC, 0x66, 0x0F, 0x61, 0xDC, 0x66, 0x0F, 0x6F, 0xE0, 0x66, 0x0F, 0xFE, 0xCD, 0x66, 0x0F,
    0x70, 0xDB, 0x4E, 0x66, 0x0F, 0xFE, 0xCB, 0x66, 0x41, 0x0F, 0x6F, 0xD8, 0x66, 0x0F, 0x65, 0xD8,
    0x66, 0x0F, 0x61, 0xE3, 0x66, 0x0F, 0x61, 0xC3, 0x66, 0x0F, 0xFE, 0xCC, 0x66, 0x0F, 0x70, 0xC0,
    0x4E, 0x66, 0x0F, 0xFE, 0xC8, 0x66, 0x0F, 0x6F, 0xC1, 0x66, 0x0F, 0x73, 0xD0, 0x20, 0x66, 0x0F,
    0xFE, 0xC8, 0x66, 0x0F, 0x7E, 0xC9, 0x0F, 0x84, 0x12, 0x01, 0x00, 0x00, 0x44, 0x8D, 0x0C, 0x17,
    0x44, 0x8D, 0x34, 0x10, 0x4D, 0x63, 0xC9, 0x4D, 0x63, 0xF6, 0x47, 0x0F, 0xBE, 0x0C, 0x0B, 0x47,
    0x0F, 0xBE, 0x34, 0x32, 0x45, 0x0F, 0xAF, 0xCE, 0x44, 0x01, 0xC9, 0x44, 0x8D, 0x4A, 0x01, 0x41,
    0x39, 0xF1, 0x0F, 0x8D, 0xE6, 0x00, 0x00, 0x00, 0x45, 0x8D, 0x34, 0x01, 0x41, 0x01, 0xF9, 0x4D,
    0x63, 0xF6, 0x4D, 0x63, 0xC9, 0x47, 0x0F, 0xBE, 0x0C, 0x0B, 0x47, 0x0F, 0xBE, 0x34, 0x32, 0x45,
    0x0F, 0xAF, 0xF1, 0x44, 0x8D, 0x4A, 0x02, 0x44, 0x01, 0xF1, 0x44, 0x39, 0xCE, 0x0F, 0x8E, 0xBB,
    0x00, 0x00, 0x00, 0x46, 0x8D, 0x34, 0x0F, 0x41, 0x01, 0xC1, 0x4D, 0x63, 0xF6, 0x4D, 0x63, 0xC9,
    0x47, 0x0F, 0xBE, 0x0C, 0x0A, 0x47, 0x0F, 0xBE, 0x34, 0x33, 0x45, 0x0F, 0xAF, 0xF1, 0x44, 0x8D,
    0x4A, 0x03, 0x44, 0x01, 0xF1, 0x44, 0x39, 0xCE, 0x0F, 0x8E, 0x90, 0x00, 0x00, 0x00, 0x46, 0x8D,
    0x34, 0x0F, 0x41, 0x01, 0xC1, 0x4D, 0x63, 0xF6, 0x4D, 0x63, 0xC9, 0x47, 0x0F, 0xBE, 0x0C, 0x0A,
    0x47, 0x0F, 0xBE, 0x34, 0x33, 0x45, 0x0F, 0xAF, 0xF1, 0x44, 0x8D, 0x4A, 0x04, 0x44, 0x01, 0xF1,
    0x44, 0x39, 0xCE, 0x7E, 0x69, 0x46, 0x8D, 0x34, 0x0F, 0x41, 0x01, 0xC1, 0x4D, 0x63, 0xF6, 0x4D,
    0x63, 0xC9, 0x47, 0x0F, 0xBE, 0x0C, 0x0A, 0x47, 0x0F, 0xBE, 0x34, 0x33, 0x45, 0x0F, 0xAF, 0xF1,
    0x44, 0x8D, 0x4A, 0x05, 0x44, 0x01, 0xF1, 0x44, 0x39, 0xCE, 0x7E, 0x42, 0x46, 0x8D, 0x34, 0x0F,
    0x41, 0x01, 0xC1, 0x83, 0xC2, 0x06, 0x4D, 0x63, 0xF6, 0x4D, 0x63, 0xC9, 0x47, 0x0F, 0xBE, 0x34,
    0x33, 0x47, 0x0F, 0xBE, 0x0C, 0x0A, 0x45, 0x0F, 0xAF, 0xF1, 0x44, 0x01, 0xF1, 0x39, 0xD6, 0x7E,
    0x1D, 0x44, 0x8D, 0x0C, 0x17, 0x01, 0xC2, 0x4D, 0x63, 0xC9, 0x48, 0x63, 0xD2, 0x47, 0x0F, 0xBE,
    0x0C, 0x0B, 0x41, 0x0F, 0xBE, 0x14, 0x12, 0x44, 0x0F, 0xAF, 0xCA, 0x44, 0x01, 0xC9, 0x66, 0x0F,
    0xEF, 0xC0, 0xF3, 0x0F, 0x2A, 0xC1, 0x99, 0x4C, 0x01, 0xE3, 0x4C, 0x01, 0xE5, 0xF7, 0xFE, 0x48,
    0x98, 0xF3, 0x41, 0x0F, 0x59, 0x44, 0x85, 0x00, 0x89, 0xF8, 0x99, 0xF7, 0xFE, 0x48, 0x63, 0xF8,
    0x48, 0x8B, 0x44, 0x24, 0xB8, 0xF3, 0x0F, 0x59, 0x04, 0xB8, 0xF3, 0x0F, 0x58, 0xD0, 0x39, 0x5C,
    0x24, 0xD0, 0x0F, 0x8D, 0x18, 0xFD, 0xFF, 0xFF, 0x48, 0x8B, 0x4C, 0x24, 0xD8, 0x4C, 0x8B, 0x4C,
    0x24, 0xE0, 0x48, 0x8B, 0x44, 0x24, 0xF0, 0xF3, 0x0F, 0x11, 0x11, 0x48, 0x83, 0xC1, 0x04, 0x49,
    0x01, 0xC1, 0x48, 0x39, 0x4C, 0x24, 0xE8, 0x0F, 0x85, 0xD3, 0xFC, 0xFF, 0xFF, 0x5B, 0x5D, 0x41,
    0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x66, 0x0F, 0xEF, 0xC9, 0x45, 0x31, 0xC9, 0x31,
    0xD2, 0x31, 0xC9, 0xE9, 0xA6, 0xFD, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 2), (0xb, 1), (0xc, 1), (0xd, 5),
    (0x12, 5), (0x17, 2), (0x19, 2), (0x1b, 6), (0x21, 2), (0x23, 2), (0x25, 4), (0x29, 3),
    (0x2c, 3), (0x2f, 3), (0x32, 2), (0x34, 3), (0x37, 4), (0x3b, 4), (0x3f, 2), (0x41, 2),
    (0x43, 2), (0x45, 6), (0x4b, 4), (0x4f, 3), (0x52, 3), (0x55, 2), (0x57, 1), (0x58, 1),
    (0x59, 2), (0x5b, 2), (0x5d, 2), (0x5f, 2), (0x61, 1), (0x62, 5), (0x67, 3), (0x6a, 5),
    (0x6f, 3), (0x72, 5), (0x77, 4), (0x7b, 5), (0x80, 5), (0x85, 4), (0x89, 5), (0x8e, 4),
    (0x92, 4), (0x96, 5), (0x9b, 5), (0xa0, 5), (0xa5, 3), (0xa8, 2), (0xaa, 4), (0xae, 5),
    (0xb3, 4), (0xb7, 9), (0xc0, 2), (0xc2, 2), (0xc4, 4), (0xc8, 2), (0xca, 6), (0xd0, 5),
    (0xd5, 5), (0xda, 3), (0xdd, 5), (0xe2, 3), (0xe5, 6), (0xeb, 4), (0xef, 4), (0xf3, 4),
    (0xf7, 2), (0xf9, 7), (0x100, 5), (0x105, 6), (0x10b, 4), (0x10f, 4), (0x113, 4), (0x117, 4),
    (0x11b, 5), (0x120, 4), (0x124, 5), (0x129, 4), (0x12d, 4), (0x131, 5), (0x136, 4), (0x13a, 4),
    (0x13e, 4), (0x142, 4), (0x146, 4), (0x14a, 4), (0x14e, 3), (0x151, 2), (0x153, 4), (0x157, 2),
    (0x159, 5), (0x15e, 3), (0x161, 4), (0x165, 3), (0x168, 4), (0x16c, 5), (0x171, 4), (0x175, 4),
    (0x179, 4), (0x17d, 5), (0x182, 4), (0x186, 2), (0x188, 6), (0x18e, 3), (0x191, 3), (0x194, 4),
    (0x198, 4), (0x19c, 6), (0x1a2, 4), (0x1a6, 3), (0x1a9, 5), (0x1ae, 5), (0x1b3, 6), (0x1b9, 5),
    (0x1be, 3), (0x1c1, 4), (0x1c5, 4), (0x1c9, 4), (0x1cd, 5), (0x1d2, 3), (0x1d5, 4), (0x1d9, 4),
    (0x1dd, 4), (0x1e1, 5), (0x1e6, 4), (0x1ea, 5), (0x1ef, 4), (0x1f3, 5), (0x1f8, 5), (0x1fd, 4),
    (0x201, 5), (0x206, 4), (0x20a, 4), (0x20e, 4), (0x212, 4), (0x216, 4), (0x21a, 4), (0x21e, 5),
    (0x223, 4), (0x227, 5), (0x22c, 4), (0x230, 4), (0x234, 4), (0x238, 4), (0x23c, 5), (0x241, 4),
    (0x245, 4), (0x249, 5), (0x24e, 4), (0x252, 4), (0x256, 6), (0x25c, 4), (0x260, 4), (0x264, 3),
    (0x267, 3), (0x26a, 5), (0x26f, 5), (0x274, 4), (0x278, 3), (0x27b, 4), (0x27f, 3), (0x282, 6),
    (0x288, 4), (0x28c, 3), (0x28f, 3), (0x292, 3), (0x295, 5), (0x29a, 5), (0x29f, 4), (0x2a3, 4),
    (0x2a7, 3), (0x2aa, 3), (0x2ad, 6), (0x2b3, 4), (0x2b7, 3), (0x2ba, 3), (0x2bd, 3), (0x2c0, 5),
    (0x2c5, 5), (0x2ca, 4), (0x2ce, 4), (0x2d2, 3), (0x2d5, 3), (0x2d8, 6), (0x2de, 4), (0x2e2, 3),
    (0x2e5, 3), (0x2e8, 3), (0x2eb, 5), (0x2f0, 5), (0x2f5, 4), (0x2f9, 4), (0x2fd, 3), (0x300, 3),
    (0x303, 2), (0x305, 4), (0x309, 3), (0x30c, 3), (0x30f, 3), (0x312, 5), (0x317, 5), (0x31c, 4),
    (0x320, 4), (0x324, 3), (0x327, 3), (0x32a, 2), (0x32c, 4), (0x330, 3), (0x333, 3), (0x336, 3),
    (0x339, 3), (0x33c, 5), (0x341, 5), (0x346, 4), (0x34a, 3), (0x34d, 2), (0x34f, 2), (0x351, 4),
    (0x355, 2), (0x357, 3), (0x35a, 3), (0x35d, 5), (0x362, 5), (0x367, 4), (0x36b, 3), (0x36e, 4),
    (0x372, 4), (0x376, 1), (0x377, 3), (0x37a, 3), (0x37d, 2), (0x37f, 2), (0x381, 7), (0x388, 2),
    (0x38a, 1), (0x38b, 2), (0x38d, 3), (0x390, 5), (0x395, 5), (0x39a, 4), (0x39e, 4), (0x3a2, 6),
    (0x3a8, 5), (0x3ad, 5), (0x3b2, 5), (0x3b7, 4), (0x3bb, 4), (0x3bf, 3), (0x3c2, 5), (0x3c7, 6),
    (0x3cd, 1), (0x3ce, 1), (0x3cf, 2), (0x3d1, 2), (0x3d3, 2), (0x3d5, 2), (0x3d7, 1), (0x3d8, 4),
    (0x3dc, 3), (0x3df, 2), (0x3e1, 2), (0x3e3, 5)]
  relocs := [⟨0x1d, .pc32, "GS", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0xd (.node 0x29 (.node 0x58 (.node 0xd0
    (.node 0x1d9 (.node 0x3c7 .nil .nil) .nil) (.node 0x2e2 .nil .nil)) (.node 0x157
    (.node 0x264 .nil .nil) (.node 0x351 .nil .nil))) (.node 0x8e (.node 0x117
    (.node 0x21e .nil .nil) (.node 0x31c .nil .nil)) (.node 0x194 (.node 0x2a3 .nil .nil)
    (.node 0x388 .nil .nil)))) (.node 0x41 (.node 0x6a (.node 0xf3 (.node 0x1fd
    (.node 0x3d8 .nil .nil) .nil) (.node 0x300 .nil .nil)) (.node 0x175 (.node 0x282 .nil .nil)
    (.node 0x36e .nil .nil))) (.node 0xae (.node 0x13a (.node 0x241 .nil .nil)
    (.node 0x336 .nil .nil)) (.node 0x1b9 (.node 0x2c0 .nil .nil) (.node 0x3a2 .nil .nil)))))
    (.node 0x1b (.node 0x34 (.node 0x5f (.node 0xe2 (.node 0x1ea (.node 0x3d1 .nil .nil) .nil)
    (.node 0x2f0 .nil .nil)) (.node 0x165 (.node 0x274 .nil .nil) (.node 0x35d .nil .nil)))
    (.node 0xa0 (.node 0x129 (.node 0x230 .nil .nil) (.node 0x32a .nil .nil)) (.node 0x1a6
    (.node 0x2b3 .nil .nil) (.node 0x390 .nil .nil)))) (.node 0x4f (.node 0x7b (.node 0x105
    (.node 0x20e (.node 0x3e3 .nil .nil) .nil) (.node 0x30c .nil .nil)) (.node 0x186
    (.node 0x292 .nil .nil) (.node 0x37a .nil .nil))) (.node 0xc2 (.node 0x14a
    (.node 0x252 .nil .nil) (.node 0x346 .nil .nil)) (.node 0x1c9 (.node 0x2d2 .nil .nil)
    (.node 0x3b7 .nil .nil)))))) (.node 0xb (.node 0x17 (.node 0x2f (.node 0x5b (.node 0xda
    (.node 0x1e1 (.node 0x3ce .nil .nil) .nil) (.node 0x2e8 .nil .nil)) (.node 0x15e
    (.node 0x26a .nil .nil) (.node 0x357 .nil .nil))) (.node 0x96 (.node 0x120
    (.node 0x227 .nil .nil) (.node 0x324 .nil .nil)) (.node 0x19c (.node 0x2aa .nil .nil)
    (.node 0x38b .nil .nil)))) (.node 0x45 (.node 0x72 (.node 0xf9 (.node 0x206
    (.node 0x3df .nil .nil) .nil) (.node 0x305 .nil .nil)) (.node 0x17d (.node 0x28c .nil .nil)
    (.node 0x376 .nil .nil))) (.node 0xb7 (.node 0x142 (.node 0x249 .nil .nil)
    (.node 0x33c .nil .nil)) (.node 0x1c1 (.node 0x2ca .nil .nil) (.node 0x3ad .nil .nil)))))
    (.node 0x23 (.node 0x3b (.node 0x62 (.node 0xeb (.node 0x1f3 (.node 0x3d5 .nil .nil) .nil)
    (.node 0x2f9 .nil .nil)) (.node 0x16c (.node 0x27b .nil .nil) (.node 0x367 .nil .nil)))
    (.node 0xa8 (.node 0x131 (.node 0x238 .nil .nil) (.node 0x330 .nil .nil)) (.node 0x1ae
    (.node 0x2ba .nil .nil) (.node 0x39a .nil .nil)))) (.node 0x55 (.node 0x85 (.node 0x10f
    (.node 0x216 .nil .nil) (.node 0x312 .nil .nil)) (.node 0x18e (.node 0x29a .nil .nil)
    (.node 0x37f .nil .nil))) (.node 0xc8 (.node 0x151 (.node 0x25c .nil .nil)
    (.node 0x34d .nil .nil)) (.node 0x1d2 (.node 0x2d8 .nil .nil) (.node 0x3bf .nil .nil)))))))
    (.node 0x5 (.node 0x9 (.node 0x12 (.node 0x2c (.node 0x59 (.node 0xd5 (.node 0x1dd
    (.node 0x3cd .nil .nil) .nil) (.node 0x2e5 .nil .nil)) (.node 0x159 (.node 0x267 .nil .nil)
    (.node 0x355 .nil .nil))) (.node 0x92 (.node 0x11b (.node 0x223 .nil .nil)
    (.node 0x320 .nil .nil)) (.node 0x198 (.node 0x2a7 .nil .nil) (.node 0x38a .nil .nil))))
    (.node 0x43 (.node 0x6f (.node 0xf7 (.node 0x201 (.node 0x3dc .nil .nil) .nil)
    (.node 0x303 .nil .nil)) (.node 0x179 (.node 0x288 .nil .nil) (.node 0x372 .nil .nil)))
    (.node 0xb3 (.node 0x13e (.node 0x245 .nil .nil) (.node 0x339 .nil .nil)) (.node 0x1be
    (.node 0x2c5 .nil .nil) (.node 0x3a8 .nil .nil))))) (.node 0x21 (.node 0x37 (.node 0x61
    (.node 0xe5 (.node 0x1ef (.node 0x3d3 .nil .nil) .nil) (.node 0x2f5 .nil .nil)) (.node 0x168
    (.node 0x278 .nil .nil) (.node 0x362 .nil .nil))) (.node 0xa5 (.node 0x12d
    (.node 0x234 .nil .nil) (.node 0x32c .nil .nil)) (.node 0x1a9 (.node 0x2b7 .nil .nil)
    (.node 0x395 .nil .nil)))) (.node 0x52 (.node 0x80 (.node 0x10b (.node 0x212 .nil .nil)
    (.node 0x30f .nil .nil)) (.node 0x188 (.node 0x295 .nil .nil) (.node 0x37d .nil .nil)))
    (.node 0xc4 (.node 0x14e (.node 0x256 .nil .nil) (.node 0x34a .nil .nil)) (.node 0x1cd
    (.node 0x2d5 .nil .nil) (.node 0x3bb .nil .nil)))))) (.node 0xc (.node 0x19 (.node 0x32
    (.node 0x5d (.node 0xdd (.node 0x1e6 (.node 0x3cf .nil .nil) .nil) (.node 0x2eb .nil .nil))
    (.node 0x161 (.node 0x26f .nil .nil) (.node 0x35a .nil .nil))) (.node 0x9b (.node 0x124
    (.node 0x22c .nil .nil) (.node 0x327 .nil .nil)) (.node 0x1a2 (.node 0x2ad .nil .nil)
    (.node 0x38d .nil .nil)))) (.node 0x4b (.node 0x77 (.node 0x100 (.node 0x20a
    (.node 0x3e1 .nil .nil) .nil) (.node 0x309 .nil .nil)) (.node 0x182 (.node 0x28f .nil .nil)
    (.node 0x377 .nil .nil))) (.node 0xc0 (.node 0x146 (.node 0x24e .nil .nil)
    (.node 0x341 .nil .nil)) (.node 0x1c5 (.node 0x2ce .nil .nil) (.node 0x3b2 .nil .nil)))))
    (.node 0x25 (.node 0x3f (.node 0x67 (.node 0xef (.node 0x1f8 (.node 0x3d7 .nil .nil) .nil)
    (.node 0x2fd .nil .nil)) (.node 0x171 (.node 0x27f .nil .nil) (.node 0x36b .nil .nil)))
    (.node 0xaa (.node 0x136 (.node 0x23c .nil .nil) (.node 0x333 .nil .nil)) (.node 0x1b3
    (.node 0x2bd .nil .nil) (.node 0x39e .nil .nil)))) (.node 0x57 (.node 0x89 (.node 0x113
    (.node 0x21a .nil .nil) (.node 0x317 .nil .nil)) (.node 0x191 (.node 0x29f .nil .nil)
    (.node 0x381 .nil .nil))) (.node 0xca (.node 0x153 (.node 0x260 .nil .nil)
    (.node 0x34f .nil .nil)) (.node 0x1d5 (.node 0x2de .nil .nil) (.node 0x3c2 .nil .nil))))))))
  firsts := (.node 0x0 (.node 0xb (.node 0x19 (.node 0x3a (.node 0x81 .nil .nil)
    (.node 0xdf .nil .nil)) (.node 0x54 (.node 0xb3 .nil .nil) (.node 0x100 .nil .nil)))
    (.node 0x25 (.node 0x45 (.node 0x9d .nil .nil) (.node 0xe9 .nil .nil)) (.node 0x6d
    (.node 0xc9 .nil .nil) .nil))) (.node 0x17 (.node 0x1e (.node 0x3f (.node 0x8f .nil .nil)
    (.node 0xe7 .nil .nil)) (.node 0x5e (.node 0xbe .nil .nil) (.node 0x107 .nil .nil)))
    (.node 0x33 (.node 0x4a (.node 0xa8 .nil .nil) (.node 0xf8 .nil .nil)) (.node 0x72
    (.node 0xd4 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 1, 1, 4, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2]
    (.node [1, 2, 2, 2, 1] (.node [2, 2, 2, 4, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2] .nil .nil)) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 1] .nil .nil) (.node [3, 3, 3, 3, 3, 3, 3] .nil .nil)))
    (.node [2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1] (.node [2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1] .nil .nil)
    (.node [2, 2, 2, 2, 2, 3, 2, 2, 3, 2, 2, 3, 3, 3, 1] .nil .nil)) (.node [2, 2, 2, 3, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 1] .nil .nil) .nil))) (.node [2, 1]
    (.node [3, 3, 3, 3, 3, 3, 3] (.node [2, 3, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 1] .nil .nil) (.node [2, 2, 2, 2, 0] .nil .nil)))
    (.node [1, 2, 2, 2, 1, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 1] .nil .nil)
    (.node [2, 2, 2, 1, 2, 2, 2, 1] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 1] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc00193 (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc03d78
    (.node 0x6dff83ffc83dfd .nil .nil) (.node 0x6dff81ffc03dff .nil .nil)) (.node 0x6dff85ffc03fff
    (.node 0x6dff81ffc03fff .nil .nil) (.node 0x6dff81ffc00fd7 .nil .nil)))
    (.node 0x6dff81ffc00e52 (.node 0x6dff81c3403df9 (.node 0x6dff81ffc03dff .nil .nil)
    (.node 0x6dff81ffc03df9 .nil .nil)) (.node 0x6dff81ffc03fff
    (.node 0x6dff81ffc03fff .nil .nil) .nil))) (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc00fd7
    (.node 0x6dff81ffc031f9 (.node 0x6dff81ffc83dfd .nil .nil) (.node 0x6dff81ffc03dfb .nil .nil))
    (.node 0x6dff81fb403df9 (.node 0x6dff81ffc03fff .nil .nil)
    (.node 0x6dff81ffc03df9 .nil .nil))) (.node 0x6dff81ffc03f52 (.node 0x6dff81c3403fff
    (.node 0x6dff81ffc03fff .nil .nil) (.node 0x6dff81ffc03dd4 .nil .nil)) (.node 0x6dff81c3407ffd
    (.node 0x6dff81ffc03fff .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 263) (pxorXmmXmmEffect (π.pc code 263) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (pxorXmmXmmEffect (π.pc code 263) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 264) (xorR32R32Effect (π.pc code 264) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (xorR32R32Effect (π.pc code 264) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 265) (xorR32R32Effect (π.pc code 265) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 265) (fun s => s.RIP = (π.pc code 265)) (xorR32R32Effect (π.pc code 265) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 266) (xorR32R32Effect (π.pc code 266) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (xorR32R32Effect (π.pc code 266) 2 1 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 256) (popR64Effect (π.pc code 256) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 256) (popR64Effect (π.pc code 256) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 256) (ForAllInputs (DataPopPre (π.pc code 256))) (popR64Effect (π.pc code 256) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 257) (popR64Effect (π.pc code 257) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 257) (popR64Effect (π.pc code 257) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 257) (ForAllInputs (DataPopPre (π.pc code 257))) (popR64Effect (π.pc code 257) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 258) (popR64Effect (π.pc code 258) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 258) (popR64Effect (π.pc code 258) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 258) (ForAllInputs (DataPopPre (π.pc code 258))) (popR64Effect (π.pc code 258) 2 12) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 259) (popR64Effect (π.pc code 259) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 259) (popR64Effect (π.pc code 259) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 259) (ForAllInputs (DataPopPre (π.pc code 259))) (popR64Effect (π.pc code 259) 2 13) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 260) (popR64Effect (π.pc code 260) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 260) (popR64Effect (π.pc code 260) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 260) (ForAllInputs (DataPopPre (π.pc code 260))) (popR64Effect (π.pc code 260) 2 14) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 261) (popR64Effect (π.pc code 261) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 261) (popR64Effect (π.pc code 261) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 261) (ForAllInputs (DataPopPre (π.pc code 261))) (popR64Effect (π.pc code 261) 2 15) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 262) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[71]
    (.letOp (n := 74) (.out (π.pc code 262) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 262) (ForAllInputs (DataRetPre (π.pc code 262))) (retEffect) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 74), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76) (some ⟨73, by decide⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 248) (movR64M64Effect (π.pc code 248) 1 (.sib 4 none 0 (.d8 0xd8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 248) (ForAllInputs (DataLoadPre (π.pc code 248) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd8)) s ((π.pc code 248) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 248) 1 (.sib 4 none 0 (.d8 0xd8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 249) (movR64M64Effect (π.pc code 249) 9 (.sib 4 none 0 (.d8 0xe0))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 249) (ForAllInputs (DataLoadPre (π.pc code 249) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((π.pc code 249) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 249) 9 (.sib 4 none 0 (.d8 0xe0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 250) (movR64M64Effect (π.pc code 250) 0 (.sib 4 none 0 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 250) (ForAllInputs (DataLoadPre (π.pc code 250) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 250) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 250) 0 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 251) (ForAllInputs (DataStorePre (π.pc code 251) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 251) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 251) 4 2 (.base 1 .none)) (Reg.operands [.xmm 2, .gpr 1] [])) #v[25, 55]
    (.letOp (n := 62) (.out (π.pc code 252) (addR64Imm8Effect (π.pc code 252) 1 0x4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 252) (fun s => s.RIP = (π.pc code 252)) (addR64Imm8Effect (π.pc code 252) 1 0x4) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 253) (addR64R64Effect (π.pc code 253) 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[57, 59]
    (.letOp (n := 65) (.exec (π.pc code 253) (fun s => s.RIP = (π.pc code 253)) (addR64R64Effect (π.pc code 253) 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[57, 59]
    (.letOp (n := 66) (.out (π.pc code 254) (cmpMREffect (π.pc code 254) 5 64 1 (.sib 4 none 0 (.d8 0xe8))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 4] []) (.flag .ZF)) #v[62, 4]
    (.letOp (n := 67) (.exec (π.pc code 254) (ForAllInputs (DataLoadPre (π.pc code 254) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 254) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 254) 5 64 1 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[62, 4]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 6, RegMap.args [(0, 59), (1, 62), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 64), (10, 10), (11, 11), (12, 12), (13, 13), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 27, RegMap.args [(0, 59), (1, 62), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 64), (10, 10), (11, 11), (12, 12), (13, 13), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 233) (cdqEffect (π.pc code 233) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (cdqEffect (π.pc code 233) 1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 234) (addR64R64Effect (π.pc code 234) 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 12] []) (.reg (.gpr 3))) #v[3, 12]
    (.letOp (n := 58) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (addR64R64Effect (π.pc code 234) 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 59) (.out (π.pc code 235) (addR64R64Effect (π.pc code 235) 5 12) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 12] []) (.reg (.gpr 5))) #v[5, 12]
    (.letOp (n := 60) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (addR64R64Effect (π.pc code 235) 5 12) (Reg.operands [.gpr 5, .gpr 12] [])) #v[5, 12]
    (.letOp (n := 61) (.out (π.pc code 236) (idivR32Effect (π.pc code 236) 2 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[6, 55, 0]
    (.letOp (n := 62) (.exec (π.pc code 236) (DivPre (fun s => s.RIP = (π.pc code 236)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 6 : Operand 32).read s))) (idivR32Effect (π.pc code 236) 2 6) (Reg.operands [.gpr 6, .gpr 2, .gpr 0] [])) #v[6, 55, 0]
    (.letOp (n := 63) (.out (π.pc code 237) (cdqeEffect (π.pc code 237) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (cdqeEffect (π.pc code 237) 2) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 238) (mulssXmmM32Effect (π.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 13, .gpr 0] []) (.reg (.mxcsr))) #v[23, 39, 13, 63]
    (.letOp (n := 66) (.out (π.pc code 238) (mulssXmmM32Effect (π.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 13, .gpr 0] []) (.reg (.xmm 0))) #v[23, 39, 13, 63]
    (.letOp (n := 67) (.exec (π.pc code 238) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 238) (fun s => AddrMode.addr (.sib 13 (some 0) 2 (.d8 0x0)) s ((π.pc code 238) + BitVec.ofNat 64 7)) 4))) (mulssXmmM32Effect (π.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))) (Reg.operands [.xmm 0, .mxcsr, .gpr 13, .gpr 0] [])) #v[23, 39, 13, 63]
    (.letOp (n := 68) (.out (π.pc code 239) (movR32R32Effect (π.pc code 239) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 69) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR32R32Effect (π.pc code 239) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 70) (.out (π.pc code 240) (cdqEffect (π.pc code 240) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[68]
    (.letOp (n := 71) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (cdqEffect (π.pc code 240) 1) (Reg.operands [.gpr 0] [])) #v[68]
    (.letOp (n := 72) (.out (π.pc code 241) (idivR32Effect (π.pc code 241) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[6, 70, 68]
    (.letOp (n := 73) (.out (π.pc code 241) (idivR32Effect (π.pc code 241) 2 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[6, 70, 68]
    (.letOp (n := 74) (.exec (π.pc code 241) (DivPre (fun s => s.RIP = (π.pc code 241)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 6 : Operand 32).read s))) (idivR32Effect (π.pc code 241) 2 6) (Reg.operands [.gpr 6, .gpr 2, .gpr 0] [])) #v[6, 70, 68]
    (.letOp (n := 75) (.out (π.pc code 242) (movsxdR64R32Effect (π.pc code 242) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (movsxdR64R32Effect (π.pc code 242) 3 7 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 243) (movR64M64Effect (π.pc code 243) 0 (.sib 4 none 0 (.d8 0xb8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 78) (.exec (π.pc code 243) (ForAllInputs (DataLoadPre (π.pc code 243) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb8)) s ((π.pc code 243) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 243) 0 (.sib 4 none 0 (.d8 0xb8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 79) (.out (π.pc code 244) (mulssXmmM32Effect (π.pc code 244) 5 0 (.sib 0 (some 7) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 0, .gpr 7] []) (.reg (.mxcsr))) #v[66, 65, 77, 75]
    (.letOp (n := 80) (.out (π.pc code 244) (mulssXmmM32Effect (π.pc code 244) 5 0 (.sib 0 (some 7) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 0, .gpr 7] []) (.reg (.xmm 0))) #v[66, 65, 77, 75]
    (.letOp (n := 81) (.exec (π.pc code 244) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 244) (fun s => AddrMode.addr (.sib 0 (some 7) 2 .none) s ((π.pc code 244) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 244) 5 0 (.sib 0 (some 7) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 0, .gpr 7] [])) #v[66, 65, 77, 75]
    (.letOp (n := 82) (.out (π.pc code 245) (addssXmmXmmEffect (π.pc code 245) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[25, 80, 79]
    (.letOp (n := 83) (.out (π.pc code 245) (addssXmmXmmEffect (π.pc code 245) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[25, 80, 79]
    (.letOp (n := 84) (.exec (π.pc code 245) (FpMasked (fun s => s.RIP = (π.pc code 245))) (addssXmmXmmEffect (π.pc code 245) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[25, 80, 79]
    (.letOp (n := 85) (.out (π.pc code 246) (cmpMREffect (π.pc code 246) 4 32 3 (.sib 4 none 0 (.d8 0xd0))) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 4] []) (.flag .SF)) #v[57, 4]
    (.letOp (n := 86) (.out (π.pc code 246) (cmpMREffect (π.pc code 246) 4 32 3 (.sib 4 none 0 (.d8 0xd0))) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 4] []) (.flag .OF)) #v[57, 4]
    (.letOp (n := 87) (.exec (π.pc code 246) (ForAllInputs (DataLoadPre (π.pc code 246) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd0)) s ((π.pc code 246) + BitVec.ofNat 64 4)) 4)) (cmpMREffect (π.pc code 246) 4 32 3 (.sib 4 none 0 (.d8 0xd0))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 88) (.pure (condOp 13)) #v[85, 86]
    (.terminate (.condBr (Fin.last 88) ⟨.local 7, RegMap.args [(0, 77), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (20, 85), (21, 86), (22, 22), (23, 80), (24, 24), (25, 83), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89⟩ ⟨.local 26, RegMap.args [(0, 77), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (20, 85), (21, 86), (22, 22), (23, 80), (24, 24), (25, 83), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89⟩)))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 231) (pxorXmmXmmEffect (π.pc code 231) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (pxorXmmXmmEffect (π.pc code 231) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 232) (cvtsi2ssXmmR32Effect (π.pc code 232) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .gpr 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 1, 39]
    (.letOp (n := 58) (.out (π.pc code 232) (cvtsi2ssXmmR32Effect (π.pc code 232) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .gpr 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 1, 39]
    (.letOp (n := 59) (.exec (π.pc code 232) (FpMasked (fun s => s.RIP = (π.pc code 232))) (cvtsi2ssXmmR32Effect (π.pc code 232) 4 0 1) (Reg.operands [.xmm 0, .gpr 1, .mxcsr] [])) #v[55, 1, 39]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 223) (leaR32Effect (π.pc code 223) 4 9 (.sib 7 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7, .gpr 2] []) (.reg (.gpr 9))) #v[7, 2]
    (.letOp (n := 56) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (leaR32Effect (π.pc code 223) 4 9 (.sib 7 (some 2) 0 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 57) (.out (π.pc code 224) (addR32R32Effect (π.pc code 224) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[2, 0]
    (.letOp (n := 58) (.exec (π.pc code 224) (fun s => s.RIP = (π.pc code 224)) (addR32R32Effect (π.pc code 224) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 59) (.out (π.pc code 225) (movsxdR64R32Effect (π.pc code 225) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (movsxdR64R32Effect (π.pc code 225) 3 9 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 226) (movsxdR64R32Effect (π.pc code 226) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (movsxdR64R32Effect (π.pc code 226) 3 2 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 227) (movsxR32M8Effect (π.pc code 227) 5 9 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 9] []) (.reg (.gpr 9))) #v[11, 59]
    (.letOp (n := 64) (.exec (π.pc code 227) (ForAllInputs (DataLoadPre (π.pc code 227) (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s ((π.pc code 227) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 227) 5 9 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 59]
    (.letOp (n := 65) (.out (π.pc code 228) (movsxR32M8Effect (π.pc code 228) 5 2 (.sib 10 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10, .gpr 2] []) (.reg (.gpr 2))) #v[10, 61]
    (.letOp (n := 66) (.exec (π.pc code 228) (ForAllInputs (DataLoadPre (π.pc code 228) (fun s => AddrMode.addr (.sib 10 (some 2) 0 .none) s ((π.pc code 228) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 228) 5 2 (.sib 10 (some 2) 0 .none)) (Reg.operands [.gpr 10, .gpr 2] [])) #v[10, 61]
    (.letOp (n := 67) (.out (π.pc code 229) (imulR32R32Effect (π.pc code 229) 4 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 2] []) (.reg (.gpr 9))) #v[63, 65]
    (.letOp (n := 68) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (imulR32R32Effect (π.pc code 229) 4 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[63, 65]
    (.letOp (n := 69) (.out (π.pc code 230) (addR32R32Effect (π.pc code 230) 3 1 9) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 9] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 70) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (addR32R32Effect (π.pc code 230) 3 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[1, 67]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 69), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 212) (leaR32Effect (π.pc code 212) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (leaR32Effect (π.pc code 212) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.letOp (n := 57) (.out (π.pc code 213) (addR32R32Effect (π.pc code 213) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (addR32R32Effect (π.pc code 213) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.letOp (n := 59) (.out (π.pc code 214) (addR32Imm8Effect (π.pc code 214) 3 2 0x6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (addR32Imm8Effect (π.pc code 214) 3 2 0x6) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 215) (movsxdR64R32Effect (π.pc code 215) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (movsxdR64R32Effect (π.pc code 215) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 216) (movsxdR64R32Effect (π.pc code 216) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (movsxdR64R32Effect (π.pc code 216) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 217) (movsxR32M8Effect (π.pc code 217) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 61]
    (.letOp (n := 66) (.exec (π.pc code 217) (ForAllInputs (DataLoadPre (π.pc code 217) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 217) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 217) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 61]
    (.letOp (n := 67) (.out (π.pc code 218) (movsxR32M8Effect (π.pc code 218) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 63]
    (.letOp (n := 68) (.exec (π.pc code 218) (ForAllInputs (DataLoadPre (π.pc code 218) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 218) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 218) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 63]
    (.letOp (n := 69) (.out (π.pc code 219) (imulR32R32Effect (π.pc code 219) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 67]
    (.letOp (n := 70) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (imulR32R32Effect (π.pc code 219) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 67]
    (.letOp (n := 71) (.out (π.pc code 220) (addR32R32Effect (π.pc code 220) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 69]
    (.letOp (n := 72) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (addR32R32Effect (π.pc code 220) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 69]
    (.letOp (n := 73) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 2 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[6, 59]
    (.letOp (n := 74) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 2 6 2) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 2] []) (.flag .SF)) #v[6, 59]
    (.letOp (n := 75) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 2 6 2) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 2] []) (.flag .OF)) #v[6, 59]
    (.letOp (n := 76) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (cmpR32R32Effect (π.pc code 221) 2 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 59]
    (.letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 201) (leaR32Effect (π.pc code 201) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (leaR32Effect (π.pc code 201) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.letOp (n := 57) (.out (π.pc code 202) (addR32R32Effect (π.pc code 202) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (addR32R32Effect (π.pc code 202) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.letOp (n := 59) (.out (π.pc code 203) (movsxdR64R32Effect (π.pc code 203) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (movsxdR64R32Effect (π.pc code 203) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 204) (movsxdR64R32Effect (π.pc code 204) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (movsxdR64R32Effect (π.pc code 204) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 205) (movsxR32M8Effect (π.pc code 205) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 61]
    (.letOp (n := 64) (.exec (π.pc code 205) (ForAllInputs (DataLoadPre (π.pc code 205) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 205) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 205) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 61]
    (.letOp (n := 65) (.out (π.pc code 206) (movsxR32M8Effect (π.pc code 206) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 59]
    (.letOp (n := 66) (.exec (π.pc code 206) (ForAllInputs (DataLoadPre (π.pc code 206) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 206) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 206) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 59]
    (.letOp (n := 67) (.out (π.pc code 207) (imulR32R32Effect (π.pc code 207) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (imulR32R32Effect (π.pc code 207) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 208) (leaR32Effect (π.pc code 208) 4 9 (.base 2 (.d8 0x5))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (leaR32Effect (π.pc code 208) 4 9 (.base 2 (.d8 0x5))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 209) (addR32R32Effect (π.pc code 209) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (addR32R32Effect (π.pc code 209) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.letOp (n := 73) (.out (π.pc code 210) (cmpR32R32Effect (π.pc code 210) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 210) (cmpR32R32Effect (π.pc code 210) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 210) (cmpR32R32Effect (π.pc code 210) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (cmpR32R32Effect (π.pc code 210) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 190) (leaR32Effect (π.pc code 190) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR32Effect (π.pc code 190) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.letOp (n := 57) (.out (π.pc code 191) (addR32R32Effect (π.pc code 191) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (addR32R32Effect (π.pc code 191) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.letOp (n := 59) (.out (π.pc code 192) (movsxdR64R32Effect (π.pc code 192) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (movsxdR64R32Effect (π.pc code 192) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 193) (movsxdR64R32Effect (π.pc code 193) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (movsxdR64R32Effect (π.pc code 193) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 194) (movsxR32M8Effect (π.pc code 194) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 61]
    (.letOp (n := 64) (.exec (π.pc code 194) (ForAllInputs (DataLoadPre (π.pc code 194) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 194) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 194) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 61]
    (.letOp (n := 65) (.out (π.pc code 195) (movsxR32M8Effect (π.pc code 195) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 59]
    (.letOp (n := 66) (.exec (π.pc code 195) (ForAllInputs (DataLoadPre (π.pc code 195) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 195) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 195) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 59]
    (.letOp (n := 67) (.out (π.pc code 196) (imulR32R32Effect (π.pc code 196) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (imulR32R32Effect (π.pc code 196) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 197) (leaR32Effect (π.pc code 197) 4 9 (.base 2 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (leaR32Effect (π.pc code 197) 4 9 (.base 2 (.d8 0x4))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 198) (addR32R32Effect (π.pc code 198) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (addR32R32Effect (π.pc code 198) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.letOp (n := 73) (.out (π.pc code 199) (cmpR32R32Effect (π.pc code 199) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 199) (cmpR32R32Effect (π.pc code 199) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 199) (cmpR32R32Effect (π.pc code 199) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (cmpR32R32Effect (π.pc code 199) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 179) (leaR32Effect (π.pc code 179) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (leaR32Effect (π.pc code 179) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.letOp (n := 57) (.out (π.pc code 180) (addR32R32Effect (π.pc code 180) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (addR32R32Effect (π.pc code 180) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.letOp (n := 59) (.out (π.pc code 181) (movsxdR64R32Effect (π.pc code 181) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movsxdR64R32Effect (π.pc code 181) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 182) (movsxdR64R32Effect (π.pc code 182) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movsxdR64R32Effect (π.pc code 182) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 183) (movsxR32M8Effect (π.pc code 183) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 61]
    (.letOp (n := 64) (.exec (π.pc code 183) (ForAllInputs (DataLoadPre (π.pc code 183) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 183) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 183) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 61]
    (.letOp (n := 65) (.out (π.pc code 184) (movsxR32M8Effect (π.pc code 184) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 59]
    (.letOp (n := 66) (.exec (π.pc code 184) (ForAllInputs (DataLoadPre (π.pc code 184) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 184) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 184) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 59]
    (.letOp (n := 67) (.out (π.pc code 185) (imulR32R32Effect (π.pc code 185) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (imulR32R32Effect (π.pc code 185) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 186) (leaR32Effect (π.pc code 186) 4 9 (.base 2 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (leaR32Effect (π.pc code 186) 4 9 (.base 2 (.d8 0x3))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 187) (addR32R32Effect (π.pc code 187) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (addR32R32Effect (π.pc code 187) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.letOp (n := 73) (.out (π.pc code 188) (cmpR32R32Effect (π.pc code 188) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 188) (cmpR32R32Effect (π.pc code 188) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 188) (cmpR32R32Effect (π.pc code 188) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (cmpR32R32Effect (π.pc code 188) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 168) (leaR32Effect (π.pc code 168) 4 14 (.sib 9 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 9, .gpr 0] []) (.reg (.gpr 14))) #v[9, 0]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (leaR32Effect (π.pc code 168) 4 14 (.sib 9 (some 0) 0 .none)) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.letOp (n := 57) (.out (π.pc code 169) (addR32R32Effect (π.pc code 169) 3 9 7) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 7] []) (.reg (.gpr 9))) #v[9, 7]
    (.letOp (n := 58) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (addR32R32Effect (π.pc code 169) 3 9 7) (Reg.operands [.gpr 9, .gpr 7] [])) #v[9, 7]
    (.letOp (n := 59) (.out (π.pc code 170) (movsxdR64R32Effect (π.pc code 170) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (movsxdR64R32Effect (π.pc code 170) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 171) (movsxdR64R32Effect (π.pc code 171) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (movsxdR64R32Effect (π.pc code 171) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 172) (movsxR32M8Effect (π.pc code 172) 5 9 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 9] []) (.reg (.gpr 9))) #v[11, 61]
    (.letOp (n := 64) (.exec (π.pc code 172) (ForAllInputs (DataLoadPre (π.pc code 172) (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s ((π.pc code 172) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 172) 5 9 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 61]
    (.letOp (n := 65) (.out (π.pc code 173) (movsxR32M8Effect (π.pc code 173) 5 14 (.sib 10 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 10, .gpr 14] []) (.reg (.gpr 14))) #v[10, 59]
    (.letOp (n := 66) (.exec (π.pc code 173) (ForAllInputs (DataLoadPre (π.pc code 173) (fun s => AddrMode.addr (.sib 10 (some 14) 0 .none) s ((π.pc code 173) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 173) 5 14 (.sib 10 (some 14) 0 .none)) (Reg.operands [.gpr 10, .gpr 14] [])) #v[10, 59]
    (.letOp (n := 67) (.out (π.pc code 174) (imulR32R32Effect (π.pc code 174) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (imulR32R32Effect (π.pc code 174) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 175) (leaR32Effect (π.pc code 175) 4 9 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (leaR32Effect (π.pc code 175) 4 9 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 176) (addR32R32Effect (π.pc code 176) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (addR32R32Effect (π.pc code 176) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.letOp (n := 73) (.out (π.pc code 177) (cmpR32R32Effect (π.pc code 177) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 177) (cmpR32R32Effect (π.pc code 177) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 177) (cmpR32R32Effect (π.pc code 177) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (cmpR32R32Effect (π.pc code 177) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 157) (leaR32Effect (π.pc code 157) 4 9 (.sib 7 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7, .gpr 2] []) (.reg (.gpr 9))) #v[7, 2]
    (.letOp (n := 56) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (leaR32Effect (π.pc code 157) 4 9 (.sib 7 (some 2) 0 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 57) (.out (π.pc code 158) (leaR32Effect (π.pc code 158) 4 14 (.sib 0 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 2] []) (.reg (.gpr 14))) #v[0, 2]
    (.letOp (n := 58) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (leaR32Effect (π.pc code 158) 4 14 (.sib 0 (some 2) 0 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 59) (.out (π.pc code 159) (movsxdR64R32Effect (π.pc code 159) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movsxdR64R32Effect (π.pc code 159) 3 9 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 160) (movsxdR64R32Effect (π.pc code 160) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (movsxdR64R32Effect (π.pc code 160) 3 14 14) (Reg.operands [.gpr 14] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 161) (movsxR32M8Effect (π.pc code 161) 5 9 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 9] []) (.reg (.gpr 9))) #v[11, 59]
    (.letOp (n := 64) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s ((π.pc code 161) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 161) 5 9 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 59]
    (.letOp (n := 65) (.out (π.pc code 162) (movsxR32M8Effect (π.pc code 162) 5 14 (.sib 10 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 10, .gpr 14] []) (.reg (.gpr 14))) #v[10, 61]
    (.letOp (n := 66) (.exec (π.pc code 162) (ForAllInputs (DataLoadPre (π.pc code 162) (fun s => AddrMode.addr (.sib 10 (some 14) 0 .none) s ((π.pc code 162) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 162) 5 14 (.sib 10 (some 14) 0 .none)) (Reg.operands [.gpr 10, .gpr 14] [])) #v[10, 61]
    (.letOp (n := 67) (.out (π.pc code 163) (imulR32R32Effect (π.pc code 163) 4 9 14) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 14] []) (.reg (.gpr 9))) #v[63, 65]
    (.letOp (n := 68) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (imulR32R32Effect (π.pc code 163) 4 9 14) (Reg.operands [.gpr 9, .gpr 14] [])) #v[63, 65]
    (.letOp (n := 69) (.out (π.pc code 164) (addR32R32Effect (π.pc code 164) 3 1 9) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 9] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 70) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (addR32R32Effect (π.pc code 164) 3 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[1, 67]
    (.letOp (n := 71) (.out (π.pc code 165) (leaR32Effect (π.pc code 165) 4 9 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 72) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (leaR32Effect (π.pc code 165) 4 9 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 73) (.out (π.pc code 166) (cmpR32R32Effect (π.pc code 166) 3 9 6) (EffectPart.reads (.flag .SF) [.gpr 9, .gpr 6] []) (.flag .SF)) #v[71, 6]
    (.letOp (n := 74) (.out (π.pc code 166) (cmpR32R32Effect (π.pc code 166) 3 9 6) (EffectPart.reads (.flag .OF) [.gpr 9, .gpr 6] []) (.flag .OF)) #v[71, 6]
    (.letOp (n := 75) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (cmpR32R32Effect (π.pc code 166) 3 9 6) (Reg.operands [.gpr 9, .gpr 6] [])) #v[71, 6]
    (.letOp (n := 76) (.pure (condOp 13)) #v[73, 74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 24, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (pshufdXmmXmmImm8Effect (π.pc code 143) 5 3 3 0x4e) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3] []) (.reg (.xmm 3))) #v[26]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (pshufdXmmXmmImm8Effect (π.pc code 143) 5 3 3 0x4e) (Reg.operands [.xmm 3] [])) #v[26]
    (.letOp (n := 57) (.out (π.pc code 144) (padddXmmXmmEffect (π.pc code 144) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3] []) (.reg (.xmm 1))) #v[24, 55]
    (.letOp (n := 58) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (padddXmmXmmEffect (π.pc code 144) 4 1 3) (Reg.operands [.xmm 1, .xmm 3] [])) #v[24, 55]
    (.letOp (n := 59) (.out (π.pc code 145) (movdqaXmmXmmEffect (π.pc code 145) 5 3 8) (EffectPart.reads (.reg (.xmm 3)) [.xmm 8] []) (.reg (.xmm 3))) #v[31]
    (.letOp (n := 60) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (movdqaXmmXmmEffect (π.pc code 145) 5 3 8) (Reg.operands [.xmm 8] [])) #v[31]
    (.letOp (n := 61) (.out (π.pc code 146) (pcmpgtwXmmXmmEffect (π.pc code 146) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 0] []) (.reg (.xmm 3))) #v[59, 23]
    (.letOp (n := 62) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (pcmpgtwXmmXmmEffect (π.pc code 146) 4 3 0) (Reg.operands [.xmm 3, .xmm 0] [])) #v[59, 23]
    (.letOp (n := 63) (.out (π.pc code 147) (punpcklwdXmmXmmEffect (π.pc code 147) 4 4 3) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 3] []) (.reg (.xmm 4))) #v[27, 61]
    (.letOp (n := 64) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (punpcklwdXmmXmmEffect (π.pc code 147) 4 4 3) (Reg.operands [.xmm 4, .xmm 3] [])) #v[27, 61]
    (.letOp (n := 65) (.out (π.pc code 148) (punpcklwdXmmXmmEffect (π.pc code 148) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3] []) (.reg (.xmm 0))) #v[23, 61]
    (.letOp (n := 66) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (punpcklwdXmmXmmEffect (π.pc code 148) 4 0 3) (Reg.operands [.xmm 0, .xmm 3] [])) #v[23, 61]
    (.letOp (n := 67) (.out (π.pc code 149) (padddXmmXmmEffect (π.pc code 149) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4] []) (.reg (.xmm 1))) #v[57, 63]
    (.letOp (n := 68) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (padddXmmXmmEffect (π.pc code 149) 4 1 4) (Reg.operands [.xmm 1, .xmm 4] [])) #v[57, 63]
    (.letOp (n := 69) (.out (π.pc code 150) (pshufdXmmXmmImm8Effect (π.pc code 150) 5 0 0 0x4e) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (pshufdXmmXmmImm8Effect (π.pc code 150) 5 0 0 0x4e) (Reg.operands [.xmm 0] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 151) (padddXmmXmmEffect (π.pc code 151) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[67, 69]
    (.letOp (n := 72) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (padddXmmXmmEffect (π.pc code 151) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[67, 69]
    (.letOp (n := 73) (.out (π.pc code 152) (movdqaXmmXmmEffect (π.pc code 152) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (movdqaXmmXmmEffect (π.pc code 152) 4 0 1) (Reg.operands [.xmm 1] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 153) (psrlqXmmImm8Effect (π.pc code 153) 5 0 0x20) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (psrlqXmmImm8Effect (π.pc code 153) 5 0 0x20) (Reg.operands [.xmm 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 154) (padddXmmXmmEffect (π.pc code 154) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[71, 75]
    (.letOp (n := 78) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (padddXmmXmmEffect (π.pc code 154) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[71, 75]
    (.letOp (n := 79) (.out (π.pc code 155) (movdR32XmmEffect (π.pc code 155) 4 1 1) (EffectPart.reads (.reg (.gpr 1)) [.xmm 1] []) (.reg (.gpr 1))) #v[77]
    (.letOp (n := 80) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movdR32XmmEffect (π.pc code 155) 4 1 1) (Reg.operands [.xmm 1] [])) #v[77]
    (.letOp (n := 81) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 81) ⟨.local 24, RegMap.args [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (punpcklbwXmmXmmEffect (π.pc code 129) 5 10 6) (EffectPart.reads (.reg (.xmm 10)) [.xmm 10, .xmm 6] []) (.reg (.xmm 10))) #v[33, 29]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (punpcklbwXmmXmmEffect (π.pc code 129) 5 10 6) (Reg.operands [.xmm 10, .xmm 6] [])) #v[33, 29]
    (.letOp (n := 57) (.out (π.pc code 130) (punpcklbwXmmXmmEffect (π.pc code 130) 4 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 5] []) (.reg (.xmm 0))) #v[23, 28]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (punpcklbwXmmXmmEffect (π.pc code 130) 4 0 5) (Reg.operands [.xmm 0, .xmm 5] [])) #v[23, 28]
    (.letOp (n := 59) (.out (π.pc code 131) (pmullwXmmXmmEffect (π.pc code 131) 5 3 10) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 10] []) (.reg (.xmm 3))) #v[26, 55]
    (.letOp (n := 60) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (pmullwXmmXmmEffect (π.pc code 131) 5 3 10) (Reg.operands [.xmm 3, .xmm 10] [])) #v[26, 55]
    (.letOp (n := 61) (.out (π.pc code 132) (punpcklbwXmmXmmEffect (π.pc code 132) 4 4 6) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 6] []) (.reg (.xmm 4))) #v[27, 29]
    (.letOp (n := 62) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (punpcklbwXmmXmmEffect (π.pc code 132) 4 4 6) (Reg.operands [.xmm 4, .xmm 6] [])) #v[27, 29]
    (.letOp (n := 63) (.out (π.pc code 133) (pshufdXmmXmmImm8Effect (π.pc code 133) 5 0 0 0x4e) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (pshufdXmmXmmImm8Effect (π.pc code 133) 5 0 0 0x4e) (Reg.operands [.xmm 0] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 134) (pshufdXmmXmmImm8Effect (π.pc code 134) 5 4 4 0x4e) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4] []) (.reg (.xmm 4))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (pshufdXmmXmmImm8Effect (π.pc code 134) 5 4 4 0x4e) (Reg.operands [.xmm 4] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 135) (pmullwXmmXmmEffect (π.pc code 135) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4] []) (.reg (.xmm 0))) #v[63, 65]
    (.letOp (n := 68) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (pmullwXmmXmmEffect (π.pc code 135) 4 0 4) (Reg.operands [.xmm 0, .xmm 4] [])) #v[63, 65]
    (.letOp (n := 69) (.out (π.pc code 136) (movdqaXmmXmmEffect (π.pc code 136) 5 4 8) (EffectPart.reads (.reg (.xmm 4)) [.xmm 8] []) (.reg (.xmm 4))) #v[31]
    (.letOp (n := 70) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movdqaXmmXmmEffect (π.pc code 136) 5 4 8) (Reg.operands [.xmm 8] [])) #v[31]
    (.letOp (n := 71) (.out (π.pc code 137) (pcmpgtwXmmXmmEffect (π.pc code 137) 4 4 3) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 3] []) (.reg (.xmm 4))) #v[69, 59]
    (.letOp (n := 72) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (pcmpgtwXmmXmmEffect (π.pc code 137) 4 4 3) (Reg.operands [.xmm 4, .xmm 3] [])) #v[69, 59]
    (.letOp (n := 73) (.out (π.pc code 138) (movdqaXmmXmmEffect (π.pc code 138) 4 5 3) (EffectPart.reads (.reg (.xmm 5)) [.xmm 3] []) (.reg (.xmm 5))) #v[59]
    (.letOp (n := 74) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (movdqaXmmXmmEffect (π.pc code 138) 4 5 3) (Reg.operands [.xmm 3] [])) #v[59]
    (.letOp (n := 75) (.out (π.pc code 139) (punpcklwdXmmXmmEffect (π.pc code 139) 4 5 4) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 4] []) (.reg (.xmm 5))) #v[73, 71]
    (.letOp (n := 76) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (punpcklwdXmmXmmEffect (π.pc code 139) 4 5 4) (Reg.operands [.xmm 5, .xmm 4] [])) #v[73, 71]
    (.letOp (n := 77) (.out (π.pc code 140) (punpcklwdXmmXmmEffect (π.pc code 140) 4 3 4) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 4] []) (.reg (.xmm 3))) #v[59, 71]
    (.letOp (n := 78) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (punpcklwdXmmXmmEffect (π.pc code 140) 4 3 4) (Reg.operands [.xmm 3, .xmm 4] [])) #v[59, 71]
    (.letOp (n := 79) (.out (π.pc code 141) (movdqaXmmXmmEffect (π.pc code 141) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 0] []) (.reg (.xmm 4))) #v[67]
    (.letOp (n := 80) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (movdqaXmmXmmEffect (π.pc code 141) 4 4 0) (Reg.operands [.xmm 0] [])) #v[67]
    (.letOp (n := 81) (.out (π.pc code 142) (padddXmmXmmEffect (π.pc code 142) 4 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 5] []) (.reg (.xmm 1))) #v[24, 75]
    (.letOp (n := 82) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (padddXmmXmmEffect (π.pc code 142) 4 1 5) (Reg.operands [.xmm 1, .xmm 5] [])) #v[24, 75]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 81), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩)))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (leaR64Effect (π.pc code 114) 1 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 11, .gpr 9] []) (.reg (.gpr 1))) #v[11, 9]
    (.letOp (n := 56) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (leaR64Effect (π.pc code 114) 1 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 9]
    (.letOp (n := 57) (.out (π.pc code 115) (addR64R64Effect (π.pc code 115) 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 10] []) (.reg (.gpr 9))) #v[9, 10]
    (.letOp (n := 58) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR64R64Effect (π.pc code 115) 9 10) (Reg.operands [.gpr 9, .gpr 10] [])) #v[9, 10]
    (.letOp (n := 59) (.out (π.pc code 116) (movdqaXmmXmmEffect (π.pc code 116) 5 6 9) (EffectPart.reads (.reg (.xmm 6)) [.xmm 9] []) (.reg (.xmm 6))) #v[32]
    (.letOp (n := 60) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (movdqaXmmXmmEffect (π.pc code 116) 5 6 9) (Reg.operands [.xmm 9] [])) #v[32]
    (.letOp (n := 61) (.out (π.pc code 117) (movqXmmM64Effect (π.pc code 117) 5 4 (.sib 1 (some 3) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 1, .gpr 3] []) (.reg (.xmm 4))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.sib 1 (some 3) 0 .none) s ((π.pc code 117) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 117) 5 4 (.sib 1 (some 3) 0 .none)) (Reg.operands [.gpr 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 63) (.out (π.pc code 118) (movqXmmM64Effect (π.pc code 118) 6 0 (.sib 9 (some 5) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 9, .gpr 5] []) (.reg (.xmm 0))) #v[57, 5]
    (.letOp (n := 64) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 9 (some 5) 0 .none) s ((π.pc code 118) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 118) 6 0 (.sib 9 (some 5) 0 .none)) (Reg.operands [.gpr 9, .gpr 5] [])) #v[57, 5]
    (.letOp (n := 65) (.out (π.pc code 119) (movdqaXmmXmmEffect (π.pc code 119) 5 5 9) (EffectPart.reads (.reg (.xmm 5)) [.xmm 9] []) (.reg (.xmm 5))) #v[32]
    (.letOp (n := 66) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (movdqaXmmXmmEffect (π.pc code 119) 5 5 9) (Reg.operands [.xmm 9] [])) #v[32]
    (.letOp (n := 67) (.out (π.pc code 120) (movR32R32Effect (π.pc code 120) 3 9 14) (EffectPart.reads (.reg (.gpr 9)) [.gpr 14] []) (.reg (.gpr 9))) #v[14]
    (.letOp (n := 68) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR32R32Effect (π.pc code 120) 3 9 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 69) (.out (π.pc code 121) (andR32Imm8Effect (π.pc code 121) 4 9 0xf8) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (andR32Imm8Effect (π.pc code 121) 4 9 0xf8) (Reg.operands [.gpr 9] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 122) (pcmpgtbXmmXmmEffect (π.pc code 122) 4 5 0) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 0] []) (.reg (.xmm 5))) #v[65, 63]
    (.letOp (n := 72) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (pcmpgtbXmmXmmEffect (π.pc code 122) 4 5 0) (Reg.operands [.xmm 5, .xmm 0] [])) #v[65, 63]
    (.letOp (n := 73) (.out (π.pc code 123) (pcmpgtbXmmXmmEffect (π.pc code 123) 4 6 4) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 4] []) (.reg (.xmm 6))) #v[59, 61]
    (.letOp (n := 74) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (pcmpgtbXmmXmmEffect (π.pc code 123) 4 6 4) (Reg.operands [.xmm 6, .xmm 4] [])) #v[59, 61]
    (.letOp (n := 75) (.out (π.pc code 124) (movdqaXmmXmmEffect (π.pc code 124) 5 10 4) (EffectPart.reads (.reg (.xmm 10)) [.xmm 4] []) (.reg (.xmm 10))) #v[61]
    (.letOp (n := 76) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movdqaXmmXmmEffect (π.pc code 124) 5 10 4) (Reg.operands [.xmm 4] [])) #v[61]
    (.letOp (n := 77) (.out (π.pc code 125) (addR32R32Effect (π.pc code 125) 3 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 9] []) (.reg (.gpr 2))) #v[2, 69]
    (.letOp (n := 78) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (addR32R32Effect (π.pc code 125) 3 2 9) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 69]
    (.letOp (n := 79) (.out (π.pc code 126) (movdqaXmmXmmEffect (π.pc code 126) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[63]
    (.letOp (n := 80) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movdqaXmmXmmEffect (π.pc code 126) 4 3 0) (Reg.operands [.xmm 0] [])) #v[63]
    (.letOp (n := 81) (.out (π.pc code 127) (andR32Imm8Effect (π.pc code 127) 4 14 0x7) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 82) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (andR32Imm8Effect (π.pc code 127) 4 14 0x7) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 83) (.out (π.pc code 128) (punpcklbwXmmXmmEffect (π.pc code 128) 4 3 5) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 5] []) (.reg (.xmm 3))) #v[79, 71]
    (.letOp (n := 84) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (punpcklbwXmmXmmEffect (π.pc code 128) 4 3 5) (Reg.operands [.xmm 3, .xmm 5] [])) #v[79, 71]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 83), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (movR32R32Effect (π.pc code 109) 3 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR32R32Effect (π.pc code 109) 3 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 110) (subR32R32Effect (π.pc code 110) 3 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[55, 9]
    (.letOp (n := 58) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (subR32R32Effect (π.pc code 110) 3 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[55, 9]
    (.letOp (n := 59) (.out (π.pc code 111) (leaR32Effect (π.pc code 111) 4 15 (.base 14 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 14] []) (.reg (.gpr 15))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (leaR32Effect (π.pc code 111) 4 15 (.base 14 (.d8 0xff))) (Reg.operands [.gpr 14] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 112) (cmpR32Imm8Effect (π.pc code 112) 4 15 0x6) (EffectPart.reads (.flag .CF) [.gpr 15] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 112) (cmpR32Imm8Effect (π.pc code 112) 4 15 0x6) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (cmpR32Imm8Effect (π.pc code 112) 4 15 0x6) (Reg.operands [.gpr 15] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (movdqaXmmXmmEffect (π.pc code 94) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movdqaXmmXmmEffect (π.pc code 94) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 57) (.out (π.pc code 95) (movR32R32Effect (π.pc code 95) 2 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (movR32R32Effect (π.pc code 95) 2 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 96) (psrldqXmmImm8Effect (π.pc code 96) 5 0 0x8) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (psrldqXmmImm8Effect (π.pc code 96) 5 0 0x8) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 97) (andR32Imm8Effect (π.pc code 97) 3 2 0xf0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (andR32Imm8Effect (π.pc code 97) 3 2 0xf0) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 98) (padddXmmXmmEffect (π.pc code 98) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[59, 24]
    (.letOp (n := 64) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (padddXmmXmmEffect (π.pc code 98) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[59, 24]
    (.letOp (n := 65) (.out (π.pc code 99) (movR32R32Effect (π.pc code 99) 3 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR32R32Effect (π.pc code 99) 3 9 2) (Reg.operands [.gpr 2] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 100) (movdqaXmmXmmEffect (π.pc code 100) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movdqaXmmXmmEffect (π.pc code 100) 4 3 0) (Reg.operands [.xmm 0] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 101) (psrldqXmmImm8Effect (π.pc code 101) 5 3 0x4) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3] []) (.reg (.xmm 3))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (psrldqXmmImm8Effect (π.pc code 101) 5 3 0x4) (Reg.operands [.xmm 3] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 102) (padddXmmXmmEffect (π.pc code 102) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3] []) (.reg (.xmm 0))) #v[63, 69]
    (.letOp (n := 72) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (padddXmmXmmEffect (π.pc code 102) 4 0 3) (Reg.operands [.xmm 0, .xmm 3] [])) #v[63, 69]
    (.letOp (n := 73) (.out (π.pc code 103) (movdR32XmmEffect (π.pc code 103) 4 1 0) (EffectPart.reads (.reg (.gpr 1)) [.xmm 0] []) (.reg (.gpr 1))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movdR32XmmEffect (π.pc code 103) 4 1 0) (Reg.operands [.xmm 0] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 104) (movdqaXmmXmmEffect (π.pc code 104) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 76) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movdqaXmmXmmEffect (π.pc code 104) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 77) (.out (π.pc code 105) (psrldqXmmImm8Effect (π.pc code 105) 5 1 0x8) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[24]
    (.letOp (n := 78) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (psrldqXmmImm8Effect (π.pc code 105) 5 1 0x8) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 79) (.out (π.pc code 106) (padddXmmXmmEffect (π.pc code 106) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[77, 75]
    (.letOp (n := 80) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (padddXmmXmmEffect (π.pc code 106) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[77, 75]
    (.letOp (n := 81) (.out (π.pc code 107) (cmpR32R32Effect (π.pc code 107) 2 2 6) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 6] []) (.flag .ZF)) #v[61, 6]
    (.letOp (n := 82) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (cmpR32R32Effect (π.pc code 107) 2 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[61, 6]
    (.letOp (n := 83) (.pure (condOp 4)) #v[81]
    (.terminate (.condBr (Fin.last 83) ⟨.local 24, RegMap.args [(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (punpckhbwXmmXmmEffect (π.pc code 84) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6] []) (.reg (.xmm 0))) #v[23, 29]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (punpckhbwXmmXmmEffect (π.pc code 84) 4 0 6) (Reg.operands [.xmm 0, .xmm 6] [])) #v[23, 29]
    (.letOp (n := 57) (.out (π.pc code 85) (movdqaXmmXmmEffect (π.pc code 85) 5 6 11) (EffectPart.reads (.reg (.xmm 6)) [.xmm 11] []) (.reg (.xmm 6))) #v[34]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movdqaXmmXmmEffect (π.pc code 85) 5 6 11) (Reg.operands [.xmm 11] [])) #v[34]
    (.letOp (n := 59) (.out (π.pc code 86) (punpckhbwXmmXmmEffect (π.pc code 86) 4 6 5) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 5] []) (.reg (.xmm 6))) #v[57, 28]
    (.letOp (n := 60) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (punpckhbwXmmXmmEffect (π.pc code 86) 4 6 5) (Reg.operands [.xmm 6, .xmm 5] [])) #v[57, 28]
    (.letOp (n := 61) (.out (π.pc code 87) (punpcklbwXmmXmmEffect (π.pc code 87) 4 4 5) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 5] []) (.reg (.xmm 4))) #v[27, 28]
    (.letOp (n := 62) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (punpcklbwXmmXmmEffect (π.pc code 87) 4 4 5) (Reg.operands [.xmm 4, .xmm 5] [])) #v[27, 28]
    (.letOp (n := 63) (.out (π.pc code 88) (pmaddwdXmmXmmEffect (π.pc code 88) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6] []) (.reg (.xmm 0))) #v[55, 59]
    (.letOp (n := 64) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (pmaddwdXmmXmmEffect (π.pc code 88) 4 0 6) (Reg.operands [.xmm 0, .xmm 6] [])) #v[55, 59]
    (.letOp (n := 65) (.out (π.pc code 89) (pmaddwdXmmXmmEffect (π.pc code 89) 4 3 4) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 4] []) (.reg (.xmm 3))) #v[26, 61]
    (.letOp (n := 66) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (pmaddwdXmmXmmEffect (π.pc code 89) 4 3 4) (Reg.operands [.xmm 3, .xmm 4] [])) #v[26, 61]
    (.letOp (n := 67) (.out (π.pc code 90) (padddXmmXmmEffect (π.pc code 90) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[24, 63]
    (.letOp (n := 68) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (padddXmmXmmEffect (π.pc code 90) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[24, 63]
    (.letOp (n := 69) (.out (π.pc code 91) (padddXmmXmmEffect (π.pc code 91) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3] []) (.reg (.xmm 1))) #v[67, 65]
    (.letOp (n := 70) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (padddXmmXmmEffect (π.pc code 91) 4 1 3) (Reg.operands [.xmm 1, .xmm 3] [])) #v[67, 65]
    (.letOp (n := 71) (.out (π.pc code 92) (cmpR64R64Effect (π.pc code 92) 8 2) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 2] []) (.flag .ZF)) #v[8, 2]
    (.letOp (n := 72) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (cmpR64R64Effect (π.pc code 92) 8 2) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.letOp (n := 73) (.pure (condOp 5)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movdquXmmM128Effect (π.pc code 74) 5 0 (.sib 1 (some 2) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 1, .gpr 2] []) (.reg (.xmm 0))) #v[1, 2]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.sib 1 (some 2) 0 .none) s ((π.pc code 74) + BitVec.ofNat 64 5)) 16)) (movdquXmmM128Effect (π.pc code 74) 5 0 (.sib 1 (some 2) 0 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 57) (.out (π.pc code 75) (movdquXmmM128Effect (π.pc code 75) 6 11 (.sib 9 (some 2) 0 .none)) (EffectPart.reads (.reg (.xmm 11)) [.gpr 9, .gpr 2] []) (.reg (.xmm 11))) #v[9, 2]
    (.letOp (n := 58) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 9 (some 2) 0 .none) s ((π.pc code 75) + BitVec.ofNat 64 6)) 16)) (movdquXmmM128Effect (π.pc code 75) 6 11 (.sib 9 (some 2) 0 .none)) (Reg.operands [.gpr 9, .gpr 2] [])) #v[9, 2]
    (.letOp (n := 59) (.out (π.pc code 76) (movdqaXmmXmmEffect (π.pc code 76) 4 6 7) (EffectPart.reads (.reg (.xmm 6)) [.xmm 7] []) (.reg (.xmm 6))) #v[30]
    (.letOp (n := 60) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movdqaXmmXmmEffect (π.pc code 76) 4 6 7) (Reg.operands [.xmm 7] [])) #v[30]
    (.letOp (n := 61) (.out (π.pc code 77) (movdqaXmmXmmEffect (π.pc code 77) 4 5 7) (EffectPart.reads (.reg (.xmm 5)) [.xmm 7] []) (.reg (.xmm 5))) #v[30]
    (.letOp (n := 62) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movdqaXmmXmmEffect (π.pc code 77) 4 5 7) (Reg.operands [.xmm 7] [])) #v[30]
    (.letOp (n := 63) (.out (π.pc code 78) (addR64Imm8Effect (π.pc code 78) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (addR64Imm8Effect (π.pc code 78) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 79) (pcmpgtbXmmXmmEffect (π.pc code 79) 4 6 0) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 0] []) (.reg (.xmm 6))) #v[59, 55]
    (.letOp (n := 66) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (pcmpgtbXmmXmmEffect (π.pc code 79) 4 6 0) (Reg.operands [.xmm 6, .xmm 0] [])) #v[59, 55]
    (.letOp (n := 67) (.out (π.pc code 80) (pcmpgtbXmmXmmEffect (π.pc code 80) 5 5 11) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 11] []) (.reg (.xmm 5))) #v[61, 57]
    (.letOp (n := 68) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (pcmpgtbXmmXmmEffect (π.pc code 80) 5 5 11) (Reg.operands [.xmm 5, .xmm 11] [])) #v[61, 57]
    (.letOp (n := 69) (.out (π.pc code 81) (movdqaXmmXmmEffect (π.pc code 81) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movdqaXmmXmmEffect (π.pc code 81) 4 3 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 71) (.out (π.pc code 82) (movdqaXmmXmmEffect (π.pc code 82) 5 4 11) (EffectPart.reads (.reg (.xmm 4)) [.xmm 11] []) (.reg (.xmm 4))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movdqaXmmXmmEffect (π.pc code 82) 5 4 11) (Reg.operands [.xmm 11] [])) #v[57]
    (.letOp (n := 73) (.out (π.pc code 83) (punpcklbwXmmXmmEffect (π.pc code 83) 4 3 6) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 6] []) (.reg (.xmm 3))) #v[69, 65]
    (.letOp (n := 74) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (punpcklbwXmmXmmEffect (π.pc code 83) 4 3 6) (Reg.operands [.xmm 3, .xmm 6] [])) #v[69, 65]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 73), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (leaR64Effect (π.pc code 69) 9 (.sib 11 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 3] []) (.reg (.gpr 9))) #v[11, 3]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (leaR64Effect (π.pc code 69) 9 (.sib 11 (some 3) 0 .none)) (Reg.operands [.gpr 11, .gpr 3] [])) #v[11, 3]
    (.letOp (n := 57) (.out (π.pc code 70) (leaR64Effect (π.pc code 70) 1 (.sib 10 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10, .gpr 5] []) (.reg (.gpr 1))) #v[10, 5]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (leaR64Effect (π.pc code 70) 1 (.sib 10 (some 5) 0 .none)) (Reg.operands [.gpr 10, .gpr 5] [])) #v[10, 5]
    (.letOp (n := 59) (.out (π.pc code 71) (pxorXmmXmmEffect (π.pc code 71) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (pxorXmmXmmEffect (π.pc code 71) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 72) (xorR32R32Effect (π.pc code 72) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (xorR32R32Effect (π.pc code 72) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (fun _ => nopEffect (π.pc code 73) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (movR64M64Effect (π.pc code 63) 1 (.sib 4 none 0 (.d8 0xc0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 63) (ForAllInputs (DataLoadPre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 63) 1 (.sib 4 none 0 (.d8 0xc0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 64) (cmpMImm8Effect (π.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 64) (cmpMImm8Effect (π.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd4)) s ((π.pc code 64) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 65) (movR64M64Effect (π.pc code 65) 11 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 1] []) (.reg (.gpr 11))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 65) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 65) 11 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 66) (movR64M64Effect (π.pc code 66) 1 (.sib 4 none 0 (.d8 0xc8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((π.pc code 66) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 66) 1 (.sib 4 none 0 (.d8 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 10 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1] []) (.reg (.gpr 10))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 67) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 67) 10 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[62]
    (.letOp (n := 66) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 66) ⟨.local 28, RegMap.args [(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 2 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 59) (movR32R32Effect (π.pc code 59) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR32R32Effect (π.pc code 59) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 60) (pxorXmmXmmEffect (π.pc code 60) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (pxorXmmXmmEffect (π.pc code 60) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 61) (.out (π.pc code 61) (testR32R32Effect (π.pc code 61) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 62) (.out (π.pc code 61) (testR32R32Effect (π.pc code 61) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[6, 6]
    (.letOp (n := 63) (.out (π.pc code 61) (testR32R32Effect (π.pc code 61) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[6, 6]
    (.letOp (n := 64) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (testR32R32Effect (π.pc code 61) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 65) (.pure (condOp 14)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 25, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 8, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd8)) s ((π.pc code 51) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 51) 1 (.sib 4 none 0 (.d8 0xd8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 56) (.out (π.pc code 52) (movR64R64Effect (π.pc code 52) 5 9) (EffectPart.reads (.reg (.gpr 5)) [.gpr 9] []) (.reg (.gpr 5))) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR64R64Effect (π.pc code 52) 5 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.out (π.pc code 53) (xorR32R32Effect (π.pc code 53) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (xorR32R32Effect (π.pc code 53) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 54) (pxorXmmXmmEffect (π.pc code 54) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 61) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (pxorXmmXmmEffect (π.pc code 54) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 62) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((π.pc code 55) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 55) 9 (.sib 4 none 0 (.d8 0xe0))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 63) (.out (π.pc code 56) (pxorXmmXmmEffect (π.pc code 56) 4 7 7) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 7] []) (.reg (.xmm 7))) #v[30, 30]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (pxorXmmXmmEffect (π.pc code 56) 4 7 7) (Reg.operands [.xmm 7, .xmm 7] [])) #v[30, 30]
    (.letOp (n := 65) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (fun _ => nopEffect (π.pc code 57) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 0 (.sib 4 none 0 (.d8 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((π.pc code 37) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 37) 0 (.sib 4 none 0 (.d8 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 38) (movR32R32Effect (π.pc code 38) 3 8 6) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6] []) (.reg (.gpr 8))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32R32Effect (π.pc code 38) 3 8 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 39) 11 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 11, .gpr 4] [])) #v[11, 4]
    (.letOp (n := 60) (.out (π.pc code 40) (movsxdR64R32Effect (π.pc code 40) 3 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 61) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movsxdR64R32Effect (π.pc code 40) 3 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 41) 10 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 63) (.out (π.pc code 42) (shrR32Effect (π.pc code 42) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (shrR32Effect (π.pc code 42) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 43) (pxorXmmXmmEffect (π.pc code 43) 5 9 9) (EffectPart.reads (.reg (.xmm 9)) [.xmm 9, .xmm 9] []) (.reg (.xmm 9))) #v[32, 32]
    (.letOp (n := 66) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (pxorXmmXmmEffect (π.pc code 43) 5 9 9) (Reg.operands [.xmm 9, .xmm 9] [])) #v[32, 32]
    (.letOp (n := 67) (.out (π.pc code 44) (pxorXmmXmmEffect (π.pc code 44) 5 8 8) (EffectPart.reads (.reg (.xmm 8)) [.xmm 8, .xmm 8] []) (.reg (.xmm 8))) #v[31, 31]
    (.letOp (n := 68) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (pxorXmmXmmEffect (π.pc code 44) 5 8 8) (Reg.operands [.xmm 8, .xmm 8] [])) #v[31, 31]
    (.letOp (n := 69) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 13 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 45) 13 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 71) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 0 (.sib 4 none 0 (.d8 0xc0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 46) 0 (.sib 4 none 0 (.d8 0xc0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.out (π.pc code 47) (shlR64Effect (π.pc code 47) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (shlR64Effect (π.pc code 47) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 75) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 77) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb8)) s ((π.pc code 49) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 49) 0 (.sib 4 none 0 (.d8 0xb8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[75, 4]
    (.letOp (n := 78) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (fun _ => nopEffect (π.pc code 50) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 2 12) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 2 13) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 2 14) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 2 15) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[71]
    (.letOp (n := 74) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 36) (ForAllInputs (DataRetPre (π.pc code 36))) (retEffect) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 74), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76) (some ⟨73, by decide⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 25) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 25) 6 (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 56) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 1 0x4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.out (π.pc code 27) (addR64R64Effect (π.pc code 27) 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 10] []) (.reg (.gpr 9))) #v[9, 10]
    (.letOp (n := 59) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64R64Effect (π.pc code 27) 9 10) (Reg.operands [.gpr 9, .gpr 10] [])) #v[9, 10]
    (.letOp (n := 60) (.out (π.pc code 28) (cmpR64R64Effect (π.pc code 28) 11 1) (EffectPart.reads (.flag .ZF) [.gpr 11, .gpr 1] []) (.flag .ZF)) #v[11, 56]
    (.letOp (n := 61) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR64R64Effect (π.pc code 28) 11 1) (Reg.operands [.gpr 11, .gpr 1] [])) #v[11, 56]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 2, RegMap.args [(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (testR32R32Effect (π.pc code 23) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR32R32Effect (π.pc code 23) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR32M32LowEffect (π.pc code 11) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 11) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 11) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 12) (movR32R32Effect (π.pc code 12) 2 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1] []) (.reg (.gpr 3))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32R32Effect (π.pc code 12) 2 3 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 13) (movR32R32Effect (π.pc code 13) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32R32Effect (π.pc code 13) 2 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 11 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 7, .gpr 0] []) (.reg (.gpr 11))) #v[7, 0]
    (.letOp (n := 62) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 11 (.sib 7 (some 0) 2 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.letOp (n := 63) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 16) (movsxdR64R32Effect (π.pc code 16) 3 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movsxdR64R32Effect (π.pc code 16) 3 10 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 67) (.out (π.pc code 17) (xorR32R32Effect (π.pc code 17) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (xorR32R32Effect (π.pc code 17) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 18) (subR32R32Effect (π.pc code 18) 2 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 6] []) (.reg (.gpr 3))) #v[57, 55]
    (.letOp (n := 70) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (subR32R32Effect (π.pc code 18) 2 3 6) (Reg.operands [.gpr 3, .gpr 6] [])) #v[57, 55]
    (.letOp (n := 71) (.out (π.pc code 19) (leaR32Effect (π.pc code 19) 3 0 (.base 6 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 72) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR32Effect (π.pc code 19) 3 0 (.base 6 (.d8 0xff))) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 73) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd0)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 20) 3 (.sib 4 none 0 (.d8 0xd0))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[69, 4]
    (.letOp (n := 74) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd4)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 21) 0 (.sib 4 none 0 (.d8 0xd4))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[71, 4]
    (.letOp (n := 75) (.out (π.pc code 22) (movR32R32Effect (π.pc code 22) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[69]
    (.letOp (n := 76) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR32R32Effect (π.pc code 22) 2 0 3) (Reg.operands [.gpr 3] [])) #v[69]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 75), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movsxdR64R32Effect (π.pc code 1) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movsxdR64R32Effect (π.pc code 1) 3 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((π.pc code 7) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 7) 6 (.sib 4 none 0 (.d8 0xc0))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 67]
    (.letOp (n := 70) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 8) 2 (.sib 4 none 0 (.d8 0xc8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 67]
    (.letOp (n := 71) (.out (π.pc code 9) (testR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 72) (.out (π.pc code 9) (testR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[57, 57]
    (.letOp (n := 73) (.out (π.pc code 9) (testR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[57, 57]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR32R32Effect (π.pc code 9) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.letOp (n := 75) (.pure (condOp 14)) #v[71, 72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 4, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 1, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) (.node (b27 π) .nil .nil)))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) (.node (b25 π) .nil .nil)) (.node
    (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node
    (b16 π) .nil .nil) (.node (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) .nil .nil) (.node
    (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) (.node
    (b26 π) .nil .nil)) (.node (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"matmul", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4026c0 : Nat := 0
noncomputable abbrev block_0x4026db : Nat := 1
noncomputable abbrev block_0x402701 : Nat := 2
noncomputable abbrev block_0x402705 : Nat := 3
noncomputable abbrev block_0x402717 : Nat := 4
noncomputable abbrev block_0x402722 : Nat := 5
noncomputable abbrev block_0x402760 : Nat := 6
noncomputable abbrev block_0x402780 : Nat := 7
noncomputable abbrev block_0x402790 : Nat := 8
noncomputable abbrev block_0x4027ab : Nat := 9
noncomputable abbrev block_0x4027c0 : Nat := 10
noncomputable abbrev block_0x4027ed : Nat := 11
noncomputable abbrev block_0x402813 : Nat := 12
noncomputable abbrev block_0x40284e : Nat := 13
noncomputable abbrev block_0x402862 : Nat := 14
noncomputable abbrev block_0x4028a1 : Nat := 15
noncomputable abbrev block_0x4028de : Nat := 16
noncomputable abbrev block_0x40291c : Nat := 17
noncomputable abbrev block_0x402948 : Nat := 18
noncomputable abbrev block_0x402973 : Nat := 19
noncomputable abbrev block_0x40299e : Nat := 20
noncomputable abbrev block_0x4029c5 : Nat := 21
noncomputable abbrev block_0x4029ec : Nat := 22
noncomputable abbrev block_0x402a11 : Nat := 23
noncomputable abbrev block_0x402a2e : Nat := 24
noncomputable abbrev block_0x402a36 : Nat := 25
noncomputable abbrev block_0x402a68 : Nat := 26
noncomputable abbrev block_0x402a8d : Nat := 27
noncomputable abbrev block_0x402a98 : Nat := 28

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 29 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 29 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.matmul
