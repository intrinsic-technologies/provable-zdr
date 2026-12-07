/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__intscan

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xEC, 0x18, 0x83, 0xFE,
    0x24, 0x0F, 0x87, 0xD2, 0x01, 0x00, 0x00, 0x48, 0x89, 0xFB, 0x41, 0x89, 0xF6, 0x89, 0xD5, 0x49,
    0x89, 0xCC, 0x83, 0xFE, 0x01, 0x0F, 0x84, 0xBE, 0x01, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F,
    0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x92, 0x00, 0x00,
    0x00, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x8D, 0x50, 0xF7, 0x83,
    0xFA, 0x04, 0x76, 0xDC, 0x83, 0xF8, 0x20, 0x74, 0xD7, 0x8D, 0x50, 0xD5, 0x45, 0x31, 0xED, 0x83,
    0xE2, 0xFD, 0x75, 0x25, 0x45, 0x31, 0xED, 0x83, 0xF8, 0x2D, 0x48, 0x8B, 0x43, 0x08, 0x41, 0x0F,
    0x94, 0xC5, 0x41, 0xF7, 0xDD, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x6E, 0x48, 0x8D,
    0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x41, 0xF7, 0xC6, 0xEF, 0xFF, 0xFF, 0xFF,
    0x0F, 0x85, 0x5F, 0x01, 0x00, 0x00, 0x83, 0xF8, 0x30, 0x74, 0x5B, 0x48, 0x63, 0xD0, 0x4C, 0x8D,
    0x3D, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x34, 0x17, 0x45, 0x85, 0xF6, 0x0F, 0x84, 0x03,
    0x01, 0x00, 0x00, 0x40, 0x80, 0xFE, 0x0F, 0x0F, 0x87, 0x03, 0x01, 0x00, 0x00, 0xB9, 0x04, 0x00,
    0x00, 0x00, 0x41, 0xBE, 0x10, 0x00, 0x00, 0x00, 0x40, 0x0F, 0xB6, 0xFE, 0x31, 0xED, 0xE9, 0x53,
    0x02, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8D, 0x50, 0xF7, 0x83, 0xFA,
    0x04, 0x0F, 0x87, 0x6D, 0xFF, 0xFF, 0xFF, 0xE9, 0x44, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0xEB, 0x93, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00,
    0x00, 0x74, 0x39, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x89, 0xC2,
    0x83, 0xCA, 0x20, 0x83, 0xFA, 0x78, 0x74, 0x2E, 0x48, 0x98, 0x4C, 0x8D, 0x3D, 0x00, 0x00, 0x00,
    0x00, 0x41, 0x0F, 0xB6, 0x34, 0x07, 0x45, 0x85, 0xF6, 0x75, 0x92, 0xB9, 0x03, 0x00, 0x00, 0x00,
    0x41, 0xBE, 0x08, 0x00, 0x00, 0x00, 0x40, 0x0F, 0xB6, 0xFE, 0xEB, 0x90, 0x48, 0x89, 0xDF, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0xEB, 0xC8, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00,
    0x00, 0x74, 0x3F, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x48, 0x98,
    0x4C, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x34, 0x07, 0x40, 0x80, 0xFE, 0x0F,
    0x0F, 0x86, 0x47, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x1C,
    0x48, 0x8B, 0x43, 0x08, 0x85, 0xED, 0x74, 0x1A, 0x48, 0x83, 0xE8, 0x02, 0x48, 0x89, 0x43, 0x08,
    0xEB, 0x52, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xC2, 0x85, 0xED, 0x75, 0x44,
    0xEB, 0x08, 0x48, 0x83, 0xE8, 0x01, 0x48, 0x89, 0x43, 0x08, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0xEB, 0x2E, 0x40, 0x80, 0xFE, 0x09, 0x0F, 0x86, 0x83, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x31,
    0xF6, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00,
    0x16, 0x00, 0x00, 0x00, 0x31, 0xC0, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D,
    0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x48, 0x63, 0xD0, 0x4C, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x41,
    0x0F, 0xB6, 0x3C, 0x17, 0x48, 0x89, 0xFE, 0x44, 0x39, 0xF7, 0x73, 0xB4, 0x41, 0x83, 0xFE, 0x0A,
    0x74, 0x65, 0x41, 0x8D, 0x46, 0xFF, 0x31, 0xED, 0x44, 0x85, 0xF0, 0x0F, 0x85, 0xA5, 0x01, 0x00,
    0x00, 0x41, 0x6B, 0xC6, 0x17, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0xC1, 0xE8, 0x05, 0x83,
    0xE0, 0x07, 0x0F, 0xBE, 0x0C, 0x02, 0xE9, 0x91, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x8D, 0x50, 0xD0, 0x83, 0xFA, 0x09, 0x77, 0x31, 0x41, 0x81, 0xFE, 0x98, 0x99,
    0x99, 0x19, 0x77, 0x28, 0x43, 0x8D, 0x14, 0xB6, 0x44, 0x8D, 0x74, 0x50, 0xD0, 0x48, 0x8B, 0x43,
    0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xD1, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89,
    0x53, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xCC, 0x45, 0x31, 0xF6, 0xEB, 0xC7, 0x44, 0x89, 0xF5, 0x49,
    0xBE, 0x99, 0x99, 0x99, 0x99, 0x99, 0x99, 0x99, 0x19, 0xEB, 0x0B, 0x48, 0x89, 0xDF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x8D, 0x50, 0xD0, 0x83, 0xFA, 0x09, 0x77, 0x48, 0x49, 0x39, 0xEE, 0x72, 0x2D,
    0x48, 0x8D, 0x4C, 0xAD, 0x00, 0x48, 0x63, 0xD2, 0x48, 0x01, 0xC9, 0x48, 0x01, 0xCA, 0x72, 0x22,
    0x48, 0x8B, 0x43, 0x08, 0x48, 0x89, 0xD5, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xCB,
    0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xC6, 0x83, 0xFA, 0x09,
    0x77, 0x11, 0x48, 0x98, 0x41, 0x0F, 0xB6, 0x34, 0x07, 0x40, 0x80, 0xFE, 0x09, 0x0F, 0x86, 0x92,
    0x01, 0x00, 0x00, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x48, 0x83, 0x6B,
    0x08, 0x01, 0x4C, 0x39, 0xE5, 0x0F, 0x83, 0xDD, 0x01, 0x00, 0x00, 0x4D, 0x63, 0xED, 0x48, 0x89,
    0xE8, 0x4C, 0x31, 0xE8, 0x4C, 0x29, 0xE8, 0xE9, 0xDA, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0x89,
    0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x4C, 0x24, 0x08, 0x48, 0x98, 0x41, 0x0F,
    0xB6, 0x3C, 0x07, 0x48, 0x89, 0xFE, 0x44, 0x39, 0xF7, 0x73, 0x26, 0x81, 0xFD, 0xFF, 0xFF, 0xFF,
    0x07, 0x77, 0x1E, 0xD3, 0xE5, 0x48, 0x8B, 0x43, 0x08, 0x09, 0xFD, 0x48, 0x3B, 0x83, 0xB8, 0x00,
    0x00, 0x00, 0x74, 0xC8, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0xEB,
    0xCB, 0x48, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB, 0x22, 0x48, 0x89, 0xDF, 0x89, 0x4C, 0x24,
    0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x4C, 0x24, 0x08, 0x48, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF,
    0xFF, 0x48, 0x98, 0x41, 0x0F, 0xB6, 0x34, 0x07, 0x40, 0x0F, 0xB6, 0xFE, 0x44, 0x39, 0xF7, 0x0F,
    0x83, 0x5E, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xD0, 0x48, 0xD3, 0xE8, 0x48, 0x39, 0xE8, 0x0F, 0x82,
    0xC2, 0x00, 0x00, 0x00, 0x48, 0xD3, 0xE5, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x09, 0xF5, 0x48, 0x3B,
    0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xB3, 0x48, 0x8D, 0x70, 0x01, 0x48, 0x89, 0x73, 0x08, 0x0F,
    0xB6, 0x00, 0xEB, 0xBD, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x98, 0x41, 0x0F,
    0xB6, 0x3C, 0x07, 0x48, 0x89, 0xFE, 0x44, 0x39, 0xF7, 0x73, 0x28, 0x81, 0xFD, 0xC6, 0x71, 0x1C,
    0x07, 0x77, 0x20, 0x41, 0x0F, 0xAF, 0xEE, 0x48, 0x8B, 0x43, 0x08, 0x01, 0xFD, 0x48, 0x3B, 0x83,
    0xB8, 0x00, 0x00, 0x00, 0x74, 0xCE, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6]

noncomputable def bytes1 : List UInt8 :=
  [0x00, 0xEB, 0xC9, 0x44, 0x89, 0xF1, 0xEB, 0x1C, 0x48, 0x89, 0xDF, 0x48, 0x89, 0x4C, 0x24, 0x08,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x08, 0x48, 0x98, 0x41, 0x0F, 0xB6, 0x3C,
    0x07, 0x48, 0x89, 0xFE, 0x44, 0x39, 0xF7, 0x0F, 0x83, 0xC6, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xE8,
    0x48, 0xF7, 0xE1, 0x70, 0x31, 0x48, 0x01, 0xC6, 0x72, 0x2C, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x89,
    0xF5, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xBE, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89,
    0x53, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xC3, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x98, 0x41, 0x0F, 0xB6, 0x3C, 0x07, 0x44, 0x39, 0xF7, 0x73, 0x26, 0x48, 0x8B, 0x43, 0x08, 0x48,
    0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xDF, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08,
    0x0F, 0xB6, 0x00, 0xEB, 0xDA, 0x41, 0xBE, 0x0A, 0x00, 0x00, 0x00, 0x40, 0x0F, 0xB6, 0xFE, 0xEB,
    0xD5, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x22, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x93, 0xC0,
    0x00, 0x00, 0x00, 0x41, 0xF6, 0xC4, 0x01, 0x74, 0x25, 0x4C, 0x89, 0xE0, 0x48, 0x85, 0xD2, 0x0F,
    0x88, 0x41, 0xFD, 0xFF, 0xFF, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x45, 0x31, 0xED, 0x4D, 0x63, 0xED,
    0x4C, 0x89, 0xE0, 0x4C, 0x31, 0xE8, 0x4C, 0x29, 0xE8, 0xE9, 0x28, 0xFD, 0xFF, 0xFF, 0x48, 0x85,
    0xD2, 0x78, 0x05, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x45, 0x85, 0xED, 0x74, 0x33, 0x4C, 0x89, 0xE0,
    0x48, 0xF7, 0xD8, 0xE9, 0x0E, 0xFD, 0xFF, 0xFF, 0x41, 0xF6, 0xC4, 0x01, 0x74, 0x18, 0x49, 0x39,
    0xEC, 0x73, 0x33, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x22, 0x00, 0x00, 0x00, 0x4C, 0x89,
    0xE0, 0xE9, 0xF0, 0xFC, 0xFF, 0xFF, 0x45, 0x85, 0xED, 0x75, 0x15, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0xC7, 0x00, 0x22, 0x00, 0x00, 0x00, 0x49, 0x8D, 0x44, 0x24, 0xFF, 0xE9, 0xD6, 0xFC, 0xFF, 0xFF,
    0x41, 0x83, 0xCD, 0xFF, 0xEB, 0xC8, 0x49, 0x89, 0xEC, 0xEB, 0x92]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1].flatten
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 1), (0x9, 1), (0xa, 4), (0xe, 3),
    (0x11, 6), (0x17, 3), (0x1a, 3), (0x1d, 2), (0x1f, 3), (0x22, 3), (0x25, 6), (0x2b, 11),
    (0x36, 10), (0x40, 4), (0x44, 7), (0x4b, 6), (0x51, 4), (0x55, 4), (0x59, 3), (0x5c, 3),
    (0x5f, 3), (0x62, 2), (0x64, 3), (0x67, 2), (0x69, 3), (0x6c, 3), (0x6f, 3), (0x72, 2),
    (0x74, 3), (0x77, 3), (0x7a, 4), (0x7e, 4), (0x82, 3), (0x85, 7), (0x8c, 2), (0x8e, 4),
    (0x92, 4), (0x96, 3), (0x99, 7), (0xa0, 6), (0xa6, 3), (0xa9, 2), (0xab, 3), (0xae, 7),
    (0xb5, 5), (0xba, 3), (0xbd, 6), (0xc3, 4), (0xc7, 6), (0xcd, 5), (0xd2, 6), (0xd8, 4),
    (0xdc, 2), (0xde, 5), (0xe3, 3), (0xe6, 5), (0xeb, 3), (0xee, 3), (0xf1, 6), (0xf7, 5),
    (0xfc, 3), (0xff, 5), (0x104, 2), (0x106, 4), (0x10a, 7), (0x111, 2), (0x113, 4), (0x117, 4),
    (0x11b, 3), (0x11e, 2), (0x120, 3), (0x123, 3), (0x126, 2), (0x128, 2), (0x12a, 7), (0x131, 5),
    (0x136, 3), (0x139, 2), (0x13b, 5), (0x140, 6), (0x146, 4), (0x14a, 2), (0x14c, 3), (0x14f, 5),
    (0x154, 2), (0x156, 4), (0x15a, 7), (0x161, 2), (0x163, 4), (0x167, 4), (0x16b, 3), (0x16e, 2),
    (0x170, 7), (0x177, 5), (0x17c, 4), (0x180, 6), (0x186, 8), (0x18e, 2), (0x190, 4), (0x194, 2),
    (0x196, 2), (0x198, 4), (0x19c, 4), (0x1a0, 2), (0x1a2, 3), (0x1a5, 5), (0x1aa, 2), (0x1ac, 2),
    (0x1ae, 2), (0x1b0, 2), (0x1b2, 4), (0x1b6, 4), (0x1ba, 2), (0x1bc, 3), (0x1bf, 5), (0x1c4, 2),
    (0x1c6, 4), (0x1ca, 6), (0x1d0, 8), (0x1d8, 2), (0x1da, 5), (0x1df, 2), (0x1e1, 3), (0x1e4, 5),
    (0x1e9, 5), (0x1ee, 6), (0x1f4, 2), (0x1f6, 4), (0x1fa, 1), (0x1fb, 1), (0x1fc, 2), (0x1fe, 2),
    (0x200, 2), (0x202, 2), (0x204, 1), (0x205, 3), (0x208, 7), (0x20f, 5), (0x214, 3), (0x217, 3),
    (0x21a, 2), (0x21c, 4), (0x220, 2), (0x222, 4), (0x226, 2), (0x228, 3), (0x22b, 6), (0x231, 4),
    (0x235, 7), (0x23c, 3), (0x23f, 3), (0x242, 4), (0x246, 5), (0x24b, 3), (0x24e, 5), (0x253, 3),
    (0x256, 3), (0x259, 2), (0x25b, 7), (0x262, 2), (0x264, 4), (0x268, 5), (0x26d, 4), (0x271, 7),
    (0x278, 2), (0x27a, 4), (0x27e, 4), (0x282, 3), (0x285, 2), (0x287, 3), (0x28a, 2), (0x28c, 3),
    (0x28f, 10), (0x299, 2), (0x29b, 3), (0x29e, 5), (0x2a3, 3), (0x2a6, 3), (0x2a9, 2), (0x2ab, 3),
    (0x2ae, 2), (0x2b0, 5), (0x2b5, 3), (0x2b8, 3), (0x2bb, 3), (0x2be, 2), (0x2c0, 4), (0x2c4, 3),
    (0x2c7, 7), (0x2ce, 2), (0x2d0, 4), (0x2d4, 4), (0x2d8, 3), (0x2db, 2), (0x2dd, 3), (0x2e0, 2),
    (0x2e2, 2), (0x2e4, 5), (0x2e9, 4), (0x2ed, 6), (0x2f3, 8), (0x2fb, 2), (0x2fd, 5), (0x302, 3),
    (0x305, 6), (0x30b, 3), (0x30e, 3), (0x311, 3), (0x314, 3), (0x317, 5), (0x31c, 3), (0x31f, 4),
    (0x323, 5), (0x328, 4), (0x32c, 2), (0x32e, 5), (0x333, 3), (0x336, 3), (0x339, 2), (0x33b, 6),
    (0x341, 2), (0x343, 2), (0x345, 4), (0x349, 2), (0x34b, 7), (0x352, 2), (0x354, 4), (0x358, 4),
    (0x35c, 3), (0x35f, 2), (0x361, 7), (0x368, 2), (0x36a, 3), (0x36d, 4), (0x371, 5), (0x376, 4),
    (0x37a, 7), (0x381, 2), (0x383, 5), (0x388, 4), (0x38c, 3), (0x38f, 6), (0x395, 3), (0x398, 3),
    (0x39b, 3), (0x39e, 6), (0x3a4, 3), (0x3a7, 4), (0x3ab, 3), (0x3ae, 7), (0x3b5, 2), (0x3b7, 4),
    (0x3bb, 4), (0x3bf, 3), (0x3c2, 2), (0x3c4, 3), (0x3c7, 5), (0x3cc, 2), (0x3ce, 5), (0x3d3, 3),
    (0x3d6, 3), (0x3d9, 2), (0x3db, 6), (0x3e1, 2), (0x3e3, 4), (0x3e7, 4), (0x3eb, 2), (0x3ed, 7),
    (0x3f4, 2), (0x3f6, 4), (0x3fa, 4), (0x3fe, 3), (0x401, 2), (0x403, 3), (0x406, 2), (0x408, 3),
    (0x40b, 5), (0x410, 5), (0x415, 5), (0x41a, 2), (0x41c, 5), (0x421, 3), (0x424, 3), (0x427, 6),
    (0x42d, 3), (0x430, 3), (0x433, 2), (0x435, 3), (0x438, 2), (0x43a, 4), (0x43e, 3), (0x441, 7),
    (0x448, 2), (0x44a, 4), (0x44e, 4), (0x452, 3), (0x455, 2), (0x457, 3), (0x45a, 5), (0x45f, 2),
    (0x461, 5), (0x466, 3), (0x469, 2), (0x46b, 4), (0x46f, 7), (0x476, 2), (0x478, 4), (0x47c, 4),
    (0x480, 3), (0x483, 2), (0x485, 6), (0x48b, 4), (0x48f, 2), (0x491, 5), (0x496, 6), (0x49c, 7),
    (0x4a3, 4), (0x4a7, 2), (0x4a9, 3), (0x4ac, 3), (0x4af, 6), (0x4b5, 5), (0x4ba, 3), (0x4bd, 3),
    (0x4c0, 3), (0x4c3, 3), (0x4c6, 3), (0x4c9, 5), (0x4ce, 3), (0x4d1, 2), (0x4d3, 5), (0x4d8, 3),
    (0x4db, 2), (0x4dd, 3), (0x4e0, 3), (0x4e3, 5), (0x4e8, 4), (0x4ec, 2), (0x4ee, 3), (0x4f1, 2),
    (0x4f3, 5), (0x4f8, 6), (0x4fe, 3), (0x501, 5), (0x506, 3), (0x509, 2), (0x50b, 5), (0x510, 6),
    (0x516, 5), (0x51b, 5), (0x520, 4), (0x524, 2), (0x526, 3), (0x529, 2)]
  relocs := [⟨0xb1, .pc32, "table", (-3)⟩, ⟨0xe7, .plt32, "__shgetc", (-4)⟩,
    ⟨0x100, .plt32, "__shgetc", (-4)⟩, ⟨0x12d, .pc32, "table", (-3)⟩,
    ⟨0x150, .plt32, "__shgetc", (-4)⟩, ⟨0x173, .pc32, "table", (-3)⟩,
    ⟨0x1a6, .plt32, "__shgetc", (-4)⟩, ⟨0x1c0, .plt32, "__shlim", (-4)⟩,
    ⟨0x1e5, .plt32, "__shlim", (-4)⟩, ⟨0x1ea, .plt32, "__errno_location", (-4)⟩,
    ⟨0x20b, .pc32, "table", (-3)⟩, ⟨0x238, .pc32, ".rodata", 6484⟩,
    ⟨0x24f, .plt32, "__shgetc", (-4)⟩, ⟨0x29f, .plt32, "__shgetc", (-4)⟩,
    ⟨0x324, .plt32, "__shgetc", (-4)⟩, ⟨0x372, .plt32, "__shgetc", (-4)⟩,
    ⟨0x3c8, .plt32, "__shgetc", (-4)⟩, ⟨0x411, .plt32, "__shgetc", (-4)⟩,
    ⟨0x45b, .plt32, "__shgetc", (-4)⟩, ⟨0x492, .plt32, "__errno_location", (-4)⟩,
    ⟨0x4f4, .plt32, "__errno_location", (-4)⟩, ⟨0x50c, .plt32, "__errno_location", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xe (.node 0x2b (.node 0x72 (.node 0xf7
    (.node 0x1e4 (.node 0x3b7 .nil .nil) .nil) (.node 0x2c4 (.node 0x49c .nil .nil) .nil))
    (.node 0x16e (.node 0x253 (.node 0x427 .nil .nil) .nil) (.node 0x33b
    (.node 0x510 .nil .nil) .nil))) (.node 0xae (.node 0x131 (.node 0x217
    (.node 0x3ed .nil .nil) .nil) (.node 0x302 (.node 0x4d8 .nil .nil) .nil)) (.node 0x1ac
    (.node 0x28c (.node 0x45f .nil .nil) .nil) (.node 0x376 .nil .nil)))) (.node 0x5c (.node 0x8e
    (.node 0x117 (.node 0x1fe (.node 0x3d3 .nil .nil) .nil) (.node 0x2e0
    (.node 0x4bd .nil .nil) .nil)) (.node 0x194 (.node 0x271 (.node 0x441 .nil .nil) .nil)
    (.node 0x358 .nil .nil))) (.node 0xd8 (.node 0x14f (.node 0x231 (.node 0x408 .nil .nil) .nil)
    (.node 0x31f (.node 0x4f1 .nil .nil) .nil)) (.node 0x1c4 (.node 0x2ab
    (.node 0x47c .nil .nil) .nil) (.node 0x398 .nil .nil))))) (.node 0x1d (.node 0x4b (.node 0x7e
    (.node 0x106 (.node 0x1f6 (.node 0x3c4 .nil .nil) .nil) (.node 0x2d4
    (.node 0x4ac .nil .nil) .nil)) (.node 0x180 (.node 0x262 (.node 0x435 .nil .nil) .nil)
    (.node 0x349 (.node 0x524 .nil .nil) .nil))) (.node 0xc3 (.node 0x140 (.node 0x222
    (.node 0x3fe .nil .nil) .nil) (.node 0x311 (.node 0x4e3 .nil .nil) .nil)) (.node 0x1b6
    (.node 0x29e (.node 0x46b .nil .nil) .nil) (.node 0x388 .nil .nil)))) (.node 0x67 (.node 0xa0
    (.node 0x123 (.node 0x205 (.node 0x3e1 .nil .nil) .nil) (.node 0x2ed
    (.node 0x4c9 .nil .nil) .nil)) (.node 0x1a0 (.node 0x282 (.node 0x452 .nil .nil) .nil)
    (.node 0x368 .nil .nil))) (.node 0xe6 (.node 0x161 (.node 0x242 (.node 0x41a .nil .nil) .nil)
    (.node 0x32e (.node 0x501 .nil .nil) .nil)) (.node 0x1d8 (.node 0x2b8
    (.node 0x48b .nil .nil) .nil) (.node 0x3a7 .nil .nil)))))) (.node 0x9 (.node 0x17 (.node 0x40
    (.node 0x77 (.node 0xff (.node 0x1ee (.node 0x3bf .nil .nil) .nil) (.node 0x2ce
    (.node 0x4a7 .nil .nil) .nil)) (.node 0x177 (.node 0x259 (.node 0x430 .nil .nil) .nil)
    (.node 0x343 (.node 0x51b .nil .nil) .nil))) (.node 0xba (.node 0x139 (.node 0x21c
    (.node 0x3f6 .nil .nil) .nil) (.node 0x30b (.node 0x4dd .nil .nil) .nil)) (.node 0x1b0
    (.node 0x299 (.node 0x466 .nil .nil) .nil) (.node 0x381 .nil .nil)))) (.node 0x62 (.node 0x96
    (.node 0x11e (.node 0x202 (.node 0x3d9 .nil .nil) .nil) (.node 0x2e4
    (.node 0x4c3 .nil .nil) .nil)) (.node 0x198 (.node 0x27a (.node 0x44a .nil .nil) .nil)
    (.node 0x35f .nil .nil))) (.node 0xde (.node 0x156 (.node 0x23c (.node 0x410 .nil .nil) .nil)
    (.node 0x328 (.node 0x4f8 .nil .nil) .nil)) (.node 0x1ca (.node 0x2b0
    (.node 0x483 .nil .nil) .nil) (.node 0x39e .nil .nil))))) (.node 0x22 (.node 0x55 (.node 0x85
    (.node 0x111 (.node 0x1fb (.node 0x3cc .nil .nil) .nil) (.node 0x2db
    (.node 0x4b5 .nil .nil) .nil)) (.node 0x18e (.node 0x268 (.node 0x43a .nil .nil) .nil)
    (.node 0x352 (.node 0x529 .nil .nil) .nil))) (.node 0xcd (.node 0x14a (.node 0x228
    (.node 0x403 .nil .nil) .nil) (.node 0x317 (.node 0x4ec .nil .nil) .nil)) (.node 0x1bc
    (.node 0x2a6 (.node 0x476 .nil .nil) .nil) (.node 0x38f .nil .nil)))) (.node 0x6c (.node 0xa9
    (.node 0x128 (.node 0x20f (.node 0x3e7 .nil .nil) .nil) (.node 0x2fb
    (.node 0x4d1 .nil .nil) .nil)) (.node 0x1a5 (.node 0x287 (.node 0x457 .nil .nil) .nil)
    (.node 0x36d .nil .nil))) (.node 0xee (.node 0x167 (.node 0x24b (.node 0x421 .nil .nil) .nil)
    (.node 0x336 (.node 0x509 .nil .nil) .nil)) (.node 0x1df (.node 0x2be
    (.node 0x491 .nil .nil) .nil) (.node 0x3ae .nil .nil))))))) (.node 0x4 (.node 0x8 (.node 0x11
    (.node 0x36 (.node 0x74 (.node 0xfc (.node 0x1e9 (.node 0x3bb .nil .nil) .nil) (.node 0x2c7
    (.node 0x4a3 .nil .nil) .nil)) (.node 0x170 (.node 0x256 (.node 0x42d .nil .nil) .nil)
    (.node 0x341 (.node 0x516 .nil .nil) .nil))) (.node 0xb5 (.node 0x136 (.node 0x21a
    (.node 0x3f4 .nil .nil) .nil) (.node 0x305 (.node 0x4db .nil .nil) .nil)) (.node 0x1ae
    (.node 0x28f (.node 0x461 .nil .nil) .nil) (.node 0x37a .nil .nil)))) (.node 0x5f (.node 0x92
    (.node 0x11b (.node 0x200 (.node 0x3d6 .nil .nil) .nil) (.node 0x2e2
    (.node 0x4c0 .nil .nil) .nil)) (.node 0x196 (.node 0x278 (.node 0x448 .nil .nil) .nil)
    (.node 0x35c .nil .nil))) (.node 0xdc (.node 0x154 (.node 0x235 (.node 0x40b .nil .nil) .nil)
    (.node 0x323 (.node 0x4f3 .nil .nil) .nil)) (.node 0x1c6 (.node 0x2ae
    (.node 0x480 .nil .nil) .nil) (.node 0x39b .nil .nil))))) (.node 0x1f (.node 0x51 (.node 0x82
    (.node 0x10a (.node 0x1fa (.node 0x3c7 .nil .nil) .nil) (.node 0x2d8
    (.node 0x4af .nil .nil) .nil)) (.node 0x186 (.node 0x264 (.node 0x438 .nil .nil) .nil)
    (.node 0x34b (.node 0x526 .nil .nil) .nil))) (.node 0xc7 (.node 0x146 (.node 0x226
    (.node 0x401 .nil .nil) .nil) (.node 0x314 (.node 0x4e8 .nil .nil) .nil)) (.node 0x1ba
    (.node 0x2a3 (.node 0x46f .nil .nil) .nil) (.node 0x38c .nil .nil)))) (.node 0x69 (.node 0xa6
    (.node 0x126 (.node 0x208 (.node 0x3e3 .nil .nil) .nil) (.node 0x2f3
    (.node 0x4ce .nil .nil) .nil)) (.node 0x1a2 (.node 0x285 (.node 0x455 .nil .nil) .nil)
    (.node 0x36a .nil .nil))) (.node 0xeb (.node 0x163 (.node 0x246 (.node 0x41c .nil .nil) .nil)
    (.node 0x333 (.node 0x506 .nil .nil) .nil)) (.node 0x1da (.node 0x2bb
    (.node 0x48f .nil .nil) .nil) (.node 0x3ab .nil .nil)))))) (.node 0xa (.node 0x1a (.node 0x44
    (.node 0x7a (.node 0x104 (.node 0x1f4 (.node 0x3c2 .nil .nil) .nil) (.node 0x2d0
    (.node 0x4a9 .nil .nil) .nil)) (.node 0x17c (.node 0x25b (.node 0x433 .nil .nil) .nil)
    (.node 0x345 (.node 0x520 .nil .nil) .nil))) (.node 0xbd (.node 0x13b (.node 0x220
    (.node 0x3fa .nil .nil) .nil) (.node 0x30e (.node 0x4e0 .nil .nil) .nil)) (.node 0x1b2
    (.node 0x29b (.node 0x469 .nil .nil) .nil) (.node 0x383 .nil .nil)))) (.node 0x64 (.node 0x99
    (.node 0x120 (.node 0x204 (.node 0x3db .nil .nil) .nil) (.node 0x2e9
    (.node 0x4c6 .nil .nil) .nil)) (.node 0x19c (.node 0x27e (.node 0x44e .nil .nil) .nil)
    (.node 0x361 .nil .nil))) (.node 0xe3 (.node 0x15a (.node 0x23f (.node 0x415 .nil .nil) .nil)
    (.node 0x32c (.node 0x4fe .nil .nil) .nil)) (.node 0x1d0 (.node 0x2b5
    (.node 0x485 .nil .nil) .nil) (.node 0x3a4 .nil .nil))))) (.node 0x25 (.node 0x59 (.node 0x8c
    (.node 0x113 (.node 0x1fc (.node 0x3ce .nil .nil) .nil) (.node 0x2dd
    (.node 0x4ba .nil .nil) .nil)) (.node 0x190 (.node 0x26d (.node 0x43e .nil .nil) .nil)
    (.node 0x354 .nil .nil))) (.node 0xd2 (.node 0x14c (.node 0x22b (.node 0x406 .nil .nil) .nil)
    (.node 0x31c (.node 0x4ee .nil .nil) .nil)) (.node 0x1bf (.node 0x2a9
    (.node 0x478 .nil .nil) .nil) (.node 0x395 .nil .nil)))) (.node 0x6f (.node 0xab (.node 0x12a
    (.node 0x214 (.node 0x3eb .nil .nil) .nil) (.node 0x2fd (.node 0x4d3 .nil .nil) .nil))
    (.node 0x1aa (.node 0x28a (.node 0x45a .nil .nil) .nil) (.node 0x371 .nil .nil))) (.node 0xf1
    (.node 0x16b (.node 0x24e (.node 0x424 .nil .nil) .nil) (.node 0x339
    (.node 0x50b .nil .nil) .nil)) (.node 0x1e1 (.node 0x2c0 (.node 0x496 .nil .nil) .nil)
    (.node 0x3b5 .nil .nil))))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x11 (.node 0x20 (.node 0x3a (.node 0x66
    (.node 0xb9 .nil .nil) (.node 0x11a .nil .nil)) (.node 0x83 (.node 0xea .nil .nil)
    (.node 0x145 .nil .nil))) (.node 0x4d (.node 0x77 (.node 0xd1 .nil .nil)
    (.node 0x12f .nil .nil)) (.node 0xa4 (.node 0x103 .nil .nil) (.node 0x158 .nil .nil))))
    (.node 0x2e (.node 0x42 (.node 0x6f (.node 0xc8 .nil .nil) (.node 0x123 .nil .nil))
    (.node 0x97 (.node 0xf4 .nil .nil) (.node 0x14f .nil .nil))) (.node 0x59 (.node 0x7d
    (.node 0xdd .nil .nil) (.node 0x13a .nil .nil)) (.node 0xb2 (.node 0x10c .nil .nil)
    (.node 0x15f .nil .nil))))) (.node 0x1a (.node 0x2a (.node 0x3f (.node 0x6c
    (.node 0xc2 .nil .nil) (.node 0x11e .nil .nil)) (.node 0x91 (.node 0xef .nil .nil)
    (.node 0x14c .nil .nil))) (.node 0x56 (.node 0x7a (.node 0xd9 .nil .nil)
    (.node 0x133 .nil .nil)) (.node 0xad (.node 0x108 .nil .nil) (.node 0x15c .nil .nil))))
    (.node 0x35 (.node 0x46 (.node 0x72 (.node 0xce .nil .nil) (.node 0x129 .nil .nil))
    (.node 0x9f (.node 0xfa .nil .nil) (.node 0x154 .nil .nil))) (.node 0x5f (.node 0x81
    (.node 0xe1 .nil .nil) (.node 0x13e .nil .nil)) (.node 0xb5 (.node 0x115 .nil .nil)
    (.node 0x164 .nil .nil)))))) (.node 0xf (.node 0x14 (.node 0x27 (.node 0x3c (.node 0x69
    (.node 0xbe .nil .nil) (.node 0x11b .nil .nil)) (.node 0x8b (.node 0xec .nil .nil)
    (.node 0x147 .nil .nil))) (.node 0x52 (.node 0x78 (.node 0xd6 .nil .nil)
    (.node 0x131 .nil .nil)) (.node 0xa9 (.node 0x105 .nil .nil) (.node 0x159 .nil .nil))))
    (.node 0x33 (.node 0x43 (.node 0x71 (.node 0xcc .nil .nil) (.node 0x125 .nil .nil))
    (.node 0x9d (.node 0xf6 .nil .nil) (.node 0x151 .nil .nil))) (.node 0x5c (.node 0x80
    (.node 0xdf .nil .nil) (.node 0x13d .nil .nil)) (.node 0xb4 (.node 0x111 .nil .nil)
    (.node 0x162 .nil .nil))))) (.node 0x1c (.node 0x2c (.node 0x40 (.node 0x6e
    (.node 0xc6 .nil .nil) (.node 0x120 .nil .nil)) (.node 0x93 (.node 0xf1 .nil .nil)
    (.node 0x14e .nil .nil))) (.node 0x58 (.node 0x7c (.node 0xda .nil .nil)
    (.node 0x136 .nil .nil)) (.node 0xaf (.node 0x10a .nil .nil) (.node 0x15e .nil .nil))))
    (.node 0x38 (.node 0x49 (.node 0x74 (.node 0xcf .nil .nil) (.node 0x12d .nil .nil))
    (.node 0xa2 (.node 0xff .nil .nil) (.node 0x156 .nil .nil))) (.node 0x64 (.node 0x82
    (.node 0xe6 .nil .nil) (.node 0x142 .nil .nil)) (.node 0xb7 (.node 0x117 .nil .nil) .nil))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [2, 2, 2, 2, 2, 1] (.node [2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 3] (.node [2, 2, 1] (.node [2, 2, 2, 3, 1] .nil .nil)
    (.node [2] .nil .nil)) (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [2, 0] .nil .nil)
    (.node [1, 2] .nil .nil))) (.node [2, 2, 2, 2, 1] (.node [0] (.node [2, 2, 2, 2, 0] .nil .nil)
    (.node [2, 2] .nil .nil)) (.node [2, 2, 2, 2, 1] (.node [2, 3] .nil .nil)
    (.node [3] .nil .nil)))) (.node [2, 2, 2, 2, 1] (.node [0] (.node [2, 1]
    (.node [2, 2, 3, 1] .nil .nil) (.node [3, 1] .nil .nil)) (.node [2, 2, 2, 2, 2, 0]
    (.node [2, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 2, 1] (.node [2, 2, 3]
    (.node [2, 1] .nil .nil) (.node [2, 2, 0] .nil .nil)) (.node [2, 3]
    (.node [2, 2, 2, 2, 1] .nil .nil) (.node [1, 2, 0] .nil .nil))))) (.node [2, 1] (.node [2, 1]
    (.node [0] (.node [2, 3] (.node [2, 1, 2, 0] .nil .nil) (.node [2, 1] .nil .nil))
    (.node [2, 1] (.node [2, 2] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 3] (.node [2, 1]
    (.node [2] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 0] (.node [2, 1] .nil .nil)
    (.node [2, 1] .nil .nil)))) (.node [2, 2, 2] (.node [2, 1, 2] (.node [2, 1]
    (.node [1] .nil .nil) (.node [2, 1, 2, 0] .nil .nil)) (.node [2, 3, 1]
    (.node [2, 2, 2, 2, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 2, 2, 3, 1] (.node [1]
    (.node [2, 2, 2, 2, 1] .nil .nil) (.node [1, 2, 2, 1] .nil .nil)) (.node [3, 1]
    (.node [2, 0] .nil .nil) (.node [2, 0] .nil .nil)))))) (.node [1, 1] (.node [2, 1, 2, 2, 3, 1]
    (.node [2, 1, 2] (.node [2, 3, 1] (.node [2, 1, 0] (.node [2, 2, 2, 1] .nil .nil)
    (.node [2, 2, 2] .nil .nil)) (.node [2, 2, 2, 2, 2, 1] (.node [2, 1, 3] .nil .nil)
    (.node [2, 2, 2, 2, 0] .nil .nil))) (.node [2, 2, 2, 0] (.node [3, 1]
    (.node [2, 1, 3] .nil .nil) (.node [2, 1] .nil .nil)) (.node [2, 1, 2, 0]
    (.node [2, 2, 2] .nil .nil) (.node [1, 2, 0] .nil .nil)))) (.node [3, 1] (.node [2, 2, 1]
    (.node [0] (.node [2, 1] .nil .nil) (.node [2, 2, 2, 1] .nil .nil)) (.node [2, 3]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 0] .nil .nil))) (.node [2, 1, 2] (.node [3]
    (.node [3, 1] .nil .nil) (.node [3] .nil .nil)) (.node [2] (.node [2, 1, 2, 0] .nil .nil)
    (.node [2, 0] .nil .nil))))) (.node [2, 2, 3, 1] (.node [2, 1] (.node [2, 3] (.node [0]
    (.node [3, 1] .nil .nil) (.node [2, 4, 1] .nil .nil)) (.node [2, 2, 2, 1]
    (.node [2, 2, 2] .nil .nil) (.node [1] .nil .nil))) (.node [0] (.node [1]
    (.node [2, 2, 2] .nil .nil) (.node [2, 1, 2, 0] .nil .nil)) (.node [2, 2, 0]
    (.node [3, 1] .nil .nil) (.node [3] .nil .nil)))) (.node [2, 0] (.node [2, 2, 2, 1]
    (.node [2, 2, 3] (.node [2, 1] .nil .nil) (.node [2, 3] .nil .nil)) (.node [3, 1]
    (.node [2, 1, 2, 0] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 1] (.node [2]
    (.node [2, 1, 2, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 1, 3] .nil .nil) .nil))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0afd7 (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0dfff
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffd .nil .nil)
    (.node 0x6dff81ffc0ff3d .nil .nil)) (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc0fffb .nil .nil)
    (.node 0x6dff81ffc01fde .nil .nil))) (.node 0x6dff81ffc07f1d (.node 0x6dff81ffc00fd6
    (.node 0x6dff81ffc02ff6 .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))))
    (.node 0x6dff81ffc07fbb (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffbf .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffd8
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc03fd7 .nil .nil)))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0bf7f .nil .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc01fd7 .nil .nil))))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffb .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff39 .nil .nil)
    (.node 0x6dff81ffc03fdf .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0ff3d .nil .nil) (.node 0x6dff81ffc0ff7e .nil .nil)) (.node 0x6dff81ffc0bffb
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))))
    (.node 0x6dff81ffc0bf5d (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ff3b .nil .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff7e .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x6dff81ffc07fbf (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc03fdb .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffd .nil .nil)
    (.node 0x6dff81ffc02ff6 .nil .nil)))))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc00fdf
    (.node 0x6dff81ffc0ffde .nil .nil) (.node 0x6dff81ffc0ff3f .nil .nil)) (.node 0x6dff81ffc07f3b
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc03fd6 .nil .nil)))
    (.node 0x6dff81ffc0bf5d (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff3f .nil .nil)
    (.node 0x6dff81ffc01fd7 .nil .nil)))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ff5e .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc01fd6 .nil .nil))) (.node 0x6dff81ffc07fbb (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff3b .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))))
    (.node 0x6dff81ffc0dffb (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc07fbf (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0fffa .nil .nil))
    (.node 0x6dff81ffc0ffde (.node 0x6dff81ffc0ff3f .nil .nil)
    (.node 0x6dff81ffc03fdf .nil .nil))) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0ff3f .nil .nil) (.node 0x6dff81ffc0ff7b .nil .nil)) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))))
    (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff3f .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc00fd6 (.node 0x6dff81ffc0ff3b .nil .nil)
    (.node 0x6dff81ffc01fde .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 356) (movR64R64Effect (π.pc code 356) 12 5) (EffectPart.reads (.reg (.gpr 12)) [.gpr 5] []) (.reg (.gpr 12))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 356) (fun s => s.RIP = (π.pc code 356)) (movR64R64Effect (π.pc code 356) 12 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 112, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 354) (orR32Imm8Effect (π.pc code 354) 4 13 0xff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 354) (fun s => s.RIP = (π.pc code 354)) (orR32Imm8Effect (π.pc code 354) 4 13 0xff) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 351) (ForAllInputs (DataStorePre (π.pc code 351) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 351) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 351) 6 (.base 0 .none) 0x22) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 352) (leaR64Effect (π.pc code 352) 0 (.sib 12 none 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 352) (fun s => s.RIP = (π.pc code 352)) (leaR64Effect (π.pc code 352) 0 (.sib 12 none 0 (.d8 0xff))) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 56), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 350) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 351)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 350) (ForAllInputs (DataPushPre (π.pc code 350))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 351)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 351⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 123, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 348) (testR32R32Effect (π.pc code 348) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 348) (fun s => s.RIP = (π.pc code 348)) (testR32R32Effect (π.pc code 348) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 124, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 122, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 345) (ForAllInputs (DataStorePre (π.pc code 345) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 345) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 345) 6 (.base 0 .none) 0x22) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 346) (movR64R64Effect (π.pc code 346) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 346) (fun s => s.RIP = (π.pc code 346)) (movR64R64Effect (π.pc code 346) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 56), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 344) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 345)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 344) (ForAllInputs (DataPushPre (π.pc code 344))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 345)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 345⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 120, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 342) (cmpR64R64Effect (π.pc code 342) 12 5) (EffectPart.reads (.flag .CF) [.gpr 12, .gpr 5] []) (.flag .CF)) #v[12, 5]
    (.letOp (n := 56) (.exec (π.pc code 342) (fun s => s.RIP = (π.pc code 342)) (cmpR64R64Effect (π.pc code 342) 12 5) (Reg.operands [.gpr 12, .gpr 5] [])) #v[12, 5]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 125, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 119, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 340) (testR8Imm8Effect (π.pc code 340) 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 340) (fun s => s.RIP = (π.pc code 340)) (testR8Imm8Effect (π.pc code 340) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 121, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 337) (movR64R64Effect (π.pc code 337) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 337) (fun s => s.RIP = (π.pc code 337)) (movR64R64Effect (π.pc code 337) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 338) (negR64Effect (π.pc code 338) 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 338) (fun s => s.RIP = (π.pc code 338)) (negR64Effect (π.pc code 338) 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 335) (testR32R32Effect (π.pc code 335) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (testR32R32Effect (π.pc code 335) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 123, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 116, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 334) (ForAllInputs (DataRmwPre (π.pc code 334) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 334) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 334) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 332) (testR64R64Effect (π.pc code 332) 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 332) (fun s => s.RIP = (π.pc code 332)) (testR64R64Effect (π.pc code 332) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 114, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 327) (movsxdR64R32Effect (π.pc code 327) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 327) (fun s => s.RIP = (π.pc code 327)) (movsxdR64R32Effect (π.pc code 327) 3 13 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 328) (movR64R64Effect (π.pc code 328) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 328) (fun s => s.RIP = (π.pc code 328)) (movR64R64Effect (π.pc code 328) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 329) (xorR64R64Effect (π.pc code 329) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 329) (fun s => s.RIP = (π.pc code 329)) (xorR64R64Effect (π.pc code 329) 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 330) (subR64R64Effect (π.pc code 330) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[59, 55]
    (.letOp (n := 62) (.exec (π.pc code 330) (fun s => s.RIP = (π.pc code 330)) (subR64R64Effect (π.pc code 330) 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[59, 55]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 61), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 325) (ForAllInputs (DataRmwPre (π.pc code 325) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 325) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 325) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 326) (xorR32R32Effect (π.pc code 326) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 326) (fun s => s.RIP = (π.pc code 326)) (xorR32R32Effect (π.pc code 326) 3 13 13) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 112, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 322) (movR64R64Effect (π.pc code 322) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (movR64R64Effect (π.pc code 322) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 323) (testR64R64Effect (π.pc code 323) 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 323) (fun s => s.RIP = (π.pc code 323)) (testR64R64Effect (π.pc code 323) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 47, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 111, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 318) (ForAllInputs (DataStorePre (π.pc code 318) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 318) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 318) 6 (.base 0 .none) 0x22) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 319) (movR64M64Effect (π.pc code 319) 2 (.base 3 (.d32 0xc0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 319) (ForAllInputs (DataLoadPre (π.pc code 319) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 319) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 319) 2 (.base 3 (.d32 0xc0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 320) (testR8Imm8Effect (π.pc code 320) 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 320) (fun s => s.RIP = (π.pc code 320)) (testR8Imm8Effect (π.pc code 320) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 113, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 110, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 317) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 318)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 317) (ForAllInputs (DataPushPre (π.pc code 317))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 318)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 318⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 109, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 314) (movR32Imm32Effect (π.pc code 314) 6 14 0xa) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (movR32Imm32Effect (π.pc code 314) 6 14 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 315) (movzxR32R8Effect (π.pc code 315) 4 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 315) (fun s => s.RIP = (π.pc code 315)) (movzxR32R8Effect (π.pc code 315) 4 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 104, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 310) (leaR64Effect (π.pc code 310) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 310) (fun s => s.RIP = (π.pc code 310)) (leaR64Effect (π.pc code 310) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 311) (ForAllInputs (DataStorePre (π.pc code 311) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 311) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 311) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 312) (movzxR32M8Effect (π.pc code 312) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 312) (ForAllInputs (DataLoadPre (π.pc code 312) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 312) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 312) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 103, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 307) (movR64M64Effect (π.pc code 307) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 307) (ForAllInputs (DataLoadPre (π.pc code 307) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 307) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 307) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 308) (cmpR64M64Effect (π.pc code 308) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 308) (ForAllInputs (DataLoadPre (π.pc code 308) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 308) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 308) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 102, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 106, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 305) (cmpR32R32Effect (π.pc code 305) 3 7 14) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 14] []) (.flag .CF)) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (cmpR32R32Effect (π.pc code 305) 3 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 105, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 303) (cdqeEffect (π.pc code 303) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (cdqeEffect (π.pc code 303) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 304) (movzxR32M8Effect (π.pc code 304) 5 7 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 304) (ForAllInputs (DataLoadPre (π.pc code 304) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 304) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 304) 5 7 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.terminate (.br ⟨.local 104, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 301) (movR64R64Effect (π.pc code 301) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (movR64R64Effect (π.pc code 301) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 302) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 303)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 302) (ForAllInputs (DataPushPre (π.pc code 302))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 303)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 303⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 103, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 297) (leaR64Effect (π.pc code 297) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (leaR64Effect (π.pc code 297) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 298) (ForAllInputs (DataStorePre (π.pc code 298) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 298) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 298) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 299) (movzxR32M8Effect (π.pc code 299) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 299) (ForAllInputs (DataLoadPre (π.pc code 299) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 299) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 299) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 96, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 293) (movR64M64Effect (π.pc code 293) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 293) (ForAllInputs (DataLoadPre (π.pc code 293) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 293) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 293) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 294) (movR64R64Effect (π.pc code 294) 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR64R64Effect (π.pc code 294) 5 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 295) (cmpR64M64Effect (π.pc code 295) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 295) (ForAllInputs (DataLoadPre (π.pc code 295) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 295) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 295) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 94, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 101, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 291) (addR64R64Effect (π.pc code 291) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 0]
    (.letOp (n := 56) (.out (π.pc code 291) (addR64R64Effect (π.pc code 291) 6 0) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 0] []) (.flag .CF)) #v[6, 0]
    (.letOp (n := 57) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (addR64R64Effect (π.pc code 291) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 58) (.pure (condOp 2)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 104, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 100, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 288) (movR64R64Effect (π.pc code 288) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (movR64R64Effect (π.pc code 288) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 289) (mulR64Effect (π.pc code 289) 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 0] []) (.reg (.gpr 0))) #v[1, 55]
    (.letOp (n := 58) (.out (π.pc code 289) (mulR64Effect (π.pc code 289) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 0] []) (.reg (.gpr 2))) #v[1, 55]
    (.letOp (n := 59) (.out (π.pc code 289) (mulR64Effect (π.pc code 289) 1) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 0] []) (.flag .OF)) #v[1, 55]
    (.letOp (n := 60) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (mulR64Effect (π.pc code 289) 1) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 55]
    (.letOp (n := 61) (.pure (condOp 0)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 104, RegMap.args [(0, 57), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 99, RegMap.args [(0, 57), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 286) (cmpR32R32Effect (π.pc code 286) 3 7 14) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 14] []) (.flag .CF)) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (cmpR32R32Effect (π.pc code 286) 3 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 98, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 283) (cdqeEffect (π.pc code 283) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 283) (fun s => s.RIP = (π.pc code 283)) (cdqeEffect (π.pc code 283) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 284) (movzxR32M8Effect (π.pc code 284) 5 7 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 284) (ForAllInputs (DataLoadPre (π.pc code 284) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 284) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 284) 5 7 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 285) (movR64R64Effect (π.pc code 285) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 285) (fun s => s.RIP = (π.pc code 285)) (movR64R64Effect (π.pc code 285) 6 7) (Reg.operands [.gpr 7] [])) #v[57]
    (.terminate (.br ⟨.local 97, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 282) (movR64M64Effect (π.pc code 282) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 282) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 282) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 96, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 279) (movR64R64Effect (π.pc code 279) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (movR64R64Effect (π.pc code 279) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 280) (ForAllInputs (DataStorePre (π.pc code 280) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 280) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 280) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 58) (.out (π.pc code 281) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 282)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 281) (ForAllInputs (DataPushPre (π.pc code 281))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 282)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 282⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 95, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 277) (movR32R32Effect (π.pc code 277) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (movR32R32Effect (π.pc code 277) 3 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 97, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 273) (leaR64Effect (π.pc code 273) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (leaR64Effect (π.pc code 273) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 274) (ForAllInputs (DataStorePre (π.pc code 274) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 274) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 274) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 275) (movzxR32M8Effect (π.pc code 275) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 275) (ForAllInputs (DataLoadPre (π.pc code 275) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 275) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 275) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 88, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 268) (imulR32R32Effect (π.pc code 268) 4 5 14) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 14] []) (.reg (.gpr 5))) #v[5, 14]
    (.letOp (n := 56) (.exec (π.pc code 268) (fun s => s.RIP = (π.pc code 268)) (imulR32R32Effect (π.pc code 268) 4 5 14) (Reg.operands [.gpr 5, .gpr 14] [])) #v[5, 14]
    (.letOp (n := 57) (.out (π.pc code 269) (movR64M64Effect (π.pc code 269) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 269) (ForAllInputs (DataLoadPre (π.pc code 269) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 269) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 269) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 270) (addR32R32Effect (π.pc code 270) 2 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 7] []) (.reg (.gpr 5))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (addR32R32Effect (π.pc code 270) 2 5 7) (Reg.operands [.gpr 5, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.out (π.pc code 271) (cmpR64M64Effect (π.pc code 271) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[57, 3]
    (.letOp (n := 62) (.exec (π.pc code 271) (ForAllInputs (DataLoadPre (π.pc code 271) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 271) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 271) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 87, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 92, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 266) (cmpR32Imm32Effect (π.pc code 266) 6 5 0x71c71c6) (EffectPart.reads (.flag .CF) [.gpr 5] []) (.flag .CF)) #v[5]
    (.letOp (n := 56) (.out (π.pc code 266) (cmpR32Imm32Effect (π.pc code 266) 6 5 0x71c71c6) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (cmpR32Imm32Effect (π.pc code 266) 6 5 0x71c71c6) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 91, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 264) (cmpR32R32Effect (π.pc code 264) 3 7 14) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 14] []) (.flag .CF)) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (cmpR32R32Effect (π.pc code 264) 3 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 261) (cdqeEffect (π.pc code 261) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 261) (fun s => s.RIP = (π.pc code 261)) (cdqeEffect (π.pc code 261) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 262) (movzxR32M8Effect (π.pc code 262) 5 7 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 262) (ForAllInputs (DataLoadPre (π.pc code 262) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 262) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 262) 5 7 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 263) (movR64R64Effect (π.pc code 263) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (movR64R64Effect (π.pc code 263) 6 7) (Reg.operands [.gpr 7] [])) #v[57]
    (.terminate (.br ⟨.local 89, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 259) (movR64R64Effect (π.pc code 259) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (movR64R64Effect (π.pc code 259) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 260) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 261)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 260) (ForAllInputs (DataPushPre (π.pc code 260))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 261)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 261⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 88, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 255) (leaR64Effect (π.pc code 255) 6 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (leaR64Effect (π.pc code 255) 6 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 256) (ForAllInputs (DataStorePre (π.pc code 256) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 256) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 256) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 257) (movzxR32M8Effect (π.pc code 257) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 257) (ForAllInputs (DataLoadPre (π.pc code 257) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 257) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 257) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 82, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 250) (shlR64ClEffect (π.pc code 250) 3 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 5))) #v[5, 1]
    (.letOp (n := 56) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (shlR64ClEffect (π.pc code 250) 3 5) (Reg.operands [.gpr 5, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[5, 1]
    (.letOp (n := 57) (.out (π.pc code 251) (movR64M64Effect (π.pc code 251) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 251) (ForAllInputs (DataLoadPre (π.pc code 251) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 251) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 251) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 252) (orR64R64Effect (π.pc code 252) 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 6] []) (.reg (.gpr 5))) #v[55, 6]
    (.letOp (n := 60) (.exec (π.pc code 252) (fun s => s.RIP = (π.pc code 252)) (orR64R64Effect (π.pc code 252) 5 6) (Reg.operands [.gpr 5, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 61) (.out (π.pc code 253) (cmpR64M64Effect (π.pc code 253) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[57, 3]
    (.letOp (n := 62) (.exec (π.pc code 253) (ForAllInputs (DataLoadPre (π.pc code 253) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 253) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 253) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 80, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 86, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 246) (movR64R64Effect (π.pc code 246) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (movR64R64Effect (π.pc code 246) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 247) (shrR64ClEffect (π.pc code 247) 3 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 247) (fun s => s.RIP = (π.pc code 247)) (shrR64ClEffect (π.pc code 247) 3 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 248) (cmpR64R64Effect (π.pc code 248) 0 5) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 5] []) (.flag .CF)) #v[57, 5]
    (.letOp (n := 60) (.exec (π.pc code 248) (fun s => s.RIP = (π.pc code 248)) (cmpR64R64Effect (π.pc code 248) 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[57, 5]
    (.letOp (n := 61) (.pure (condOp 2)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 104, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 85, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 244) (cmpR32R32Effect (π.pc code 244) 3 7 14) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 14] []) (.flag .CF)) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (cmpR32R32Effect (π.pc code 244) 3 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 84, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 241) (cdqeEffect (π.pc code 241) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (cdqeEffect (π.pc code 241) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 242) (movzxR32M8Effect (π.pc code 242) 5 6 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 0] []) (.reg (.gpr 6))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 242) (ForAllInputs (DataLoadPre (π.pc code 242) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 242) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 242) 5 6 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 243) (movzxR32R8Effect (π.pc code 243) 4 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (movzxR32R8Effect (π.pc code 243) 4 7 6) (Reg.operands [.gpr 6] [])) #v[57]
    (.terminate (.br ⟨.local 83, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 239) (movR32M32LowEffect (π.pc code 239) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 239) (ForAllInputs (DataLoadPre (π.pc code 239) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 239) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 239) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 240) (movR64Imm32Effect (π.pc code 240) 2 0xffffffff) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (movR64Imm32Effect (π.pc code 240) 2 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 82, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 236) (movR64R64Effect (π.pc code 236) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (movR64R64Effect (π.pc code 236) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 237) (ForAllInputs (DataStorePre (π.pc code 237) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 237) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 237) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 58) (.out (π.pc code 238) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 239)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 238) (ForAllInputs (DataPushPre (π.pc code 238))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 239)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 239⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 81, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 234) (movR64Imm32Effect (π.pc code 234) 2 0xffffffff) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (movR64Imm32Effect (π.pc code 234) 2 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 83, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 230) (leaR64Effect (π.pc code 230) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (leaR64Effect (π.pc code 230) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 231) (ForAllInputs (DataStorePre (π.pc code 231) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 231) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 231) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 232) (movzxR32M8Effect (π.pc code 232) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 232) (ForAllInputs (DataLoadPre (π.pc code 232) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 232) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 232) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 74, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 225) (shlR32ClEffect (π.pc code 225) 2 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 5))) #v[5, 1]
    (.letOp (n := 56) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (shlR32ClEffect (π.pc code 225) 2 5) (Reg.operands [.gpr 5, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[5, 1]
    (.letOp (n := 57) (.out (π.pc code 226) (movR64M64Effect (π.pc code 226) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 226) (ForAllInputs (DataLoadPre (π.pc code 226) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 226) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 226) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 227) (orR32R32Effect (π.pc code 227) 2 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 7] []) (.reg (.gpr 5))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 227) (fun s => s.RIP = (π.pc code 227)) (orR32R32Effect (π.pc code 227) 2 5 7) (Reg.operands [.gpr 5, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.out (π.pc code 228) (cmpR64M64Effect (π.pc code 228) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[57, 3]
    (.letOp (n := 62) (.exec (π.pc code 228) (ForAllInputs (DataLoadPre (π.pc code 228) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 228) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 228) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 72, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 78, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 223) (cmpR32Imm32Effect (π.pc code 223) 6 5 0x7ffffff) (EffectPart.reads (.flag .CF) [.gpr 5] []) (.flag .CF)) #v[5]
    (.letOp (n := 56) (.out (π.pc code 223) (cmpR32Imm32Effect (π.pc code 223) 6 5 0x7ffffff) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (cmpR32Imm32Effect (π.pc code 223) 6 5 0x7ffffff) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 79, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 77, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 3 7 14) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 14] []) (.flag .CF)) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (cmpR32R32Effect (π.pc code 221) 3 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 79, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 218) (cdqeEffect (π.pc code 218) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (cdqeEffect (π.pc code 218) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 219) (movzxR32M8Effect (π.pc code 219) 5 7 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 219) (ForAllInputs (DataLoadPre (π.pc code 219) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 219) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 219) 5 7 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 220) (movR64R64Effect (π.pc code 220) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (movR64R64Effect (π.pc code 220) 6 7) (Reg.operands [.gpr 7] [])) #v[57]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 217) (movR32M32LowEffect (π.pc code 217) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 217) (ForAllInputs (DataLoadPre (π.pc code 217) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 217) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 217) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 74, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 214) (movR64R64Effect (π.pc code 214) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (movR64R64Effect (π.pc code 214) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 215) (ForAllInputs (DataStorePre (π.pc code 215) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 215) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 215) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 58) (.out (π.pc code 216) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 217)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 216) (ForAllInputs (DataPushPre (π.pc code 216))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 217)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 217⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 73, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 209) (movsxdR64R32Effect (π.pc code 209) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (movsxdR64R32Effect (π.pc code 209) 3 13 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 210) (movR64R64Effect (π.pc code 210) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movR64R64Effect (π.pc code 210) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 211) (xorR64R64Effect (π.pc code 211) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (xorR64R64Effect (π.pc code 211) 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 212) (subR64R64Effect (π.pc code 212) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[59, 55]
    (.letOp (n := 62) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (subR64R64Effect (π.pc code 212) 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[59, 55]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 61), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (cmpR64R64Effect (π.pc code 207) 5 12) (EffectPart.reads (.flag .CF) [.gpr 5, .gpr 12] []) (.flag .CF)) #v[5, 12]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (cmpR64R64Effect (π.pc code 207) 5 12) (Reg.operands [.gpr 5, .gpr 12] [])) #v[5, 12]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 117, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 206) (ForAllInputs (DataRmwPre (π.pc code 206) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 206) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 206) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 204) (cmpMImm8Effect (π.pc code 204) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 204) (ForAllInputs (DataLoadPre (π.pc code 204) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 204) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 204) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 69, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 200) (cdqeEffect (π.pc code 200) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (cdqeEffect (π.pc code 200) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 201) (movzxR32M8Effect (π.pc code 201) 5 6 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 0] []) (.reg (.gpr 6))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 201) (ForAllInputs (DataLoadPre (π.pc code 201) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 201) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 201) 5 6 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 202) (cmpR8Imm8Effect (π.pc code 202) 4 6 0x9) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 202) (cmpR8Imm8Effect (π.pc code 202) 4 6 0x9) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (cmpR8Imm8Effect (π.pc code 202) 4 6 0x9) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 107, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 68, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 2 0x9) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 2 0x9) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (cmpR32Imm8Effect (π.pc code 198) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 194) (leaR64Effect (π.pc code 194) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (leaR64Effect (π.pc code 194) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 195) (ForAllInputs (DataStorePre (π.pc code 195) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 195) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 195) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 196) (movzxR32M8Effect (π.pc code 196) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 196) (ForAllInputs (DataLoadPre (π.pc code 196) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 196) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 196) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 60, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 190) (movR64M64Effect (π.pc code 190) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 190) (ForAllInputs (DataLoadPre (π.pc code 190) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 190) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 190) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 191) (movR64R64Effect (π.pc code 191) 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (movR64R64Effect (π.pc code 191) 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 192) (cmpR64M64Effect (π.pc code 192) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 192) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 192) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 59, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 65, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (leaR64Effect (π.pc code 185) 1 (.sib 5 (some 5) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5, .gpr 5] []) (.reg (.gpr 1))) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (leaR64Effect (π.pc code 185) 1 (.sib 5 (some 5) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 186) (movsxdR64R32Effect (π.pc code 186) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movsxdR64R32Effect (π.pc code 186) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 187) (addR64R64Effect (π.pc code 187) 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 1] []) (.reg (.gpr 1))) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (addR64R64Effect (π.pc code 187) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 188) (addR64R64Effect (π.pc code 188) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[57, 59]
    (.letOp (n := 62) (.out (π.pc code 188) (addR64R64Effect (π.pc code 188) 2 1) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 1] []) (.flag .CF)) #v[57, 59]
    (.letOp (n := 63) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (addR64R64Effect (π.pc code 188) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[57, 59]
    (.letOp (n := 64) (.pure (condOp 2)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 67, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 183) (cmpR64R64Effect (π.pc code 183) 14 5) (EffectPart.reads (.flag .CF) [.gpr 14, .gpr 5] []) (.flag .CF)) #v[14, 5]
    (.letOp (n := 56) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (cmpR64R64Effect (π.pc code 183) 14 5) (Reg.operands [.gpr 14, .gpr 5] [])) #v[14, 5]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 181) (cmpR32Imm8Effect (π.pc code 181) 3 2 0x9) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 181) (cmpR32Imm8Effect (π.pc code 181) 3 2 0x9) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (cmpR32Imm8Effect (π.pc code 181) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 62, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 180) (leaR32Effect (π.pc code 180) 3 2 (.base 0 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (leaR32Effect (π.pc code 180) 3 2 (.base 0 (.d8 0xd0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 178) (movR64R64Effect (π.pc code 178) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (movR64R64Effect (π.pc code 178) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 179) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 180)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 179) (ForAllInputs (DataPushPre (π.pc code 179))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 180)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 180⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 60, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 175) (movR32R32Effect (π.pc code 175) 3 5 14) (EffectPart.reads (.reg (.gpr 5)) [.gpr 14] []) (.reg (.gpr 5))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (movR32R32Effect (π.pc code 175) 3 5 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 176) (movR64Imm64Effect (π.pc code 176) 14 0x1999999999999999) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (movR64Imm64Effect (π.pc code 176) 14 0x1999999999999999) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 173) (xorR32R32Effect (π.pc code 173) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (xorR32R32Effect (π.pc code 173) 3 14 14) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 53, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (leaR64Effect (π.pc code 169) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (leaR64Effect (π.pc code 169) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 170) (ForAllInputs (DataStorePre (π.pc code 170) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 170) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 170) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 171) (movzxR32M8Effect (π.pc code 171) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 171) (ForAllInputs (DataLoadPre (π.pc code 171) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 171) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 171) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 53, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 164) (leaR32Effect (π.pc code 164) 4 2 (.sib 14 (some 14) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 14] []) (.reg (.gpr 2))) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (leaR32Effect (π.pc code 164) 4 2 (.sib 14 (some 14) 2 .none)) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.out (π.pc code 165) (leaR32Effect (π.pc code 165) 5 14 (.sib 0 (some 2) 1 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 2] []) (.reg (.gpr 14))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (leaR32Effect (π.pc code 165) 5 14 (.sib 0 (some 2) 1 (.d8 0xd0))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 55]
    (.letOp (n := 59) (.out (π.pc code 166) (movR64M64Effect (π.pc code 166) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 166) (ForAllInputs (DataLoadPre (π.pc code 166) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 166) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 166) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 167) (cmpR64M64Effect (π.pc code 167) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[59, 3]
    (.letOp (n := 62) (.exec (π.pc code 167) (ForAllInputs (DataLoadPre (π.pc code 167) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 167) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 167) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 52, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 56, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 162) (cmpR32Imm32Effect (π.pc code 162) 7 14 0x19999998) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.out (π.pc code 162) (cmpR32Imm32Effect (π.pc code 162) 7 14 0x19999998) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (cmpR32Imm32Effect (π.pc code 162) 7 14 0x19999998) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (leaR32Effect (π.pc code 159) 3 2 (.base 0 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (leaR32Effect (π.pc code 159) 3 2 (.base 0 (.d8 0xd0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 2 0x9) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 2 0x9) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (cmpR32Imm8Effect (π.pc code 160) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 157) (movR64R64Effect (π.pc code 157) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (movR64R64Effect (π.pc code 157) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 158) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 159)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 158) (ForAllInputs (DataPushPre (π.pc code 158))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 159)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 159⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 53, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 151) (imulR32R32Imm8Effect (π.pc code 151) 4 0 14 0x17) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (imulR32R32Imm8Effect (π.pc code 151) 4 0 14 0x17) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 152) (leaR64Effect (π.pc code 152) 2 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (leaR64Effect (π.pc code 152) 2 (.rip (π.rel32 code 11))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 153) (shrR32Effect (π.pc code 153) 3 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (shrR32Effect (π.pc code 153) 3 0 5) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 154) (andR32Imm8Effect (π.pc code 154) 3 0 0x7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (andR32Imm8Effect (π.pc code 154) 3 0 0x7) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 155) (movsxR32M8Effect (π.pc code 155) 4 1 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 0] []) (.reg (.gpr 1))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 155) + BitVec.ofNat 64 4)) 1)) (movsxR32M8Effect (π.pc code 155) 4 1 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 61]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 61), (1, 63), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (leaR32Effect (π.pc code 147) 4 0 (.base 14 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (leaR32Effect (π.pc code 147) 4 0 (.base 14 (.d8 0xff))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 148) (xorR32R32Effect (π.pc code 148) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (xorR32R32Effect (π.pc code 148) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 149) (testR32R32Effect (π.pc code 149) 3 0 14) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 14] []) (.flag .ZF)) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (testR32R32Effect (π.pc code 149) 3 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 89, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 51, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 14 0xa) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (cmpR32Imm8Effect (π.pc code 145) 4 14 0xa) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 57, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (movsxdR64R32Effect (π.pc code 139) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (movsxdR64R32Effect (π.pc code 139) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 140) (leaR64Effect (π.pc code 140) 15 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (leaR64Effect (π.pc code 140) 15 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 141) (movzxR32M8Effect (π.pc code 141) 5 7 (.sib 15 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 2] []) (.reg (.gpr 7))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 141) (ForAllInputs (DataLoadPre (π.pc code 141) (fun s => AddrMode.addr (.sib 15 (some 2) 0 .none) s ((π.pc code 141) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 141) 5 7 (.sib 15 (some 2) 0 .none)) (Reg.operands [.gpr 15, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 142) (movR64R64Effect (π.pc code 142) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (movR64R64Effect (π.pc code 142) 6 7) (Reg.operands [.gpr 7] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 143) (cmpR32R32Effect (π.pc code 143) 3 7 14) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 14] []) (.flag .CF)) #v[59, 14]
    (.letOp (n := 64) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (cmpR32R32Effect (π.pc code 143) 3 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 65) (.pure (condOp 3)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 131) (addR64Imm8Effect (π.pc code 131) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (addR64Imm8Effect (π.pc code 131) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 132) (popR64Effect (π.pc code 132) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 132) (popR64Effect (π.pc code 132) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 132) (ForAllInputs (DataPopPre (π.pc code 132))) (popR64Effect (π.pc code 132) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 133) (ForAllInputs (DataPopPre (π.pc code 133))) (popR64Effect (π.pc code 133) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 134) (ForAllInputs (DataPopPre (π.pc code 134))) (popR64Effect (π.pc code 134) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 135) (ForAllInputs (DataPopPre (π.pc code 135))) (popR64Effect (π.pc code 135) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 136) (ForAllInputs (DataPopPre (π.pc code 136))) (popR64Effect (π.pc code 136) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 137) (ForAllInputs (DataPopPre (π.pc code 137))) (popR64Effect (π.pc code 137) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 138) (ForAllInputs (DataRetPre (π.pc code 138))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (xorR32R32Effect (π.pc code 130) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (xorR32R32Effect (π.pc code 130) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 129) (ForAllInputs (DataStorePre (π.pc code 129) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 129) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 129) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 128) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 129)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 128) (ForAllInputs (DataPushPre (π.pc code 128))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 129)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 129⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 45, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (xorR32R32Effect (π.pc code 125) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (xorR32R32Effect (π.pc code 125) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 126) (movR64R64Effect (π.pc code 126) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR64R64Effect (π.pc code 126) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 127) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 128)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 127) (ForAllInputs (DataPushPre (π.pc code 127))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 128)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 128⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 44, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 124) (ForAllInputs (DataRmwPre (π.pc code 124) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 124) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 124) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (cmpMImm8Effect (π.pc code 122) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 122) (ForAllInputs (DataLoadPre (π.pc code 122) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 122) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 122) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (cmpR8Imm8Effect (π.pc code 120) 4 6 0x9) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 120) (cmpR8Imm8Effect (π.pc code 120) 4 6 0x9) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (cmpR8Imm8Effect (π.pc code 120) 4 6 0x9) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 53, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b39 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 46, RegMap.args (entryMap (live 39)) 55⟩)

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (xorR32R32Effect (π.pc code 116) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (xorR32R32Effect (π.pc code 116) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 117) (movR64R64Effect (π.pc code 117) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (movR64R64Effect (π.pc code 117) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 118) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 119)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 118) (ForAllInputs (DataPushPre (π.pc code 118))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 119)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 119⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 39, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (subR64Imm8Effect (π.pc code 114) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (subR64Imm8Effect (π.pc code 114) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 115) (ForAllInputs (DataStorePre (π.pc code 115) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 115) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 115) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b36 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 38, RegMap.args (entryMap (live 36)) 55⟩)

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (testR32R32Effect (π.pc code 111) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (testR32R32Effect (π.pc code 111) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b34 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 29, RegMap.args (entryMap (live 34)) 55⟩)

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (movR64R64Effect (π.pc code 108) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movR64R64Effect (π.pc code 108) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 109) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 110)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 109) (ForAllInputs (DataPushPre (π.pc code 109))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 110)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 110⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 34, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (subR64Imm8Effect (π.pc code 105) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (subR64Imm8Effect (π.pc code 105) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 106) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 106) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 46, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 102) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 102) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 103) (testR32R32Effect (π.pc code 103) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (testR32R32Effect (π.pc code 103) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (cmpMImm8Effect (π.pc code 100) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 100) (ForAllInputs (DataLoadPre (π.pc code 100) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 100) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 100) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (cdqeEffect (π.pc code 95) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (cdqeEffect (π.pc code 95) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 96) (leaR64Effect (π.pc code 96) 15 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (leaR64Effect (π.pc code 96) 15 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 97) (movzxR32M8Effect (π.pc code 97) 5 6 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 0] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 97) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 97) 5 6 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 98) (cmpR8Imm8Effect (π.pc code 98) 4 6 0xf) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 98) (cmpR8Imm8Effect (π.pc code 98) 4 6 0xf) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (cmpR8Imm8Effect (π.pc code 98) 4 6 0xf) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 30, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (leaR64Effect (π.pc code 92) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (leaR64Effect (π.pc code 92) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 93) (ForAllInputs (DataStorePre (π.pc code 93) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 93) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 93) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 94) (movzxR32M8Effect (π.pc code 94) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 94) (ForAllInputs (DataLoadPre (π.pc code 94) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 94) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 94) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movR64M64Effect (π.pc code 89) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 89) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 89) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 90) (cmpR64M64Effect (π.pc code 90) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 90) (ForAllInputs (DataLoadPre (π.pc code 90) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 90) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 90) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 22, RegMap.args (entryMap (live 26)) 55⟩)

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (movR64R64Effect (π.pc code 86) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR64R64Effect (π.pc code 86) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 87) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 88)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 87) (ForAllInputs (DataPushPre (π.pc code 87))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 88)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 88⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 26, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (movR32Imm32Effect (π.pc code 82) 5 1 0x3) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movR32Imm32Effect (π.pc code 82) 5 1 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 83) (movR32Imm32Effect (π.pc code 83) 6 14 0x8) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32Imm32Effect (π.pc code 83) 6 14 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 84) (movzxR32R8Effect (π.pc code 84) 4 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movzxR32R8Effect (π.pc code 84) 4 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (cdqeEffect (π.pc code 77) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (cdqeEffect (π.pc code 77) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 78) (leaR64Effect (π.pc code 78) 15 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (leaR64Effect (π.pc code 78) 15 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 79) (movzxR32M8Effect (π.pc code 79) 5 6 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 0] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 79) (ForAllInputs (DataLoadPre (π.pc code 79) (fun s => AddrMode.addr (.sib 15 (some 0) 0 .none) s ((π.pc code 79) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 79) 5 6 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 80) (testR32R32Effect (π.pc code 80) 3 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 62) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (testR32R32Effect (π.pc code 80) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 13, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 24, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movR32R32Effect (π.pc code 73) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movR32R32Effect (π.pc code 73) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 74) (orR32Imm8Effect (π.pc code 74) 3 2 0x20) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (orR32Imm8Effect (π.pc code 74) 3 2 0x20) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 75) (cmpR32Imm8Effect (π.pc code 75) 3 2 0x78) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (cmpR32Imm8Effect (π.pc code 75) 3 2 0x78) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (leaR64Effect (π.pc code 70) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (leaR64Effect (π.pc code 70) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 71) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 71) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 72) (movzxR32M8Effect (π.pc code 72) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 72) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 72) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 67) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 67) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 68) (cmpR64M64Effect (π.pc code 68) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 68) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 68) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 25, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 9, RegMap.args (entryMap (live 19)) 55⟩)

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movR64R64Effect (π.pc code 64) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR64R64Effect (π.pc code 64) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 65) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 66)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 65) (ForAllInputs (DataPushPre (π.pc code 65))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 66)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 66⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b17 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 3, RegMap.args (entryMap (live 17)) 55⟩)

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (leaR32Effect (π.pc code 60) 3 2 (.base 0 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (leaR32Effect (π.pc code 60) 3 2 (.base 0 (.d8 0xf7))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 61) (cmpR32Imm8Effect (π.pc code 61) 3 2 0x4) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 61) (cmpR32Imm8Effect (π.pc code 61) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (cmpR32Imm8Effect (π.pc code 61) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR64R64Effect (π.pc code 58) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR64R64Effect (π.pc code 58) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 59) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 60)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 59) (ForAllInputs (DataPushPre (π.pc code 59))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 60)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 60⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (xorR32R32Effect (π.pc code 56) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (xorR32R32Effect (π.pc code 56) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR32Imm32Effect (π.pc code 53) 5 1 0x4) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32Imm32Effect (π.pc code 53) 5 1 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 54) (movR32Imm32Effect (π.pc code 54) 6 14 0x10) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32Imm32Effect (π.pc code 54) 6 14 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 55) (movzxR32R8Effect (π.pc code 55) 4 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movzxR32R8Effect (π.pc code 55) 4 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (cmpR8Imm8Effect (π.pc code 51) 4 6 0xf) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 51) (cmpR8Imm8Effect (π.pc code 51) 4 6 0xf) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpR8Imm8Effect (π.pc code 51) 4 6 0xf) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movsxdR64R32Effect (π.pc code 46) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movsxdR64R32Effect (π.pc code 46) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 47) (leaR64Effect (π.pc code 47) 15 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (leaR64Effect (π.pc code 47) 15 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 48) (movzxR32M8Effect (π.pc code 48) 5 6 (.sib 15 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 2] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.sib 15 (some 2) 0 .none) s ((π.pc code 48) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 48) 5 6 (.sib 15 (some 2) 0 .none)) (Reg.operands [.gpr 15, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 49) (testR32R32Effect (π.pc code 49) 3 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 62) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (testR32R32Effect (π.pc code 49) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (cmpR32Imm8Effect (π.pc code 44) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (cmpR32Imm8Effect (π.pc code 44) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (testR32Imm32Effect (π.pc code 42) 7 14 0xffffffef) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (testR32Imm32Effect (π.pc code 42) 7 14 0xffffffef) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (leaR64Effect (π.pc code 39) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (leaR64Effect (π.pc code 39) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 40) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 41) (movzxR32M8Effect (π.pc code 41) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 41) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 41) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (xorR32R32Effect (π.pc code 32) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (xorR32R32Effect (π.pc code 32) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 33) (cmpR32Imm8Effect (π.pc code 33) 3 0 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (cmpR32Imm8Effect (π.pc code 33) 3 0 0x2d) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 34) (movR64M64Effect (π.pc code 34) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 34) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 34) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 35) (atFlags (condHolds 4) (setccR8Effect (π.pc code 35) 4 13)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 13))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 35) 4 13)) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.letOp (n := 63) (.out (π.pc code 36) (negR32Effect (π.pc code 36) 3 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (negR32Effect (π.pc code 36) 3 13) (Reg.operands [.gpr 13] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 37) (cmpR64M64Effect (π.pc code 37) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[59, 3]
    (.letOp (n := 66) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 37) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 37) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 18, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 8, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (leaR32Effect (π.pc code 28) 3 2 (.base 0 (.d8 0xd5))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (leaR32Effect (π.pc code 28) 3 2 (.base 0 (.d8 0xd5))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 29) (xorR32R32Effect (π.pc code 29) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (xorR32R32Effect (π.pc code 29) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 30) (andR32Imm8Effect (π.pc code 30) 3 2 0xfd) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 30) (andR32Imm8Effect (π.pc code 30) 3 2 0xfd) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (andR32Imm8Effect (π.pc code 30) 3 2 0xfd) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 0 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR32Imm8Effect (π.pc code 26) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 21) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 22) (movzxR32M8Effect (π.pc code 22) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 22) (ForAllInputs (DataLoadPre (π.pc code 22) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 22) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 22) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 23) (leaR32Effect (π.pc code 23) 3 2 (.base 0 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (leaR32Effect (π.pc code 23) 3 2 (.base 0 (.d8 0xf7))) (Reg.operands [.gpr 0] [])) #v[58]
    (.letOp (n := 62) (.out (π.pc code 24) (cmpR32Imm8Effect (π.pc code 24) 3 2 0x4) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[60]
    (.letOp (n := 63) (.out (π.pc code 24) (cmpR32Imm8Effect (π.pc code 24) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (cmpR32Imm8Effect (π.pc code 24) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[60]
    (.letOp (n := 65) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 3, RegMap.args [(0, 58), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 5, RegMap.args [(0, 58), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 17) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 18) (cmpR64M64Effect (π.pc code 18) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 18) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 18) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (fun _ => nopEffect (π.pc code 15) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (fun _ => nopEffect (π.pc code 16) 10) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 10) (movR32R32Effect (π.pc code 10) 3 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR32R32Effect (π.pc code 10) 3 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 11) (movR32R32Effect (π.pc code 11) 2 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32R32Effect (π.pc code 11) 2 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 12 1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 1] []) (.reg (.gpr 12))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 12 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 13) (cmpR32Imm8Effect (π.pc code 13) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR32Imm8Effect (π.pc code 13) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 57), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 57), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x18) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (cmpR32Imm8Effect (π.pc code 7) 3 6 0x24) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 70) (.out (π.pc code 7) (cmpR32Imm8Effect (π.pc code 7) 3 6 0x24) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 71) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (cmpR32Imm8Effect (π.pc code 7) 3 6 0x24) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 72) (.pure (condOp 7)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) .nil .nil) (.node (b95 π) .nil .nil)) (.node (b47 π) (.node (b79 π) .nil .nil) (.node
    (b111 π) .nil .nil))) (.node (b23 π) (.node (b39 π) (.node (b71 π) .nil .nil) (.node
    (b103 π) .nil .nil)) (.node (b55 π) (.node (b87 π) .nil .nil) (.node (b119 π) .nil .nil))))
    (.node (b11 π) (.node (b19 π) (.node (b35 π) (.node (b67 π) .nil .nil) (.node
    (b99 π) .nil .nil)) (.node (b51 π) (.node (b83 π) .nil .nil) (.node (b115 π) .nil .nil)))
    (.node (b27 π) (.node (b43 π) (.node (b75 π) .nil .nil) (.node (b107 π) .nil .nil)) (.node
    (b59 π) (.node (b91 π) .nil .nil) (.node (b123 π) .nil .nil))))) (.node (b5 π) (.node (b9 π)
    (.node (b17 π) (.node (b33 π) (.node (b65 π) .nil .nil) (.node (b97 π) .nil .nil)) (.node
    (b49 π) (.node (b81 π) .nil .nil) (.node (b113 π) .nil .nil))) (.node (b25 π) (.node (b41 π)
    (.node (b73 π) .nil .nil) (.node (b105 π) .nil .nil)) (.node (b57 π) (.node (b89 π) .nil .nil)
    (.node (b121 π) .nil .nil)))) (.node (b13 π) (.node (b21 π) (.node (b37 π) (.node
    (b69 π) .nil .nil) (.node (b101 π) .nil .nil)) (.node (b53 π) (.node (b85 π) .nil .nil) (.node
    (b117 π) .nil .nil))) (.node (b29 π) (.node (b45 π) (.node (b77 π) .nil .nil) (.node
    (b109 π) .nil .nil)) (.node (b61 π) (.node (b93 π) .nil .nil) (.node (b125 π) .nil .nil))))))
    (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node
    (b64 π) .nil .nil) (.node (b96 π) .nil .nil)) (.node (b48 π) (.node (b80 π) .nil .nil) (.node
    (b112 π) .nil .nil))) (.node (b24 π) (.node (b40 π) (.node (b72 π) .nil .nil) (.node
    (b104 π) .nil .nil)) (.node (b56 π) (.node (b88 π) .nil .nil) (.node (b120 π) .nil .nil))))
    (.node (b12 π) (.node (b20 π) (.node (b36 π) (.node (b68 π) .nil .nil) (.node
    (b100 π) .nil .nil)) (.node (b52 π) (.node (b84 π) .nil .nil) (.node (b116 π) .nil .nil)))
    (.node (b28 π) (.node (b44 π) (.node (b76 π) .nil .nil) (.node (b108 π) .nil .nil)) (.node
    (b60 π) (.node (b92 π) .nil .nil) (.node (b124 π) .nil .nil))))) (.node (b6 π) (.node (b10 π)
    (.node (b18 π) (.node (b34 π) (.node (b66 π) .nil .nil) (.node (b98 π) .nil .nil)) (.node
    (b50 π) (.node (b82 π) .nil .nil) (.node (b114 π) .nil .nil))) (.node (b26 π) (.node (b42 π)
    (.node (b74 π) .nil .nil) (.node (b106 π) .nil .nil)) (.node (b58 π) (.node (b90 π) .nil .nil)
    (.node (b122 π) .nil .nil)))) (.node (b14 π) (.node (b22 π) (.node (b38 π) (.node
    (b70 π) .nil .nil) (.node (b102 π) .nil .nil)) (.node (b54 π) (.node (b86 π) .nil .nil) (.node
    (b118 π) .nil .nil))) (.node (b30 π) (.node (b46 π) (.node (b78 π) .nil .nil) (.node
    (b110 π) .nil .nil)) (.node (b62 π) (.node (b94 π) .nil .nil) .nil))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__intscan", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410a80 : Nat := 0
noncomputable abbrev block_0x410a97 : Nat := 1
noncomputable abbrev block_0x410aab : Nat := 2
noncomputable abbrev block_0x410ac0 : Nat := 3
noncomputable abbrev block_0x410ad1 : Nat := 4
noncomputable abbrev block_0x410ae4 : Nat := 5
noncomputable abbrev block_0x410ae9 : Nat := 6
noncomputable abbrev block_0x410af4 : Nat := 7
noncomputable abbrev block_0x410b0e : Nat := 8
noncomputable abbrev block_0x410b19 : Nat := 9
noncomputable abbrev block_0x410b26 : Nat := 10
noncomputable abbrev block_0x410b2b : Nat := 11
noncomputable abbrev block_0x410b43 : Nat := 12
noncomputable abbrev block_0x410b4d : Nat := 13
noncomputable abbrev block_0x410b5c : Nat := 14
noncomputable abbrev block_0x410b63 : Nat := 15
noncomputable abbrev block_0x410b6b : Nat := 16
noncomputable abbrev block_0x410b77 : Nat := 17
noncomputable abbrev block_0x410b7c : Nat := 18
noncomputable abbrev block_0x410b84 : Nat := 19
noncomputable abbrev block_0x410b86 : Nat := 20
noncomputable abbrev block_0x410b93 : Nat := 21
noncomputable abbrev block_0x410b9e : Nat := 22
noncomputable abbrev block_0x410ba8 : Nat := 23
noncomputable abbrev block_0x410bbb : Nat := 24
noncomputable abbrev block_0x410bcc : Nat := 25
noncomputable abbrev block_0x410bd4 : Nat := 26
noncomputable abbrev block_0x410bd6 : Nat := 27
noncomputable abbrev block_0x410be3 : Nat := 28
noncomputable abbrev block_0x410bee : Nat := 29
noncomputable abbrev block_0x410c06 : Nat := 30
noncomputable abbrev block_0x410c10 : Nat := 31
noncomputable abbrev block_0x410c18 : Nat := 32
noncomputable abbrev block_0x410c22 : Nat := 33
noncomputable abbrev block_0x410c2a : Nat := 34
noncomputable abbrev block_0x410c2c : Nat := 35
noncomputable abbrev block_0x410c30 : Nat := 36
noncomputable abbrev block_0x410c32 : Nat := 37
noncomputable abbrev block_0x410c3a : Nat := 38
noncomputable abbrev block_0x410c44 : Nat := 39
noncomputable abbrev block_0x410c46 : Nat := 40
noncomputable abbrev block_0x410c50 : Nat := 41
noncomputable abbrev block_0x410c5a : Nat := 42
noncomputable abbrev block_0x410c5f : Nat := 43
noncomputable abbrev block_0x410c69 : Nat := 44
noncomputable abbrev block_0x410c6e : Nat := 45
noncomputable abbrev block_0x410c74 : Nat := 46
noncomputable abbrev block_0x410c76 : Nat := 47
noncomputable abbrev block_0x410c85 : Nat := 48
noncomputable abbrev block_0x410c9c : Nat := 49
noncomputable abbrev block_0x410ca2 : Nat := 50
noncomputable abbrev block_0x410cb1 : Nat := 51
noncomputable abbrev block_0x410ccb : Nat := 52
noncomputable abbrev block_0x410cd3 : Nat := 53
noncomputable abbrev block_0x410cdb : Nat := 54
noncomputable abbrev block_0x410ce4 : Nat := 55
noncomputable abbrev block_0x410cfa : Nat := 56
noncomputable abbrev block_0x410d07 : Nat := 57
noncomputable abbrev block_0x410d0c : Nat := 58
noncomputable abbrev block_0x410d1b : Nat := 59
noncomputable abbrev block_0x410d23 : Nat := 60
noncomputable abbrev block_0x410d26 : Nat := 61
noncomputable abbrev block_0x410d2b : Nat := 62
noncomputable abbrev block_0x410d30 : Nat := 63
noncomputable abbrev block_0x410d40 : Nat := 64
noncomputable abbrev block_0x410d50 : Nat := 65
noncomputable abbrev block_0x410d5d : Nat := 66
noncomputable abbrev block_0x410d62 : Nat := 67
noncomputable abbrev block_0x410d73 : Nat := 68
noncomputable abbrev block_0x410d7d : Nat := 69
noncomputable abbrev block_0x410d82 : Nat := 70
noncomputable abbrev block_0x410d8b : Nat := 71
noncomputable abbrev block_0x410d9c : Nat := 72
noncomputable abbrev block_0x410da8 : Nat := 73
noncomputable abbrev block_0x410dac : Nat := 74
noncomputable abbrev block_0x410db6 : Nat := 75
noncomputable abbrev block_0x410dbb : Nat := 76
noncomputable abbrev block_0x410dc3 : Nat := 77
noncomputable abbrev block_0x410dd4 : Nat := 78
noncomputable abbrev block_0x410de1 : Nat := 79
noncomputable abbrev block_0x410dea : Nat := 80
noncomputable abbrev block_0x410df6 : Nat := 81
noncomputable abbrev block_0x410e01 : Nat := 82
noncomputable abbrev block_0x410e0c : Nat := 83
noncomputable abbrev block_0x410e15 : Nat := 84
noncomputable abbrev block_0x410e24 : Nat := 85
noncomputable abbrev block_0x410e37 : Nat := 86
noncomputable abbrev block_0x410e44 : Nat := 87
noncomputable abbrev block_0x410e4c : Nat := 88
noncomputable abbrev block_0x410e56 : Nat := 89
noncomputable abbrev block_0x410e5b : Nat := 90
noncomputable abbrev block_0x410e63 : Nat := 91
noncomputable abbrev block_0x410e76 : Nat := 92
noncomputable abbrev block_0x410e83 : Nat := 93
noncomputable abbrev block_0x410e88 : Nat := 94
noncomputable abbrev block_0x410e95 : Nat := 95
noncomputable abbrev block_0x410e9a : Nat := 96
noncomputable abbrev block_0x410ea4 : Nat := 97
noncomputable abbrev block_0x410ead : Nat := 98
noncomputable abbrev block_0x410eb5 : Nat := 99
noncomputable abbrev block_0x410eba : Nat := 100
noncomputable abbrev block_0x410eca : Nat := 101
noncomputable abbrev block_0x410ed7 : Nat := 102
noncomputable abbrev block_0x410edf : Nat := 103
noncomputable abbrev block_0x410ee6 : Nat := 104
noncomputable abbrev block_0x410eeb : Nat := 105
noncomputable abbrev block_0x410ef8 : Nat := 106
noncomputable abbrev block_0x410f05 : Nat := 107
noncomputable abbrev block_0x410f11 : Nat := 108
noncomputable abbrev block_0x410f16 : Nat := 109
noncomputable abbrev block_0x410f29 : Nat := 110
noncomputable abbrev block_0x410f35 : Nat := 111
noncomputable abbrev block_0x410f3d : Nat := 112
noncomputable abbrev block_0x410f4e : Nat := 113
noncomputable abbrev block_0x410f53 : Nat := 114
noncomputable abbrev block_0x410f58 : Nat := 115
noncomputable abbrev block_0x410f5d : Nat := 116
noncomputable abbrev block_0x410f68 : Nat := 117
noncomputable abbrev block_0x410f6e : Nat := 118
noncomputable abbrev block_0x410f73 : Nat := 119
noncomputable abbrev block_0x410f78 : Nat := 120
noncomputable abbrev block_0x410f86 : Nat := 121
noncomputable abbrev block_0x410f8b : Nat := 122
noncomputable abbrev block_0x410f90 : Nat := 123
noncomputable abbrev block_0x410fa0 : Nat := 124
noncomputable abbrev block_0x410fa6 : Nat := 125

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 126 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 126 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__intscan
