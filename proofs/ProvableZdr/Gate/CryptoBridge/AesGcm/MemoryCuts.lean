import ProvableZdr.Gate.CryptoBridge.AesGcm.HighByte
import ProvableZdr.Gate.CryptoBridge.AesGcmSites
import X86Proofs.Instructions.Not.Generated.M.Triple
import X86Proofs.Instructions.Rol.Generated.M.Triple
import X86Proofs.Instructions.Xor.Generated.MR.Triple
import X86Proofs.Instructions.Xor.Generated.RM.Triple

namespace ProvableZdr.Gate.CryptoBridge.AesGcm

open X86 X86.UserProcess X86.Machine X86.Helpers X86Proofs

/-- REX.X selects whether the SIB index is extended. All seven cut forms have
REX.B clear. These conditions tie each addressing mode to its literal bytes. -/
structure CutMode (x : BitVec 1) where
  am : AddrMode
  valid : am.Valid := by decide
  indexBit : am.rexX = x := by decide
  baseBit : am.rexB = 0 := by decide

inductive CutEncoding where
  | rotate : CutMode 0 → CutEncoding
  | notPlain : CutMode 0 → CutEncoding
  | xorStore : CutMode 0 → CutEncoding
  | notIndexed : CutMode 1 → CutEncoding
  | byteStore (src : BitVec 3) (m : CutMode 0) : CutEncoding
  | xorLow : BitVec 3 → CutMode 1 → CutEncoding
  | xorHigh : BitVec 3 → CutMode 1 → CutEncoding

def CutEncoding.mode : CutEncoding → AddrMode
  | .rotate m | .notPlain m | .xorStore m | .byteStore _ m => m.am
  | .notIndexed m | .xorLow _ m | .xorHigh _ m => m.am

def CutEncoding.bytes : CutEncoding → List UInt8
  | .rotate m => 0x66 :: 0xc1 :: m.am.modrm 0 :: m.am.tail ++ [8]
  | .notPlain m => 0x66 :: 0xf7 :: m.am.modrm 2 :: m.am.tail
  | .notIndexed m => 0x66 :: 0x42 :: 0xf7 :: m.am.modrm 2 :: m.am.tail
  | .xorStore m => 0x66 :: 0x31 :: m.am.modrm 0 :: m.am.tail
  | .xorLow r m => 0x66 :: 0x42 :: 0x33 :: m.am.modrm r :: m.am.tail
  | .xorHigh r m => 0x66 :: 0x46 :: 0x33 :: m.am.modrm r :: m.am.tail
  | .byteStore src m => 0x88 :: m.am.modrm src :: m.am.tail

/-- Every memory-operand cut when the Linux generator scans all marked release PCs.
The original two-entry partial discovery terminates at 24 of these sites. -/
inductive MemoryCut where
  | at1929 | at1A15 | at1A52 | at1D49 | at1E35 | at1E72 | at403F | at40A8
  | at4112 | at417C | at41E6 | at4250 | at42BA | at4318 | at4446 | at444C
  | at4452 | at4458 | at4F67 | at4F6F | at4F74 | at4FA8 | at4FAF | at4FB6
  | at4FBD | at4FC8 | at4FCF | at4FD6 | at4FF7 | at4FFE | at5003 | at5033
  | at503A | at5044 | at504E | at505C | at5066 | at5070 | at50A4 | at50AC
  | at50B4 | at50BC | at5137 | at513F | at5148 | at5151 | at515A | at5163
  | at5171 | at5185 | at51B3 | at51BE | at51D0 | at51E1 | at51F1 | at5201
  | at5211 | at5221 | at5376 | at5394 | at53B2 | at53CA | at53EE | at5414
  | at5436 | at544C | at5478 | at5482 | at548D | at5498 | at54A3 | at54AE
  | at54B9 | at54C4 | at5584 | at55A5 | at55B9 | at55D2 | at55EA | at5609
  | at561B | at5741 | at574C | at5758 | at5764 | at5770 | at577C | at5788
  | at5794 | at5892 | at5897 | at589C | at58A1 | at58F6 | at58FB | at5900
  | at5905 | at66DB | at66E2 | at66E7 | at6732 | at6737 | at6740 | at6747
  | at6752 | at6759 | at6760 | at6787 | at678E | at6793 | at67CF | at67D7
  | at67E2 | at67ED | at67FC | at6807 | at6812 | at683A | at6844 | at684C
  | at688C | at6896 | at68A0 | at68AA | at68B8 | at68C2 | at68CC | at6902
  | at690A | at6912 | at691A | at699A | at69A3 | at69AC | at69B5 | at69BE
  | at69C7 | at69D5 | at69F5 | at6A25 | at6A31 | at6A43 | at6A54 | at6A64
  | at6A74 | at6A84 | at6A94 | at6BEC | at6C0B | at6C29 | at6C41 | at6C65
  | at6C8B | at6CAD | at6CC3 | at6CF1 | at6CFC | at6D07 | at6D12 | at6D1D
  | at6D28 | at6D33 | at6D3E | at6E08 | at6E2D | at6E41 | at6E58 | at6E70
  | at6E8F | at6EA1 | at6FCA | at6FD6 | at6FE2 | at6FEE | at6FFA | at7006
  | at7012 | at701E | at9A8C | at9BE2 | at9C66 | at9CEA | at9D6E | at9EA1
  | at9EBC | at9EEE | at9EF1 | at9F0D | at9F10 | at9F31 | at9F34 | atA38B
  | atA3C1 | atA459 | atA47D | atA4FC | atA51B | atA590 | atA5AE

def MemoryCut.row : MemoryCut → Nat × CutEncoding
  | .at1929 => (0x1929, .rotate { am := (.sib 4 none 0 (.d8 0x17)) })
  | .at1A15 => (0x1a15, .rotate { am := (.sib 4 none 0 (.d8 0x17)) })
  | .at1A52 => (0x1a52, .byteStore 7 { am := (.sib 4 none 0 (.d8 0x1e)) })
  | .at1D49 => (0x1d49, .rotate { am := (.sib 4 none 0 (.d8 0x17)) })
  | .at1E35 => (0x1e35, .rotate { am := (.sib 4 none 0 (.d8 0x17)) })
  | .at1E72 => (0x1e72, .byteStore 7 { am := (.sib 4 none 0 (.d8 0x1e)) })
  | .at403F => (0x403f, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at40A8 => (0x40a8, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at4112 => (0x4112, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at417C => (0x417c, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at41E6 => (0x41e6, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at4250 => (0x4250, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at42BA => (0x42ba, .xorHigh 2 { am := (.sib 7 (some 9) 1 .none) })
  | .at4318 => (0x4318, .xorLow 0 { am := (.sib 7 (some 9) 1 .none) })
  | .at4446 => (0x4446, .notIndexed { am := (.sib 4 (some 15) 1 (.d8 0x18)) })
  | .at444C => (0x444c, .notIndexed { am := (.sib 4 (some 15) 1 (.d8 0x1a)) })
  | .at4452 => (0x4452, .notIndexed { am := (.sib 4 (some 15) 1 (.d8 0x22)) })
  | .at4458 => (0x4458, .notIndexed { am := (.sib 4 (some 15) 1 (.d8 0x24)) })
  | .at4F67 => (0x4f67, .notPlain { am := (.sib 4 none 0 (.d8 0x1a)) })
  | .at4F6F => (0x4f6f, .notPlain { am := (.sib 4 none 0 (.d8 0x22)) })
  | .at4F74 => (0x4f74, .notPlain { am := (.sib 4 none 0 (.d8 0x24)) })
  | .at4FA8 => (0x4fa8, .notPlain { am := (.sib 4 none 0 (.d8 0x3a)) })
  | .at4FAF => (0x4faf, .notPlain { am := (.sib 4 none 0 (.d8 0x42)) })
  | .at4FB6 => (0x4fb6, .notPlain { am := (.sib 4 none 0 (.d8 0x44)) })
  | .at4FBD => (0x4fbd, .notPlain { am := (.sib 4 none 0 (.d8 0x48)) })
  | .at4FC8 => (0x4fc8, .notPlain { am := (.sib 4 none 0 (.d8 0x4a)) })
  | .at4FCF => (0x4fcf, .notPlain { am := (.sib 4 none 0 (.d8 0x52)) })
  | .at4FD6 => (0x4fd6, .notPlain { am := (.sib 4 none 0 (.d8 0x54)) })
  | .at4FF7 => (0x4ff7, .notPlain { am := (.sib 4 none 0 (.d8 0x5a)) })
  | .at4FFE => (0x4ffe, .notPlain { am := (.sib 4 none 0 (.d8 0x62)) })
  | .at5003 => (0x5003, .notPlain { am := (.sib 4 none 0 (.d8 0x64)) })
  | .at5033 => (0x5033, .notPlain { am := (.sib 4 none 0 (.d8 0x7a)) })
  | .at503A => (0x503a, .notPlain { am := (.sib 4 none 0 (.d32 0x82)) })
  | .at5044 => (0x5044, .notPlain { am := (.sib 4 none 0 (.d32 0x84)) })
  | .at504E => (0x504e, .notPlain { am := (.sib 4 none 0 (.d32 0x88)) })
  | .at505C => (0x505c, .notPlain { am := (.sib 4 none 0 (.d32 0x8a)) })
  | .at5066 => (0x5066, .notPlain { am := (.sib 4 none 0 (.d32 0x92)) })
  | .at5070 => (0x5070, .notPlain { am := (.sib 4 none 0 (.d32 0x94)) })
  | .at50A4 => (0x50a4, .notPlain { am := (.sib 4 none 0 (.d32 0xa8)) })
  | .at50AC => (0x50ac, .notPlain { am := (.sib 4 none 0 (.d32 0xaa)) })
  | .at50B4 => (0x50b4, .notPlain { am := (.sib 4 none 0 (.d32 0xb2)) })
  | .at50BC => (0x50bc, .notPlain { am := (.sib 4 none 0 (.d32 0xb4)) })
  | .at5137 => (0x5137, .xorStore { am := (.sib 4 none 0 .none) })
  | .at513F => (0x513f, .xorStore { am := (.sib 4 none 0 (.d8 0x2)) })
  | .at5148 => (0x5148, .xorStore { am := (.sib 4 none 0 (.d8 0x4)) })
  | .at5151 => (0x5151, .xorStore { am := (.sib 4 none 0 (.d8 0x6)) })
  | .at515A => (0x515a, .xorStore { am := (.sib 4 none 0 (.d8 0x8)) })
  | .at5163 => (0x5163, .xorStore { am := (.sib 4 none 0 (.d8 0xa)) })
  | .at5171 => (0x5171, .xorStore { am := (.sib 4 none 0 (.d8 0xc)) })
  | .at5185 => (0x5185, .xorLow 0 { am := (.sib 3 (some 12) 1 (.d8 0xe)) })
  | .at51B3 => (0x51b3, .xorHigh 2 { am := (.sib 3 (some 12) 1 (.d8 0x10)) })
  | .at51BE => (0x51be, .xorHigh 1 { am := (.sib 3 (some 12) 1 (.d8 0x12)) })
  | .at51D0 => (0x51d0, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x14)) })
  | .at51E1 => (0x51e1, .xorLow 7 { am := (.sib 3 (some 12) 1 (.d8 0x16)) })
  | .at51F1 => (0x51f1, .xorLow 6 { am := (.sib 3 (some 12) 1 (.d8 0x18)) })
  | .at5201 => (0x5201, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x1a)) })
  | .at5211 => (0x5211, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x1c)) })
  | .at5221 => (0x5221, .xorLow 0 { am := (.sib 3 (some 12) 1 (.d8 0x1e)) })
  | .at5376 => (0x5376, .xorHigh 2 { am := (.sib 3 (some 12) 1 (.d8 0x20)) })
  | .at5394 => (0x5394, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x22)) })
  | .at53B2 => (0x53b2, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x24)) })
  | .at53CA => (0x53ca, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x26)) })
  | .at53EE => (0x53ee, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x28)) })
  | .at5414 => (0x5414, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x2a)) })
  | .at5436 => (0x5436, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x2c)) })
  | .at544C => (0x544c, .xorHigh 6 { am := (.sib 3 (some 12) 1 (.d8 0x2e)) })
  | .at5478 => (0x5478, .xorStore { am := (.sib 4 none 0 .none) })
  | .at5482 => (0x5482, .xorStore { am := (.sib 4 none 0 (.d8 0x2)) })
  | .at548D => (0x548d, .xorStore { am := (.sib 4 none 0 (.d8 0x4)) })
  | .at5498 => (0x5498, .xorStore { am := (.sib 4 none 0 (.d8 0x6)) })
  | .at54A3 => (0x54a3, .xorStore { am := (.sib 4 none 0 (.d8 0x8)) })
  | .at54AE => (0x54ae, .xorStore { am := (.sib 4 none 0 (.d8 0xa)) })
  | .at54B9 => (0x54b9, .xorStore { am := (.sib 4 none 0 (.d8 0xc)) })
  | .at54C4 => (0x54c4, .xorStore { am := (.sib 4 none 0 (.d8 0xe)) })
  | .at5584 => (0x5584, .xorLow 7 { am := (.sib 3 (some 12) 1 (.d8 0x40)) })
  | .at55A5 => (0x55a5, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x42)) })
  | .at55B9 => (0x55b9, .xorHigh 5 { am := (.sib 3 (some 12) 1 (.d8 0x44)) })
  | .at55D2 => (0x55d2, .xorHigh 7 { am := (.sib 3 (some 12) 1 (.d8 0x46)) })
  | .at55EA => (0x55ea, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x48)) })
  | .at5609 => (0x5609, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x4a)) })
  | .at561B => (0x561b, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x4c)) })
  | .at5741 => (0x5741, .xorStore { am := (.sib 4 none 0 .none) })
  | .at574C => (0x574c, .xorStore { am := (.sib 4 none 0 (.d8 0x2)) })
  | .at5758 => (0x5758, .xorStore { am := (.sib 4 none 0 (.d8 0x4)) })
  | .at5764 => (0x5764, .xorStore { am := (.sib 4 none 0 (.d8 0x6)) })
  | .at5770 => (0x5770, .xorStore { am := (.sib 4 none 0 (.d8 0x8)) })
  | .at577C => (0x577c, .xorStore { am := (.sib 4 none 0 (.d8 0xa)) })
  | .at5788 => (0x5788, .xorStore { am := (.sib 4 none 0 (.d8 0xc)) })
  | .at5794 => (0x5794, .xorStore { am := (.sib 4 none 0 (.d8 0xe)) })
  | .at5892 => (0x5892, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0xc)) })
  | .at5897 => (0x5897, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0xe)) })
  | .at589C => (0x589c, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0x16)) })
  | .at58A1 => (0x58a1, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0x18)) })
  | .at58F6 => (0x58f6, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0x1c)) })
  | .at58FB => (0x58fb, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0x1e)) })
  | .at5900 => (0x5900, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0x26)) })
  | .at5905 => (0x5905, .notPlain { am := (.sib 4 (some 3) 0 (.d8 0x28)) })
  | .at66DB => (0x66db, .notPlain { am := (.sib 4 none 0 (.d8 0x1e)) })
  | .at66E2 => (0x66e2, .notPlain { am := (.sib 4 none 0 (.d8 0x26)) })
  | .at66E7 => (0x66e7, .notPlain { am := (.sib 4 none 0 (.d8 0x28)) })
  | .at6732 => (0x6732, .notPlain { am := (.sib 4 none 0 (.d8 0x3e)) })
  | .at6737 => (0x6737, .notPlain { am := (.sib 4 none 0 (.d8 0x46)) })
  | .at6740 => (0x6740, .notPlain { am := (.sib 4 none 0 (.d8 0x48)) })
  | .at6747 => (0x6747, .notPlain { am := (.sib 4 none 0 (.d8 0x4c)) })
  | .at6752 => (0x6752, .notPlain { am := (.sib 4 none 0 (.d8 0x4e)) })
  | .at6759 => (0x6759, .notPlain { am := (.sib 4 none 0 (.d8 0x56)) })
  | .at6760 => (0x6760, .notPlain { am := (.sib 4 none 0 (.d8 0x58)) })
  | .at6787 => (0x6787, .notPlain { am := (.sib 4 none 0 (.d8 0x5e)) })
  | .at678E => (0x678e, .notPlain { am := (.sib 4 none 0 (.d8 0x66)) })
  | .at6793 => (0x6793, .notPlain { am := (.sib 4 none 0 (.d8 0x68)) })
  | .at67CF => (0x67cf, .notPlain { am := (.sib 4 none 0 (.d8 0x7e)) })
  | .at67D7 => (0x67d7, .notPlain { am := (.sib 4 none 0 (.d32 0x86)) })
  | .at67E2 => (0x67e2, .notPlain { am := (.sib 4 none 0 (.d32 0x88)) })
  | .at67ED => (0x67ed, .notPlain { am := (.sib 4 none 0 (.d32 0x8c)) })
  | .at67FC => (0x67fc, .notPlain { am := (.sib 4 none 0 (.d32 0x8e)) })
  | .at6807 => (0x6807, .notPlain { am := (.sib 4 none 0 (.d32 0x96)) })
  | .at6812 => (0x6812, .notPlain { am := (.sib 4 none 0 (.d32 0x98)) })
  | .at683A => (0x683a, .notPlain { am := (.sib 4 none 0 (.d32 0x9e)) })
  | .at6844 => (0x6844, .notPlain { am := (.sib 4 none 0 (.d32 0xa6)) })
  | .at684C => (0x684c, .notPlain { am := (.sib 4 none 0 (.d32 0xa8)) })
  | .at688C => (0x688c, .notPlain { am := (.sib 4 none 0 (.d32 0xbe)) })
  | .at6896 => (0x6896, .notPlain { am := (.sib 4 none 0 (.d32 0xc6)) })
  | .at68A0 => (0x68a0, .notPlain { am := (.sib 4 none 0 (.d32 0xc8)) })
  | .at68AA => (0x68aa, .notPlain { am := (.sib 4 none 0 (.d32 0xcc)) })
  | .at68B8 => (0x68b8, .notPlain { am := (.sib 4 none 0 (.d32 0xce)) })
  | .at68C2 => (0x68c2, .notPlain { am := (.sib 4 none 0 (.d32 0xd6)) })
  | .at68CC => (0x68cc, .notPlain { am := (.sib 4 none 0 (.d32 0xd8)) })
  | .at6902 => (0x6902, .notPlain { am := (.sib 4 none 0 (.d32 0xec)) })
  | .at690A => (0x690a, .notPlain { am := (.sib 4 none 0 (.d32 0xee)) })
  | .at6912 => (0x6912, .notPlain { am := (.sib 4 none 0 (.d32 0xf6)) })
  | .at691A => (0x691a, .notPlain { am := (.sib 4 none 0 (.d32 0xf8)) })
  | .at699A => (0x699a, .xorStore { am := (.sib 4 none 0 (.d8 0x8)) })
  | .at69A3 => (0x69a3, .xorStore { am := (.sib 4 none 0 (.d8 0xa)) })
  | .at69AC => (0x69ac, .xorStore { am := (.sib 4 none 0 (.d8 0xc)) })
  | .at69B5 => (0x69b5, .xorStore { am := (.sib 4 none 0 (.d8 0xe)) })
  | .at69BE => (0x69be, .xorStore { am := (.sib 4 none 0 (.d8 0x10)) })
  | .at69C7 => (0x69c7, .xorStore { am := (.sib 4 none 0 (.d8 0x12)) })
  | .at69D5 => (0x69d5, .xorStore { am := (.sib 4 none 0 (.d8 0x14)) })
  | .at69F5 => (0x69f5, .xorLow 0 { am := (.sib 3 (some 12) 1 .none) })
  | .at6A25 => (0x6a25, .xorHigh 2 { am := (.sib 3 (some 12) 1 (.d8 0x2)) })
  | .at6A31 => (0x6a31, .xorHigh 1 { am := (.sib 3 (some 12) 1 (.d8 0x4)) })
  | .at6A43 => (0x6a43, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x6)) })
  | .at6A54 => (0x6a54, .xorLow 7 { am := (.sib 3 (some 12) 1 (.d8 0x8)) })
  | .at6A64 => (0x6a64, .xorLow 6 { am := (.sib 3 (some 12) 1 (.d8 0xa)) })
  | .at6A74 => (0x6a74, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0xc)) })
  | .at6A84 => (0x6a84, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0xe)) })
  | .at6A94 => (0x6a94, .xorLow 0 { am := (.sib 3 (some 12) 1 (.d8 0x10)) })
  | .at6BEC => (0x6bec, .xorHigh 2 { am := (.sib 3 (some 12) 1 (.d8 0x12)) })
  | .at6C0B => (0x6c0b, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x14)) })
  | .at6C29 => (0x6c29, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x16)) })
  | .at6C41 => (0x6c41, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x18)) })
  | .at6C65 => (0x6c65, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x1a)) })
  | .at6C8B => (0x6c8b, .xorLow 2 { am := (.sib 3 (some 12) 1 (.d8 0x1c)) })
  | .at6CAD => (0x6cad, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x1e)) })
  | .at6CC3 => (0x6cc3, .xorHigh 6 { am := (.sib 3 (some 12) 1 (.d8 0x20)) })
  | .at6CF1 => (0x6cf1, .xorStore { am := (.sib 4 none 0 (.d8 0x8)) })
  | .at6CFC => (0x6cfc, .xorStore { am := (.sib 4 none 0 (.d8 0xa)) })
  | .at6D07 => (0x6d07, .xorStore { am := (.sib 4 none 0 (.d8 0xc)) })
  | .at6D12 => (0x6d12, .xorStore { am := (.sib 4 none 0 (.d8 0xe)) })
  | .at6D1D => (0x6d1d, .xorStore { am := (.sib 4 none 0 (.d8 0x10)) })
  | .at6D28 => (0x6d28, .xorStore { am := (.sib 4 none 0 (.d8 0x12)) })
  | .at6D33 => (0x6d33, .xorStore { am := (.sib 4 none 0 (.d8 0x14)) })
  | .at6D3E => (0x6d3e, .xorStore { am := (.sib 4 none 0 (.d8 0x16)) })
  | .at6E08 => (0x6e08, .xorLow 7 { am := (.sib 3 (some 12) 1 (.d8 0x32)) })
  | .at6E2D => (0x6e2d, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x34)) })
  | .at6E41 => (0x6e41, .xorHigh 5 { am := (.sib 3 (some 12) 1 (.d8 0x36)) })
  | .at6E58 => (0x6e58, .xorHigh 7 { am := (.sib 3 (some 12) 1 (.d8 0x38)) })
  | .at6E70 => (0x6e70, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x3a)) })
  | .at6E8F => (0x6e8f, .xorLow 1 { am := (.sib 3 (some 12) 1 (.d8 0x3c)) })
  | .at6EA1 => (0x6ea1, .xorHigh 0 { am := (.sib 3 (some 12) 1 (.d8 0x3e)) })
  | .at6FCA => (0x6fca, .xorStore { am := (.sib 4 none 0 (.d8 0x8)) })
  | .at6FD6 => (0x6fd6, .xorStore { am := (.sib 4 none 0 (.d8 0xa)) })
  | .at6FE2 => (0x6fe2, .xorStore { am := (.sib 4 none 0 (.d8 0xc)) })
  | .at6FEE => (0x6fee, .xorStore { am := (.sib 4 none 0 (.d8 0xe)) })
  | .at6FFA => (0x6ffa, .xorStore { am := (.sib 4 none 0 (.d8 0x10)) })
  | .at7006 => (0x7006, .xorStore { am := (.sib 4 none 0 (.d8 0x12)) })
  | .at7012 => (0x7012, .xorStore { am := (.sib 4 none 0 (.d8 0x14)) })
  | .at701E => (0x701e, .xorStore { am := (.sib 4 none 0 (.d8 0x16)) })
  | .at9A8C => (0x9a8c, .rotate { am := (.sib 4 none 0 (.d8 0xf)) })
  | .at9BE2 => (0x9be2, .rotate { am := (.sib 4 none 0 (.d8 0xf)) })
  | .at9C66 => (0x9c66, .rotate { am := (.sib 4 none 0 (.d8 0x1f)) })
  | .at9CEA => (0x9cea, .rotate { am := (.sib 4 none 0 (.d8 0x2f)) })
  | .at9D6E => (0x9d6e, .rotate { am := (.sib 4 none 0 (.d8 0x3f)) })
  | .at9EA1 => (0x9ea1, .byteStore 4 { am := (.base 7 (.d8 0x2)) })
  | .at9EBC => (0x9ebc, .byteStore 5 { am := (.base 7 (.d8 0x3)) })
  | .at9EEE => (0x9eee, .byteStore 5 { am := (.base 7 (.d8 0x6)) })
  | .at9EF1 => (0x9ef1, .byteStore 4 { am := (.base 7 (.d8 0x7)) })
  | .at9F0D => (0x9f0d, .byteStore 4 { am := (.base 7 (.d8 0xa)) })
  | .at9F10 => (0x9f10, .byteStore 7 { am := (.base 7 (.d8 0xb)) })
  | .at9F31 => (0x9f31, .byteStore 4 { am := (.base 7 (.d8 0xe)) })
  | .at9F34 => (0x9f34, .byteStore 5 { am := (.base 7 (.d8 0xf)) })
  | .atA38B => (0xa38b, .byteStore 5 { am := (.base 7 (.d8 0x8)) })
  | .atA3C1 => (0xa3c1, .byteStore 7 { am := (.base 7 (.d8 0xc)) })
  | .atA459 => (0xa459, .byteStore 7 { am := (.base 7 (.d8 0x18)) })
  | .atA47D => (0xa47d, .byteStore 5 { am := (.base 7 (.d8 0x1c)) })
  | .atA4FC => (0xa4fc, .byteStore 5 { am := (.base 7 (.d8 0x28)) })
  | .atA51B => (0xa51b, .byteStore 6 { am := (.base 7 (.d8 0x2c)) })
  | .atA590 => (0xa590, .byteStore 5 { am := (.base 7 (.d8 0x38)) })
  | .atA5AE => (0xa5ae, .byteStore 4 { am := (.base 7 (.d8 0x3c)) })

def MemoryCut.offset (c : MemoryCut) : Nat := c.row.1

def MemoryCut.encoding (c : MemoryCut) : CutEncoding := c.row.2

/-- The bytes and live address guard are indexed by the same evaluated instruction effect. -/
structure MemoryRule (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (p : BitVec 64) where
  bytes : List UInt8
  guard : X86.State σ → Prop
  effect : X86.State σ → Effect
  step : StepEffect guard (codeRange p bytes) effect
  exactWrites : StepExact guard (codeRange p bytes) effect

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

/-- The polymorphic instruction rules use the same encoding and operand mode on
bare RAM and on a process for any oracle inputs. -/
def CutEncoding.ruleAt (form : CutEncoding) (p : BitVec 64) : MemoryRule σ p :=
  match form with
  | .rotate m =>
    ⟨0x66 :: 0xc1 :: m.am.modrm 0 :: m.am.tail ++ [8], _, _,
      rol_m16_imm8_effect_step_data p m.am m.valid m.indexBit m.baseBit 8,
      rol_m16_imm8_effect_exact_data p m.am m.valid m.indexBit m.baseBit 8⟩
  | .notPlain m =>
    ⟨0x66 :: 0xf7 :: m.am.modrm 2 :: m.am.tail, _, _,
      not_m16_effect_step_data p m.am m.valid m.indexBit m.baseBit,
      not_m16_effect_exact_data p m.am m.valid m.indexBit m.baseBit⟩
  | .xorStore m =>
    ⟨0x66 :: 0x31 :: m.am.modrm 0 :: m.am.tail, _, _,
      xor_m16_r16_effect_step_data p 0 m.am m.valid m.indexBit m.baseBit,
      xor_m16_r16_effect_exact_data p 0 m.am m.valid m.indexBit m.baseBit⟩
  | .notIndexed m =>
    ⟨0x66 :: 0x42 :: 0xf7 :: m.am.modrm 2 :: m.am.tail, _, _,
      not_m16_rex_effect_step_data p 0x42 (by unfold RexNoWPrefix; decide) m.am m.valid m.indexBit.symm m.baseBit.symm,
      not_m16_rex_effect_exact_data p 0x42 (by unfold RexNoWPrefix; decide) m.am m.valid m.indexBit.symm m.baseBit.symm⟩
  | .xorLow r m =>
    ⟨0x66 :: 0x42 :: 0x33 :: m.am.modrm r :: m.am.tail, _, _,
      xor_r16_m16_rex_effect_step_data p 0x42 (by unfold RexNoWPrefix; decide) r m.am m.valid m.indexBit.symm m.baseBit.symm,
      xor_r16_m16_rex_effect_exact_data p 0x42 (by unfold RexNoWPrefix; decide) r m.am m.valid m.indexBit.symm m.baseBit.symm⟩
  | .xorHigh r m =>
    ⟨0x66 :: 0x46 :: 0x33 :: m.am.modrm r :: m.am.tail, _, _,
      xor_r16_m16_rex_effect_step_data p 0x46 (by unfold RexNoWPrefix; decide) r m.am m.valid m.indexBit.symm m.baseBit.symm,
      xor_r16_m16_rex_effect_exact_data p 0x46 (by unfold RexNoWPrefix; decide) r m.am m.valid m.indexBit.symm m.baseBit.symm⟩
  | .byteStore src m =>
    let rules := byteStore_rules (σ := σ) p src m.am m.valid m.indexBit m.baseBit
    ⟨0x88 :: m.am.modrm src :: m.am.tail, _, _, rules.1, rules.2⟩

def MemoryCut.ruleAt (c : MemoryCut) (p : BitVec 64) : MemoryRule σ p := c.encoding.ruleAt p

theorem CutEncoding.rule_bytes (form : CutEncoding) (p : BitVec 64) :
    (form.ruleAt (σ := σ) p).bytes = form.bytes := by cases form <;> rfl

set_option maxHeartbeats 0 in
/-- Both the length witness and the released operand bytes match the bytes of the
generic instruction proof. -/
theorem MemoryCut.site (c : MemoryCut) :
    aesText.Site (aesText.base + c.offset) (c.ruleAt (σ := σ) (BitVec.ofNat 64 (aesText.base + c.offset))).bytes := by
  rw [MemoryCut.ruleAt, CutEncoding.rule_bytes]
  refine ⟨c.offset, ?_, rfl, ?_, ?_⟩ <;> cases c <;> decide +kernel

end ProvableZdr.Gate.CryptoBridge.AesGcm
