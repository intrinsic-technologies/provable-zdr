import ProvableZdr.Gate.CryptoBridge.Walk.IndirectCall
import X86Proofs.Lift.Lockstep

namespace ProvableZdr.Gate.CryptoBridge.IndirectCall
open Proof Proof.Crypto

structure Site where
  pc : BitVec 64
  disp : BitVec 32
  target : BitVec 64
  deriving DecidableEq

def Site.Checked {text} (s : Site) (table : BodyTable text) (im : CryptoImage) : Prop :=
  Registered table s.pc s.disp ∧ MeasuredWord im (slot s.pc s.disp) s.target ∧
    (table.lookup s.target.toNat).isSome

private theorem p256Word_2044e8 : MeasuredWord .p256 0x2044e8 0x11aeed :=
  MeasuredWord.p256 (off := 0x224e8) (by decide +kernel) (by decide) (by decide +kernel)

private theorem p256Word_2044f8 : MeasuredWord .p256 0x2044f8 0x11c930 :=
  MeasuredWord.p256 (off := 0x224f8) (by decide +kernel) (by decide) (by decide +kernel)

private theorem p256Word_204510 : MeasuredWord .p256 0x204510 0x11b000 :=
  MeasuredWord.p256 (off := 0x22510) (by decide +kernel) (by decide) (by decide +kernel)

private theorem p256Word_204520 : MeasuredWord .p256 0x204520 0x119fc0 :=
  MeasuredWord.p256 (off := 0x22520) (by decide +kernel) (by decide) (by decide +kernel)

private theorem p256Word_204530 : MeasuredWord .p256 0x204530 0x11b030 :=
  MeasuredWord.p256 (off := 0x22530) (by decide +kernel) (by decide) (by decide +kernel)

private theorem p256Word_204550 : MeasuredWord .p256 0x204550 0x11c810 :=
  MeasuredWord.p256 (off := 0x22550) (by decide +kernel) (by decide) (by decide +kernel)

private theorem p256Word_204560 : MeasuredWord .p256 0x204560 0x109ab0 :=
  MeasuredWord.p256 (off := 0x22560) (by decide +kernel) (by decide) (by decide +kernel)

def p256Sites : List Site :=
  [⟨0x10031c, 0x1041d6, 0x11c930⟩,
   ⟨0x1018cd, 0x102c25, 0x11c930⟩,
   ⟨0x102025, 0x1024cd, 0x11c930⟩,
   ⟨0x106a23, 0xfdb27, 0x11c810⟩,
   ⟨0x106a37, 0xfdabb, 0x11c930⟩,
   ⟨0x10ba79, 0xf8a79, 0x11c930⟩,
   ⟨0x10e54c, 0xf5ffe, 0x11c810⟩,
   ⟨0x10e55b, 0xf5f97, 0x11c930⟩,
   ⟨0x10e932, 0xf5bc0, 0x11c930⟩,
   ⟨0x1111db, 0xf3317, 0x11c930⟩,
   ⟨0x1153ce, 0xef124, 0x11c930⟩,
   ⟨0x11912b, 0xeb3c7, 0x11c930⟩,
   ⟨0x11992c, 0xeabb6, 0x11aeed⟩,
   ⟨0x11a0a3, 0xea487, 0x11b030⟩,
   ⟨0x11a668, 0xe9ec2, 0x11b030⟩,
   ⟨0x11adfe, 0xe970c, 0x11b000⟩,
   ⟨0x11ae7c, 0xe968e, 0x11b000⟩,
   ⟨0x11aeb9, 0xe9651, 0x11b000⟩,
   ⟨0x11af75, 0xe9595, 0x11b000⟩,
   ⟨0x11afd5, 0xe9535, 0x11b000⟩,
   ⟨0x11afec, 0xe951e, 0x11b000⟩,
   ⟨0x11b026, 0xe9534, 0x109ab0⟩,
   ⟨0x11b432, 0xe90d8, 0x11b000⟩,
   ⟨0x11b477, 0xe9093, 0x11b000⟩,
   ⟨0x11b4b2, 0xe9058, 0x11b000⟩,
   ⟨0x11bf2c, 0xe85ee, 0x119fc0⟩,
   ⟨0x11c228, 0xe82f2, 0x119fc0⟩]

theorem p256_checked {s : Site} (member : s ∈ p256Sites) : s.Checked P256Body.table .p256 := by
  simp only [p256Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨StackRow.register rfl rfl rfl, ?_, rfl⟩
  all_goals first | exact p256Word_2044e8 | exact p256Word_2044f8 | exact p256Word_204510 | exact p256Word_204520 | exact p256Word_204530 | exact p256Word_204550 | exact p256Word_204560


private theorem hkdfWord_21001318 : MeasuredWord .hkdf 0x21001318 0x2000dd60 :=
  MeasuredWord.hkdf (ro := 0x1318) (off := 0x49318) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem hkdfWord_21001320 : MeasuredWord .hkdf 0x21001320 0x2000d5f0 :=
  MeasuredWord.hkdf (ro := 0x1320) (off := 0x49320) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem hkdfWord_21001328 : MeasuredWord .hkdf 0x21001328 0x2000d620 :=
  MeasuredWord.hkdf (ro := 0x1328) (off := 0x49328) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem hkdfWord_21001338 : MeasuredWord .hkdf 0x21001338 0x2000dd10 :=
  MeasuredWord.hkdf (ro := 0x1338) (off := 0x49338) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem hkdfWord_21001340 : MeasuredWord .hkdf 0x21001340 0x20000000 :=
  MeasuredWord.hkdf (ro := 0x1340) (off := 0x49340) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

def hkdfSites : List Site :=
  [⟨0x20001739, 0xfffbd9, 0x2000dd60⟩,
   ⟨0x2000d1f8, 0xff412a, 0x2000d620⟩,
   ⟨0x2000d5dc, 0xff3d3e, 0x2000d5f0⟩,
   ⟨0x2000d616, 0xff3d24, 0x20000000⟩,
   ⟨0x2000ddad, 0xff3565, 0x2000dd60⟩,
   ⟨0x2000dde6, 0xff354c, 0x2000dd10⟩,
   ⟨0x2000f985, 0xff19ad, 0x2000dd10⟩,
   ⟨0x20016383, 0xfeaf8f, 0x2000dd60⟩,
   ⟨0x2001642c, 0xfeaee6, 0x2000dd60⟩,
   ⟨0x20016472, 0xfeaec0, 0x2000dd10⟩]

theorem hkdf_checked {s : Site} (member : s ∈ hkdfSites) : s.Checked HkdfBody.table .hkdf := by
  simp only [hkdfSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨StackRow.register rfl rfl rfl, ?_, rfl⟩
  all_goals first | exact hkdfWord_21001318 | exact hkdfWord_21001320 | exact hkdfWord_21001328 | exact hkdfWord_21001338 | exact hkdfWord_21001340


end ProvableZdr.Gate.CryptoBridge.IndirectCall
