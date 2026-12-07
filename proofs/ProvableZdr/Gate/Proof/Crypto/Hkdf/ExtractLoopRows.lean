import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractFrame
import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisterCall

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Loop
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A shift by six defines ZF, the only flag either block-count branch reads. -/
def shiftFlag : StatusFlag → Prop | .ZF => True | _ => False

theorem r160d : RegisterEffect.Registered HkdfBody.table 0x2000160d 0x20001610 (.write GuardOp.live) := by check_register_row
theorem r1610 : RegisterEffect.Registered HkdfBody.table 0x20001610 0x20001617 .keep := by check_register_row
theorem r1620 : RegisterEffect.Registered HkdfBody.table 0x20001620 0x20001624 .keep := by check_register_row
theorem r1624 : RegisterEffect.Registered HkdfBody.table 0x20001624 0x20001628 (.write GuardOp.live) := by check_register_row
theorem r1628 : RegisterEffect.Registered HkdfBody.table 0x20001628 0x2000162b .keep := by check_register_row
theorem r162b : RegisterEffect.Registered HkdfBody.table 0x2000162b 0x2000162e .keep := by check_register_row
theorem r1631 : RegisterEffect.Registered HkdfBody.table 0x20001631 0x20001634 (.write GuardOp.live) := by check_register_row
theorem r1664 : RegisterEffect.Registered HkdfBody.table 0x20001664 0x20001669 .keep := by check_register_row
theorem r1669 : RegisterEffect.Registered HkdfBody.table 0x20001669 0x2000166c (.write GuardOp.live) := by check_register_row
theorem r166c : RegisterEffect.Registered HkdfBody.table 0x2000166c 0x2000166f .keep := by check_register_row
theorem r166f : RegisterEffect.Registered HkdfBody.table 0x2000166f 0x20001672 (.write GuardOp.live) := by check_register_row
theorem r1674 : RegisterEffect.Registered HkdfBody.table 0x20001674 0x20001677 (.write GuardOp.live) := by check_register_row
theorem r167d : RegisterEffect.Registered HkdfBody.table 0x2000167d 0x20001681 .keep := by check_register_row
theorem r1681 : RegisterEffect.Registered HkdfBody.table 0x20001681 0x20001685 .keep := by check_register_row
theorem r1685 : RegisterEffect.Registered HkdfBody.table 0x20001685 0x20001689 (.write GuardOp.live) := by check_register_row
theorem r1689 : RegisterEffect.Registered HkdfBody.table 0x20001689 0x2000168c .keep := by check_register_row
theorem r1697 : RegisterEffect.Registered HkdfBody.table 0x20001697 0x2000169c .keep := by check_register_row
theorem r169c : RegisterEffect.Registered HkdfBody.table 0x2000169c 0x200016a4 .keep := by check_register_row
theorem r16a4 : RegisterEffect.Registered HkdfBody.table 0x200016a4 0x200016a9 .keep := by check_register_row
theorem r16b6 : RegisterEffect.Registered HkdfBody.table 0x200016b6 0x200016b9 .keep := by check_register_row
theorem r16b9 : RegisterEffect.Registered HkdfBody.table 0x200016b9 0x200016bc .keep := by check_register_row
theorem r16bc : RegisterEffect.Registered HkdfBody.table 0x200016bc 0x200016c0 (.write shiftFlag) := by check_register_row
theorem r16ca : RegisterEffect.Registered HkdfBody.table 0x200016ca 0x200016d2 .keep := by check_register_row
theorem r16d2 : RegisterEffect.Registered HkdfBody.table 0x200016d2 0x200016d5 .keep := by check_register_row
theorem r16da : RegisterEffect.Registered HkdfBody.table 0x200016da 0x200016dd .keep := by check_register_row
theorem r16dd : RegisterEffect.Registered HkdfBody.table 0x200016dd 0x200016e7 .keep := by check_register_row
theorem r16e7 : RegisterEffect.Registered HkdfBody.table 0x200016e7 0x200016ea (.write GuardOp.live) := by check_register_row
theorem r16ea : RegisterEffect.Registered HkdfBody.table 0x200016ea 0x200016ed (.write GuardOp.live) := by check_register_row
theorem r16ed : RegisterEffect.Registered HkdfBody.table 0x200016ed 0x200016f0 (.write GuardOp.live) := by check_register_row
theorem r16f8 : RegisterEffect.Registered HkdfBody.table 0x200016f8 0x200016fd .keep := by check_register_row
theorem r16fd : RegisterEffect.Registered HkdfBody.table 0x200016fd 0x20001700 .keep := by check_register_row
theorem r1700 : RegisterEffect.Registered HkdfBody.table 0x20001700 0x20001703 .keep := by check_register_row
theorem r1716 : RegisterEffect.Registered HkdfBody.table 0x20001716 0x20001719 .keep := by check_register_row
theorem r1719 : RegisterEffect.Registered HkdfBody.table 0x20001719 0x2000171c .keep := by check_register_row
theorem r171c : RegisterEffect.Registered HkdfBody.table 0x2000171c 0x20001720 (.write shiftFlag) := by check_register_row

theorem b1607 : GuardOp.Registered HkdfBody.table 0x20001607 (.branch (.conditional 4) 6 0x117) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1617 : GuardOp.Registered HkdfBody.table 0x20001617 (.branch .jump 2 0x30) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1643 : GuardOp.Registered HkdfBody.table 0x20001643 (.branch (.conditional 4) 6 0xdb) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1672 : GuardOp.Registered HkdfBody.table 0x20001672 (.branch (.conditional 2) 2 0xffffffffffffffac) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1677 : GuardOp.Registered HkdfBody.table 0x20001677 (.branch (.conditional 4) 6 0x99) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b16c0 : GuardOp.Registered HkdfBody.table 0x200016c0 (.branch (.conditional 4) 2 0x18) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b170e : GuardOp.Registered HkdfBody.table 0x2000170e (.branch (.conditional 5) 6 0xffffffffffffff35) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1714 : GuardOp.Registered HkdfBody.table 0x20001714 (.branch .jump 2 0xe) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1720 : GuardOp.Registered HkdfBody.table 0x20001720 (.branch (.conditional 5) 2 0xffffffffffffffa0) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
theorem b1722 : GuardOp.Registered HkdfBody.table 0x20001722 (.branch .jump 2 0xffffffffffffffb6) :=
  GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl

abbrev l1649 : ScalarLoad := ⟨0x20001649,5,.sib 4 none 0 (.d8 0x68),64,0⟩
abbrev l164e : ScalarLoad := ⟨0x2000164e,4,.sib 0 (some 14) 3 .none,64,13⟩
abbrev l1652 : ScalarLoad := ⟨0x20001652,5,.sib 4 none 0 (.d8 0x70),64,0⟩
abbrev l1657 : ScalarLoad := ⟨0x20001657,4,.sib 0 (some 14) 3 .none,64,3⟩
abbrev l165b : ScalarLoad := ⟨0x2000165b,9,.sib 4 none 0 (.d32 0xb7),8,15⟩
theorem l1649Row : l1649.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
theorem l164eRow : l164e.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
theorem l1652Row : l1652.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
theorem l1657Row : l1657.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
theorem l165bRow : l165b.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

abbrev s1634 : ScalarStore := ⟨0x20001634,7,.sib 4 none 0 (.d32 0xb7),8,.move (.reg 3)⟩
abbrev s16ae : ScalarStore := ⟨0x200016ae,8,.sib 4 none 0 (.d32 0xb7),8,.move (.imm 0)⟩
abbrev s16f0 : ScalarStore := ⟨0x200016f0,8,.sib 4 none 0 (.d32 0xb7),8,.move (.reg 5)⟩
theorem s1634Row : s1634.Registered HkdfBody.table := ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
theorem s16aeRow : s16ae.Registered HkdfBody.table := ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
theorem s16f0Row : s16f0.Registered HkdfBody.table := ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
theorem c168fRow : (⟨0x2000168f,8,.sib 4 none 0 (.d32 0xd8),64,.increment⟩ : ScalarStore).Registered HkdfBody.table :=
  ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
theorem c16c2Row : (⟨0x200016c2,8,.sib 4 none 0 (.d32 0xd8),64,.add (.reg 2)⟩ : ScalarStore).Registered HkdfBody.table :=
  ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl

theorem call162e : RegisterCall.Registered 0x2000162e 0x20001631 12 := StackRow.register rfl rfl rfl
theorem call168c : RegisterCall.Registered 0x2000168c 0x2000168f 12 := StackRow.register rfl rfl rfl
theorem call1703 : RegisterCall.Registered 0x20001703 0x20001706 12 := StackRow.register rfl rfl rfl
theorem sha16a9 : StackPush.Registered HkdfBody.table 0x200016a9 0x200095c0 (.imm 0x200016ae) := StackPush.register rfl rfl rfl
theorem sha16d5 : StackPush.Registered HkdfBody.table 0x200016d5 0x200095c0 (.imm 0x200016da) := StackPush.register rfl rfl rfl

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Loop
