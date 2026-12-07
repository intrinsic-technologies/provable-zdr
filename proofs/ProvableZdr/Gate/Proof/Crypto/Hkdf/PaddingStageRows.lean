import Hkdf.Proofs.Common.StreamPadding.Stages.Copy
import Hkdf.Proofs.Common.StreamPadding.Stages.ZeroLength
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.StreamPadding
attribute [local instance] bodyBindings

theorem copiesRegistered (last : Bool) : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    (Stages.copyRows .key last) := by
  cases last <;> check_block_rows Stages.copyRows

theorem zerosRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? (Stages.zeroRows .key) := by
  check_block_rows Stages.zeroRows

theorem lengthRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? (Stages.lengthRows .key) := by
  check_block_rows Stages.lengthRows

theorem firstCopy (pc) (member : pc ∈ (Stages.copyRows .key false).map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 168 pc := by
  change pc ∈ [0x20016482,0x20016487,0x2001648f,0x20016494,0x2001649c,0x200164a1,0x200164a9,0x200164ae,0x200164b6,0x200164bb,0x200164c3,0x200164c8,0x200164d0,0x200164d5,0x200164da,0x200164e2,0x200164ea,0x200164f2,0x200164f7] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x20016482,5,.sib 4 none 0 (.d8 120),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 120 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016487) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2001648f,5,.sib 4 none 0 (.d8 112),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 112 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016494) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2001649c,5,.sib 4 none 0 (.d8 104),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 104 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164a1) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x200164a9,5,.sib 4 none 0 (.d8 96),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 96 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164ae) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x200164b6,5,.sib 4 none 0 (.d8 88),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 88 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164bb) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x200164c3,5,.sib 4 none 0 (.d8 80),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 80 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164c8) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x200164d0,5,.sib 4 none 0 (.d8 64),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 64 (by decide) (fun _ => rfl)
  · exact .load ⟨0x200164d5,5,.sib 4 none 0 (.d8 72),64,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 72 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164da) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164e2) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x200164f2) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200164f7) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200164fa) (action := .keep) (by check_register_row) (fun _ h => h)

theorem firstCopyStack (pc) (member : pc ∈ (Stages.copyRows .key false).map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x20016482,0x20016487,0x2001648f,0x20016494,0x2001649c,0x200164a1,0x200164a9,0x200164ae,0x200164b6,0x200164bb,0x200164c3,0x200164c8,0x200164d0,0x200164d5,0x200164da,0x200164e2,0x200164ea,0x200164f2,0x200164f7] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

theorem lastCopy (pc) (member : pc ∈ (Stages.copyRows .key true).map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 168 pc := by
  change pc ∈ [0x20016551,0x20016559,0x2001655e,0x20016566,0x2001656b,0x20016573,0x20016578,0x20016580,0x20016585,0x2001658d,0x20016592,0x2001659a,0x2001659f,0x200165a4,0x200165ac,0x200165b4,0x200165bc,0x200165c1] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016551) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x20016559,5,.sib 4 none 0 (.d8 112),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 112 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001655e) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x20016566,5,.sib 4 none 0 (.d8 104),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 104 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001656b) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x20016573,5,.sib 4 none 0 (.d8 96),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 96 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016578) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x20016580,5,.sib 4 none 0 (.d8 88),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 88 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016585) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2001658d,5,.sib 4 none 0 (.d8 80),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 80 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016592) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2001659a,5,.sib 4 none 0 (.d8 64),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 64 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2001659f,5,.sib 4 none 0 (.d8 72),64,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 72 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200165a4) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200165ac) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x200165bc) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200165c1) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200165c4) (action := .keep) (by check_register_row) (fun _ h => h)

theorem lastCopyStack (pc) (member : pc ∈ (Stages.copyRows .key true).map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x20016551,0x20016559,0x2001655e,0x20016566,0x2001656b,0x20016573,0x20016578,0x20016580,0x20016585,0x2001658d,0x20016592,0x2001659a,0x2001659f,0x200165a4,0x200165ac,0x200165b4,0x200165bc,0x200165c1] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

theorem clearTail (pc) (member : pc ∈ (Stages.zeroRows .key).map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 168 pc := by
  change pc ∈ [0x200164ff,0x20016508,0x20016511,0x2001651a,0x20016523,0x2001652c,0x20016535] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x200164ff) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016508) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016511) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001651a) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016523) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001652c) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016535) (by decide)
    exact .move x val reg ip op

theorem clearTailStack (pc) (member : pc ∈ (Stages.zeroRows .key).map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x200164ff,0x20016508,0x20016511,0x2001651a,0x20016523,0x2001652c,0x20016535] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
