import Hkdf.Proofs.Common.StreamPadding.Stages.LoadMarkBranch
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.StreamPadding
attribute [local instance] bodyBindings

abbrev loadSites := Stages.loadRows .key
abbrev markSites := Stages.markRows .key

theorem loadsRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? loadSites := by
  check_block_rows Stages.loadRows

theorem marksRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? markSites := by
  check_block_rows Stages.markRows

local macro "check_logic_row" : tactic => `(tactic| (
  apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
  intro r
  refine ⟨_,rfl,?_⟩
  intro f hf
  cases f <;> first | rfl | exact (hf rfl).elim))

theorem loads (pc) (member : pc ∈ loadSites.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 168 pc := by
  change pc ∈ [0x20016442,0x2001644a,0x20016450,0x20016458,0x2001645b] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact .registers (next := 0x2001644a) (action := .keep) (by check_register_row) (fun _ h => h)
  · apply StackBlockRow.load ⟨0x2001644a,6,.sib 4 none 0 (.d8 127),8,12⟩ _ rfl 127 (by decide) (fun _ => rfl)
    apply ScalarLoad.register rfl ⟨rfl,rfl,?_,?_⟩ rfl
    all_goals funext s; apply congrArg _; first | rfl | simp [ScalarLoad.effect,ScalarLoad.addr,movzxR32M8Effect]
  · exact .load ⟨0x20016450,8,.sib 4 none 0 (.d32 160),64,13⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 160 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2001645b) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2001645f) (action := .write GuardOp.live) (by check_logic_row) (fun _ h => h)

theorem marks (pc) (member : pc ∈ markSites.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 168 pc := by
  change pc ∈ [0x2001645f,0x20016465,0x20016469,0x2001646d,0x2001646f] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001645f) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x20016469) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2001646d) (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  · exact .registers (next := 0x2001646f) (action := .write GuardOp.live) (by check_logic_row) (fun _ h => h)
  · exact .registers (next := 0x20016472) (action := .keep) (by check_register_row) (fun _ h => h)

theorem stackAt (sites : List _root_.Crypto.BlockRow) (either : sites = loadSites ∨ sites = markSites)
    (pc) (member : pc ∈ sites.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  rcases either with rfl | rfl
  · change pc ∈ [0x20016442,0x2001644a,0x20016450,0x20016458,0x2001645b] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  · change pc ∈ [0x2001645f,0x20016465,0x20016469,0x2001646d,0x2001646f] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
