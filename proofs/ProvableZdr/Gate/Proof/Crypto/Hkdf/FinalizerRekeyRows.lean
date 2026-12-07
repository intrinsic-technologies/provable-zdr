import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisteredBlocks
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Stages
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock

set_option maxRecDepth 8192
namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer.RekeyRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Standard.Finalize.Suffix.Rekey
attribute [local instance] bodyBindings

namespace Inner

theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Stages.setup_false_runRows := by
  check_block_rows Stages.setup_false_runRows

theorem classified (pc) (member : pc ∈ Stages.setup_false_runRows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 288 pc := by
  change pc ∈ [0x2000e0ee,0x2000e0f8,0x2000e100,0x2000e10a,0x2000e112,0x2000e11c,0x2000e124,0x2000e12e,0x2000e136,0x2000e142,0x2000e14a,0x2000e14f] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .registers (next := 0x2000e0f8) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e0f8) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x2000e10a) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e10a) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x2000e11c) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e11c) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x2000e12e) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e12e) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e136) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x2000e14a) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000e14f) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000e154) (action := .keep) (by check_register_row) (fun _ h => h)

theorem stable (pc) (member : pc ∈ Stages.setup_false_runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000e0ee,0x2000e0f8,0x2000e100,0x2000e10a,0x2000e112,0x2000e11c,0x2000e124,0x2000e12e,0x2000e136,0x2000e142,0x2000e14a,0x2000e14f] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end Inner

namespace Outer

theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Stages.setup_true_runRows := by
  check_block_rows Stages.setup_true_runRows

theorem classified (pc) (member : pc ∈ Stages.setup_true_runRows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 288 pc := by
  change pc ∈ [0x2000e17e,0x2000e183,0x2000e188,0x2000e18d,0x2000e192,0x2000e19b,0x2000e1a0,0x2000e1a5] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e17e) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e183) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e188) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e18d) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e192) (by decide)
    exact .move x val reg ip op
  · exact .registers (next := 0x2000e1a0) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000e1a5) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000e1aa) (action := .keep) (by check_register_row) (fun _ h => h)

theorem stable (pc) (member : pc ∈ Stages.setup_true_runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000e17e,0x2000e183,0x2000e188,0x2000e18d,0x2000e192,0x2000e19b,0x2000e1a0,0x2000e1a5] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end Outer

namespace Copy

theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Stages.copy_runRows := by
  exact HkdfRows.Standard.Finalize.Suffix.Rekey.Stages.copy_runRows_registered

theorem classified (pc) (member : pc ∈ Stages.copy_runRows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 288 pc := by
  change pc ∈ [0x2000e1af,0x2000e1b4,0x2000e1bc,0x2000e1c1,0x2000e1c9,0x2000e1ce,0x2000e1d6,0x2000e1db,0x2000e1e0,0x2000e1e8,0x2000e1f0,0x2000e1f8,0x2000e200,0x2000e208,0x2000e210,0x2000e218,0x2000e220,0x2000e228,0x2000e230,0x2000e238] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000e1af,5,.sib 4 none 0 (.d8 40),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 40 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e1b4) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e1bc,5,.sib 4 none 0 (.d8 32),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 32 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e1c1) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e1c9,5,.sib 4 none 0 (.d8 24),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 24 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e1ce) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e1d6,5,.sib 4 none 0 (.d8 8),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 8 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000e1db,5,.sib 4 none 0 (.d8 16),64,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 16 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e1e0) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e1e8) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e1f0,8,.sib 4 none 0 (.d32 248),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 248 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000e1f8,8,.sib 4 none 0 (.d32 256),64,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 256 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e200) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e208) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e210,8,.sib 4 none 0 (.d32 264),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 264 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e218) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e220,8,.sib 4 none 0 (.d32 272),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 272 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e228) (by decide)
    exact .move x val reg ip op
  · exact .load ⟨0x2000e230,8,.sib 4 none 0 (.d32 280),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 280 (by decide) (fun _ => rfl)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000e238) (by decide)
    exact .move x val reg ip op

theorem stable (pc) (member : pc ∈ Stages.copy_runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000e1af,0x2000e1b4,0x2000e1bc,0x2000e1c1,0x2000e1c9,0x2000e1ce,0x2000e1d6,0x2000e1db,0x2000e1e0,0x2000e1e8,0x2000e1f0,0x2000e1f8,0x2000e200,0x2000e208,0x2000e210,0x2000e218,0x2000e220,0x2000e228,0x2000e230,0x2000e238] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end Copy

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer.RekeyRows
