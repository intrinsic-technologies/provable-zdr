import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisteredBlocks
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Blocks.ExpandLoad
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs.ExpandFromPrk Hkdf.Proofs.ExpandFromPrk.Pack
attribute [local instance] bodyBindings

private theorem stackMove {pc} (measured : moveAt pc = true) : StackBlockRow HkdfBody.table 384 pc := by
  obtain ⟨x,value,checked,ip,op⟩ := registeredMove measured
  exact .move x value checked ip op

theorem packingRows (pc) (member : pc ∈ layout_runRows.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 384 pc := by
  change pc ∈ [0x2000134e, 0x20001353, 0x2000135b, 0x20001360, 0x20001368, 0x2000136d, 0x20001375, 0x2000137a, 0x2000137f, 0x20001387, 0x2000138f, 0x20001394, 0x20001399, 0x2000139e, 0x200013a3, 0x200013a8, 0x200013ad, 0x200013b2, 0x200013ba, 0x200013bf, 0x200013c7, 0x200013cf, 0x200013d7, 0x200013dc] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000134e, 5, .sib 4 none 0 (.d8 80), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 80 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x2000135b, 5, .sib 4 none 0 (.d8 72), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 72 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x20001368, 5, .sib 4 none 0 (.d8 64), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 64 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x20001375, 5, .sib 4 none 0 (.d8 48), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 48 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000137a, 5, .sib 4 none 0 (.d8 56), 64, 1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 56 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .load ⟨0x2000138f, 5, .sib 4 none 0 (.d8 8), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 8 (by decide) (fun _ => rfl)
  · exact .load ⟨0x20001394, 5, .sib 4 none 0 (.d8 16), 64, 1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 16 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .load ⟨0x200013a3, 5, .sib 4 none 0 (.d8 24), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 24 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x200013ad, 5, .sib 4 none 0 (.d8 32), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 32 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x200013ba, 5, .sib 4 none 0 (.d8 40), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 40 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .registers (next := 0x200013d7) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200013dc) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200013e1) (action := .keep) (by check_register_row) (fun _ h => h)

theorem packingStack (pc) (member : pc ∈ layout_runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000134e, 0x20001353, 0x2000135b, 0x20001360, 0x20001368, 0x2000136d, 0x20001375, 0x2000137a, 0x2000137f, 0x20001387, 0x2000138f, 0x20001394, 0x20001399, 0x2000139e, 0x200013a3, 0x200013a8, 0x200013ad, 0x200013b2, 0x200013ba, 0x200013bf, 0x200013c7, 0x200013cf, 0x200013d7, 0x200013dc] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

theorem argumentsRows (pc) (member : pc ∈ loadBodyArgsRows.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 384 pc := by
  change pc ∈ [0x200013e4, 0x200013ec, 0x200013ef, 0x200013f2, 0x200013f7] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact .registers (next := 0x200013ec) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200013ef) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200013f2) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x200013f2, 5, .sib 4 none 0 (.d8 88), 64, 1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 88 (by decide) (fun _ => rfl)
  · exact .load ⟨0x200013f7, 5, .sib 4 none 0 (.d8 96), 64, 8⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 96 (by decide) (fun _ => rfl)

theorem argumentsStack (pc) (member : pc ∈ loadBodyArgsRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x200013e4, 0x200013ec, 0x200013ef, 0x200013f2, 0x200013f7] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
