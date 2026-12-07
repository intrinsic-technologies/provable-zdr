import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.PrintArgs

/-! Pure `Print.Child` helpers (`firstPointer`, `explicitWrite`, `upperWord`)
    needed by the `b25` formatter proofs, separated from `FailedFormat` (whose
    transitive imports `ReopenSite` and `HeaderExitKernel` are broken on base
    `382948767`). -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords Musl.Stdio.Print

theorem childFirstPointer {c inner} (entry : Entry c) (h : Child c true inner) :
    memLoad inner.mem (saveArea c + 16) 64 = word c.args 2 := by
  have addr : saveArea c + 16 = StackWords.slot c (21 : Slot) := by
    change c.rsp - 184 + 16 = c.rsp - 168; bv_omega
  rw [addr, h.memory]
  have initial := save_load c entry.room (21 : Slot) (registerSpills c true) c.mem rfl (by
    intro x hx; simp [registerSpills] at hx; rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> decide)
  apply Eq.trans _ (show memLoad (pushed c true) (StackWords.slot c (21 : Slot)) 64 = word c.args 2 from initial)
  apply (headerFrame c true).load (entry.room.read 21).1
  intro x hx
  have sp := (save_kept c (registerSpills c true) c.mem).space
  apply Apart.of_space' sp
  simp only [headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (entry.firstApart 21 (by decide)).symm
  · exact entry.room.apart 21 25 (by decide)
  · exact (entry.secondApart 21 (by decide)).symm
  · exact entry.room.apart 21 24 (by decide)
  · exact entry.room.apart 21 28 (by decide)

theorem printExplicitWrite {c : Call} {x : Range} (hx : x ∈ writes c true) :
    ∃ k : Nat, 8 ≤ k ∧ k ≤ 224 ∧ x.2 ≤ 8 ∧ x.1 = c.rsp - BitVec.ofNat 64 k := by
  rcases List.mem_append.mp hx with spill | hdr
  · obtain ⟨⟨i, z⟩, member, rfl⟩ := List.mem_map.mp spill
    refine ⟨8 * i.val, ?_, by have := i.isLt; omega, Nat.le_refl _, rfl⟩
    simp only [registerSpills, ite_true, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h <;> cases h <;> decide
  · simp only [headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hdr
    rcases hdr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨208, by decide, by decide, by dsimp only; decide, rfl⟩
    · exact ⟨200, by decide, by decide, by dsimp only; decide, rfl⟩
    · exact ⟨204, by decide, by decide, by dsimp only; decide, by change c.rsp - 208 + 4 = c.rsp - 204; bv_omega⟩
    · exact ⟨192, by decide, by decide, by dsimp only; decide, rfl⟩
    · exact ⟨224, by decide, by decide, by dsimp only; decide, rfl⟩

theorem childUpperWord {c inner : Call} {above p} (h : Child c true inner)
    (w : Llama2c.Calls.Window c.mem c.rsp 2208 above) (lo : c.rsp.toNat ≤ p.toNat)
    (hi : p.toNat + 8 ≤ Memory.userLimit) : memLoad inner.mem p 64 = memLoad c.mem p 64 := by
  rw [h.memory]; apply (frame c true).load_disj w.injective hi
  intro x hx; obtain ⟨k, deep, small, bytes, addr⟩ := printExplicitWrite hx
  have upper : x.1.toNat + x.2 ≤ p.toNat := by rw [addr, w.at_ (by omega)]; have := w.low; omega
  exact ⟨Nat.le_trans upper (by omega), .inr upper⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24
