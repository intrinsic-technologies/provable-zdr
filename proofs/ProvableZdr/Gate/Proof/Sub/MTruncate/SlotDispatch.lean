import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause

/-! Every live special PC other than the fork wrapper's RET and the two special syscalls, and the
five plain PCs that enter a clause, has its single-step lemma. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- The PCs with an `Advances` lemma. -/
def advancePCs : List Nat :=
  [0x4000a7, 0x4000a9, 0x4000b0, 0x400260, 0x400262, 0x400265, 0x400268, 0x40026b, 0x400417, 0x40041a, 0x40041f, 0x400422, 0x400425, 0x400429, 0x40042c, 0x40042e, 0x400436, 0x40043e, 0x400443, 0x400446, 0x400607, 0x40060e, 0x400614, 0x40061b, 0x40061e, 0x400620, 0x400623, 0x400628, 0x400633, 0x40063b, 0x400640, 0x400643, 0x4037aa, 0x4037ad, 0x4037b3, 0x4037b9, 0x4037bc, 0x40385d, 0x403860, 0x403865, 0x403868, 0x40386a, 0x40386e, 0x403874, 0x40387f, 0x40388a, 0x403892, 0x403895, 0x403999, 0x40399c, 0x4039a1, 0x4039ac, 0x4039b7, 0x4039bf, 0x4039c2]

theorem advance_of_mem {p : Nat} (mem : p ∈ advancePCs) : Advances p := by
  simp only [advancePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adv4000a7
  · exact adv4000a9
  · exact adv4000b0
  · exact adv400260
  · exact adv400262
  · exact adv400265
  · exact adv400268
  · exact adv40026b
  · exact adv400417
  · exact adv40041a
  · exact adv40041f
  · exact adv400422
  · exact adv400425
  · exact adv400429
  · exact adv40042c
  · exact adv40042e
  · exact adv400436
  · exact adv40043e
  · exact adv400443
  · exact adv400446
  · exact adv400607
  · exact adv40060e
  · exact adv400614
  · exact adv40061b
  · exact adv40061e
  · exact adv400620
  · exact adv400623
  · exact adv400628
  · exact adv400633
  · exact adv40063b
  · exact adv400640
  · exact adv400643
  · exact adv4037aa
  · exact adv4037ad
  · exact adv4037b3
  · exact adv4037b9
  · exact adv4037bc
  · exact adv40385d
  · exact adv403860
  · exact adv403865
  · exact adv403868
  · exact adv40386a
  · exact adv40386e
  · exact adv403874
  · exact adv40387f
  · exact adv40388a
  · exact adv403892
  · exact adv403895
  · exact adv403999
  · exact adv40399c
  · exact adv4039a1
  · exact adv4039ac
  · exact adv4039b7
  · exact adv4039bf
  · exact adv4039c2

/-- The carrier PCs, in one list. -/
def carrierPCs : List Nat :=
  [0x40061b, 0x40061e, 0x400620, 0x400623, 0x400628, 0x400633, 0x40063b, 0x400640, 0x400643,
   0x40041f, 0x400422, 0x400425, 0x400429, 0x40042c, 0x40042e, 0x400436, 0x40043e, 0x400443, 0x400446,
   0x403865, 0x403868, 0x40386a, 0x40386e, 0x403874, 0x40387f, 0x40388a, 0x403892, 0x403895,
   0x4039a1, 0x4039ac, 0x4039b7, 0x4039bf, 0x4039c2]

theorem carrier_mem {n : Nat} (c : (carrier n).isSome = true) : n ∈ carrierPCs := by
  unfold carrier at c
  split at c
  · rename_i m; simp only [carrierPCs, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at m ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  split at c
  · rename_i _ m; simp only [List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at m; simp only [carrierPCs, List.mem_cons, List.not_mem_nil, or_false]; omega
  split at c
  · rename_i _ _ m; simp only [List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at m; simp only [carrierPCs, List.mem_cons, List.not_mem_nil, or_false]; omega
  split at c
  · rename_i _ _ _ m; simp only [List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at m; simp only [carrierPCs, List.mem_cons, List.not_mem_nil, or_false]; omega
  · cases c

/-- Every PC some class names. -/
def classPCs : List Nat :=
  [0x4000a7, 0x4000a9, 0x4000ae, 0x4000b0] ++
  [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x4037b9, 0x4037bc] ++ lanePCs ++ carrierPCs ++
  [0x40041a, 0x400623, 0x403860, 0x40399c] ++
  [0x400446, 0x400643, 0x403895, 0x4039c2, 0x400260, 0x400262, 0x400265, 0x400268, 0x40026b, 0x400270] ++
  [0x40060e, 0x40061e]

theorem class_mem {n : Nat} (sp : special n = true) (alive : deadPC n = false) : n ∈ classPCs := by
  simp only [special, clausePC, alive, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at sp
  obtain ⟨_, ((t | f) | l) | (((c | k) | r) | z) | z⟩ := sp
  · apply (by decide : ∀ x ∈ [0x4000a7, 0x4000a9, 0x4000ae, 0x4000b0], x ∈ classPCs) n
    simp only [tailPC, Bool.or_eq_true, beq_iff_eq] at t
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · apply (by decide : ∀ x ∈ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x4037b9, 0x4037bc], x ∈ classPCs) n
    simp only [forkPC, Bool.or_eq_true, beq_iff_eq] at f
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · exact (by decide : ∀ x ∈ lanePCs, x ∈ classPCs) n (List.contains_iff_mem.mp l)
  · exact (by decide : ∀ x ∈ carrierPCs, x ∈ classPCs) n (carrier_mem c)
  · apply (by decide : ∀ x ∈ [0x40041a, 0x400623, 0x403860, 0x40399c], x ∈ classPCs) n
    unfold killCall at k
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split at k
    · rename_i e; simp only [beq_iff_eq] at e; omega
    split at k
    · rename_i _ e; simp only [beq_iff_eq] at e; omega
    split at k
    · rename_i _ _ e; simp only [beq_iff_eq] at e; omega
    split at k
    · rename_i _ _ _ e; simp only [beq_iff_eq] at e; omega
    · cases k
  · apply (by decide : ∀ x ∈ [0x400446, 0x400643, 0x403895, 0x4039c2, 0x400260, 0x400262, 0x400265,
      0x400268, 0x40026b, 0x400270], x ∈ classPCs) n
    exact List.contains_iff_mem.mp r
  all_goals
    apply (by decide : ∀ x ∈ [0x40060e, 0x40061e], x ∈ classPCs) n
    simp only [beq_iff_eq] at z
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem classes_checked : ∀ n ∈ classPCs, deadPC n = false → n ≠ 0x400216 → n ≠ 0x400270 →
    n ≠ 0x4000ae → n ∈ advancePCs := by decide

/-- A live special PC other than the fork RET and the two syscalls advances. -/
theorem advances_live {n : Nat} (sp : special n = true) (alive : deadPC n = false) (ne1 : n ≠ 0x400216)
    (ne2 : n ≠ 0x400270) (ne3 : n ≠ 0x4000ae) : Advances n :=
  advance_of_mem (classes_checked n (class_mem sp alive) alive ne1 ne2 ne3)

/-- The five plain PCs that enter a clause. -/
theorem advances_seed {p : Nat} (seed : p = 0x400607 ∨ p = 0x400614 ∨ p = 0x400417 ∨ p = 0x40385d ∨
    p = 0x403999) : Advances p := by
  rcases seed with rfl | rfl | rfl | rfl | rfl
  · exact adv400607
  · exact adv400614
  · exact adv400417
  · exact adv40385d
  · exact adv403999

end ProvableZdr.Gate.Proof.Sub.MTruncate
