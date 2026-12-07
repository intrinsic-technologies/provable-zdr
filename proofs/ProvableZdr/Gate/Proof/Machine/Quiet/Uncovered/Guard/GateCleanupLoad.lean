import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.CleanupLoads

/-! # The load of `gate_cleanup`'s pipe loop

`movslq (%rax),%rdi` at `0x400696` is reached from `jmp` at `0x40067a` and `0x4006df` and from
`xor %ebp,%ebp` at `0x400694`. The main proof's `SlotLoops.Pipe.s_word_at_src` reads `rax` off the
row `rowS` at the load itself; here the same argument runs at the source of the step:
* `word_on_rowS`: at a live position of `rowS` (the two jumps), the body of `s_word_at_src`;
* `word_after_694`: from `0x400694`, its second case with the anchor edge the step itself.
Every step keeps `rax`, so `rax` at the load is one of the six ints of `SESSION.pipes`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept Sub.Kept.SlotLoops Sub.Kept.SlotLoops.Pipe

set_option maxRecDepth 100000

/-- `SlotLoops.Pipe.s_word_at_src` at any live position of `rowS`. -/
theorem word_on_rowS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (on : ∃ p ∈ rowS.live, onSpan h (Machine.ThreadContext.capture s) p) :
    ∃ k < 6, (s.regValue .rax).toNat = 0x451080 + 4 * k := by
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    holds_of_src closedS rfl rfl inv src _ (here_capture sel) on
  have src0 := src_prefix src hEq
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  rw [rg regs .rax (by simp [rowS])]
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [rowS, List.mem_cons, List.mem_nil_iff, or_false] at pm
    rcases pm with rfl | rfl | rfl
    · -- `lea 4(%rax),%r15`
      obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨_, _, ka⟩ := q676.step inv0 sel0 ipN st
      have hs := h_at_src inv0 src0 sel0
          ⟨⟨0x40065d, 0x40067a, []⟩, by simp [rowH], on_in (by omega) (by omega)⟩
      obtain ⟨z, c⟩ := at676_src inv0 src0 sel0 ipN
      rw [ka .rax (by simp)]
      exact s_word hs z c
    · -- `xor %ebp,%ebp`, after `lea 0x451080(%rbx),%rax; add $4,%rbx`
      obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨_, _, ka⟩ := q694.step inv0 sel0 ipN st
      obtain ⟨_, e1, _, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
        prev_step_src inv0 src0 sel0 ipN p694 q690
      have src1 := src_prefix src0 hEq1
      obtain ⟨_, e2, _, _, hEq2, sel2, ip2, inv2, ⟨w2, _⟩, cap2⟩ :=
        prev_step_src inv1 src1 sel1 ip1 p690 q689
      have src2 := src_prefix src1 hEq2
      have hb := (br_at_src inv2 src2 sel2
          ⟨⟨0x400653, 0x400689, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩).1
      have ne := b689_src inv2 src2 sel2 ip2
      rw [ka .rax (by simp), reg_of_cap cap1 .rax, k1 .rax (by simp), reg_of_cap cap2 .rax, w2]
      exact b_word hb ne
    · -- `xor %r15d,%r15d`, after `lea 0x451080(%r14),%rax; add $4,%r14`
      obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨_, _, ka⟩ := q6dc.step inv0 sel0 ipN st
      obtain ⟨_, e1, _, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
        prev_step_src inv0 src0 sel0 ipN p6dc q6d8
      have src1 := src_prefix src0 hEq1
      obtain ⟨_, e2, _, _, hEq2, sel2, ip2, inv2, ⟨w2, _⟩, cap2⟩ :=
        prev_step_src inv1 src1 sel1 ip1 p6d8 q6d1
      have src2 := src_prefix src1 hEq2
      have hr := (br_at_src inv2 src2 sel2
          ⟨⟨0x400694, 0x4006d1, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩).2
      have ne := r6d1_src inv2 src2 sel2 ip2
      rw [ka .rax (by simp), reg_of_cap cap1 .rax, k1 .rax (by simp), reg_of_cap cap2 .rax, w2]
      exact r_word hr ne
  · simp [rowS] at pm

/-- The step from `xor %ebp,%ebp` (`0x400694`), after `lea 0x451080(%rbx),%rax; add $4,%rbx`. -/
theorem word_after_694 {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ipN : s.RIP.toNat = 0x400694)
    (st : Engine.step P s (.run i) = .next u es) :
    ∃ k < 6, (u.regValue .rax).toNat = 0x451080 + 4 * k := by
  obtain ⟨_, _, ka⟩ := q694.step inv sel ipN st
  obtain ⟨_, e1, _, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
    prev_step_src inv src sel ipN p694 q690
  have src1 := src_prefix src hEq1
  obtain ⟨_, e2, _, _, hEq2, sel2, ip2, inv2, ⟨w2, _⟩, cap2⟩ :=
    prev_step_src inv1 src1 sel1 ip1 p690 q689
  have src2 := src_prefix src1 hEq2
  have hb := (br_at_src inv2 src2 sel2
      ⟨⟨0x400653, 0x400689, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩).1
  have ne := b689_src inv2 src2 sel2 ip2
  rw [ka .rax (by simp), reg_of_cap cap1 .rax, k1 .rax (by simp), reg_of_cap cap2 .rax, w2]
  exact b_word hb ne

def into696 : List Nat := [0x40067a, 0x400694, 0x4006df]

private theorem rows_696 : All.allEntries.all (notInto into696 [0x400696]) = true := by
  decide +kernel

private theorem conts_696 : All.allEntries.all (contNotInto [0x400696]) = true := by
  decide +kernel

/-- `0x451080 ≤ rax ≤ 0x451094` at `movslq (%rax),%rdi` in `gate_cleanup`. -/
theorem RunAfter.rax_696 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x400696) :
    0x451080 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat ≤ 0x451094 := by
  have m := r.prev_of_into rows_696 conts_696 (by rw [at_]; exact List.mem_singleton_self _)
  have word : ∃ k < 6, (u.regValue .rax).toNat = 0x451080 + 4 * k := by
    simp only [into696, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with pc | pc | pc
    · rw [keeps_step r.inv r.on r.step (by rw [pc]; decide +kernel)]
      exact word_on_rowS r.inv r.src r.on
        ⟨Span.at 0x40067a, by simp [rowS], on_in (by omega) (by omega)⟩
    · exact word_after_694 r.inv r.src r.on pc r.step
    · rw [keeps_step r.inv r.on r.step (by rw [pc]; decide +kernel)]
      exact word_on_rowS r.inv r.src r.on
        ⟨Span.at 0x4006df, by simp [rowS], on_in (by omega) (by omega)⟩
  obtain ⟨k, lt, eq⟩ := word
  omega

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
