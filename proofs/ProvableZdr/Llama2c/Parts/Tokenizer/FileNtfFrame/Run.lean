import ProvableZdr.Llama2c.Parts.Tokenizer.FileNtfFrame.Dispatch

/-!
Induct on the remaining class rank and identify the returned store by determinism.
-/

namespace ProvableZdr.Mallocng.Ntf.FileFrame

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

/-- **The body**, given the recursion hypothesis for larger classes. -/
theorem body_run {c : NtfCtx} (hp : NtfPre c c.call.args c.call.mem) (rec : Rec c) :
    ∃ o, ExecWithin image (ntfBound (64 - c.g.sc))
      (atBlock 0 Fn.nontrivial_free.b0 c.call.args c.call.mem) o ∧ ntfSpec.post c o := by
  have hsc64 : c.g.sc < 64 := by
    rcases (hp.inv.1.metaOk c.g hp.hg).2.1 with h | h <;> omega
  have hB := ntfBound_step (k := 64 - c.g.sc) (by omega)
  have h1000 : 1000 ≤ ntfBound (64 - c.g.sc) := by rw [hB]; exact Nat.le_add_right _ _
  by_cases hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g
  · have he := Entry.of hp
    obtain ⟨-, -, -, hF1, -, -, hW⟩ := after_push hp he
    have hidx : c.idx < 32 := by
      have := hp.idxLe; have := (hp.inv.1.metaOk c.g hp.hg).1; omega
    obtain ⟨v0, v1, s0, s0b, k1, h3, h4, h0, h6, h7, h8, h23, h1, h10⟩ :=
      b01_step c.call.args c.call.mem (g := c.g) hp.rdi hp.rsi hidx hW hF1.word.1 hF1.freed.1
        hF1.avail.1 hF1.word8 hF1.word16 hF1.freed.2 hF1.avail.2
    rw [ite_eq_left hall] at s0b
    obtain ⟨o, x, hpost⟩ := hall_run hp he hall (mid_push hp he) k1 h3 h4 h23 h0 h6 h7 h8 h1 h10 rec
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide)
      (by decide) (by decide) s0 s0b x).mono ?_, hpost⟩
    rw [hB]; exact body_arith _
  · by_cases hz : c.g.freed ||| c.g.avail = 0
    · by_cases hact : c.H.active c.g.sc = c.g.addr
      · obtain ⟨o, x, hpost⟩ := or_run hp hall (Or.inr ⟨hz, hact⟩)
        exact ⟨o, x.mono (Nat.le_trans (by decide) h1000), hpost⟩
      · obtain ⟨o, x, hpost⟩ := requeue_run hp hall hz hact
        exact ⟨o, x.mono (Nat.le_trans (by decide) h1000), hpost⟩
    · obtain ⟨o, x, hpost⟩ := or_run hp hall (Or.inl hz)
      exact ⟨o, x.mono (Nat.le_trans (by decide) h1000), hpost⟩
/-- A tighter class bound is a stronger precondition. -/
theorem ntfSpecLt_mono {n n' : Nat} (hn : n' ≤ n)
    (h : SatisfiesWithin image "nontrivial_free" (ntfSpecLt n) (fun c => ntfBound (64 - c.g.sc))) :
    SatisfiesWithin image "nontrivial_free" (ntfSpecLt n') (fun c => ntfBound (64 - c.g.sc)) :=
  fun c args m hpre => h c args m ⟨hpre.1, Nat.lt_of_lt_of_le hpre.2 hn⟩

/-- **The induction on `64 − sc`.** -/
theorem ntf_lt : ∀ n, SatisfiesWithin image "nontrivial_free" (ntfSpecLt n)
    (fun c => ntfBound (64 - c.g.sc))
  | 0 => fun _ _ _ hpre => absurd hpre.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro c args m hpre
    obtain ⟨hp, hlt⟩ := hpre
    obtain ⟨hargs, hm⟩ := hp.holds
    subst hargs hm
    have hrec : Rec c := ntfSpecLt_mono (by omega) (ntf_lt n)
    obtain ⟨o, x, hpost⟩ := body_run hp hrec
    exact ⟨_, o, enter0 _ _, x, hpost⟩


/-- The reservation at entry contains the smaller operational frame. -/
theorem narrow {c : NtfCtx} {args m} (hp : Mallocng.NtfPre c args m) : NtfPre c args m := by
  have depth : c.fileDepth ≤ c.stackLen := by
    unfold NtfCtx.fileDepth Free.ntfWriteDepth NtfCtx.stackLen ntfScratch
    split <;> omega
  have room := Nat.le_trans depth hp.stackLow
  have sub : Within c.fileStack c.stack := by
    simp only [Within, NtfCtx.fileStack, NtfCtx.stack, rsp_sub_toNat room,
      rsp_sub_toNat hp.stackLow]
    omega
  exact ⟨hp.holds, hp.inj, hp.inv, hp.hg, hp.rdi, hp.rsi, hp.idxLe, hp.availClear,
    hp.freedClear, hp.transit, room, hp.stackHigh,
    ⟨hp.stackRW.1.sub sub.1 sub.2, hp.stackRW.2.sub sub.1 sub.2⟩, hp.retOk, hp.codeOk,
    fun f hf => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub (hp.stackFields f hf),
    NumDisjoint.within sub ⟨Nat.le_refl _, Nat.le_refl _⟩ hp.stackCtx,
    fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub (hp.stackRegions r hr),
    hp.rspAlign⟩

theorem frame : Free.FileNtfFrame := by
  intro c t o hp enter run
  obtain ⟨u, q, started, bounded, post⟩ :=
    ntf_lt 65 c c.call.args c.call.mem ⟨narrow hp, by omega⟩
  obtain rfl := Option.some.inj (started.symm.trans enter)
  obtain ⟨_, _, _, path, done_⟩ := bounded
  obtain ⟨_, _, _, actual, finish⟩ := run
  obtain rfl := StepsN.done_unique path done_ actual finish
  obtain ⟨_, _, _, _, _, _, _, kept⟩ := post
  exact kept

end ProvableZdr.Mallocng.Ntf.FileFrame
