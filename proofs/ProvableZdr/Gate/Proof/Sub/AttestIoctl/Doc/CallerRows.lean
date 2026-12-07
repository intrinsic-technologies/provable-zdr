import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.SegCommon

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs Sub.Kept Pid1Entries.Phase

namespace Caller

/-- The interval after one instruction in the ATTEST caller through the next decoder CALL. -/
def slice (start lo hi : Nat) (regs : List X86.Syntax.Reg) (bs : List (Nat × Nat)) : Row where
  anchors := [Span.at start ch]
  live := [⟨lo, hi, ch⟩]
  regs := regs
  bytes := bs

theorem liveAt {h : List Edge} {s : KernelState} {lo hi start regs bs}
    (loPc : lo ≤ s.RIP.toNat) (hiPc : s.RIP.toNat ≤ hi) (site : ch <+: Sub.Kept.callSites h) :
    ∃ p ∈ (slice start lo hi regs bs).live, onSpan h (ctxOf s) p :=
  ⟨_, List.mem_singleton_self _, loPc, hiPc, site⟩

/-- The only anchor of this row is the instruction at its start. -/
theorem startPc {h : List Edge} {e : Edge} {lo hi start regs bs}
    (anch : (slice start lo hi regs bs).Anchored h e) : e.before.RIP.toNat = start := by
  obtain ⟨p, mem, l, r, _⟩ := anchored_at rfl anch
  simp only [slice, List.mem_singleton] at mem
  subst p
  exact Nat.le_antisymm r l

theorem holds {r : Row} (closed : r.closed = true) (hand : r.byHand = [])
    (dead : r.dead = [])
    (quiet : r.live.all (fun p => noSys p && noCrypto p) = true)
    {h s w} (inv : Invariant installed h s w) : r.Holds h s := by
  apply Row.holds r closed (by simp [hand]) _ (by simp [dead]) inv
  intro p mem
  have yes := List.all_eq_true.mp quiet p mem
  simp only [Bool.and_eq_true] at yes
  exact calls_quiet yes.1 yes.2

/-- The last assignment determines the register at all later PCs in the slice. -/
theorem reg {start lo hi : Nat} {r : X86.Syntax.Reg} {val : BitVec 64}
    (row : ∀ {h s w}, Invariant installed h s w → (slice start lo hi [r] []).Holds h s)
    (assign : ∀ {g t v i u es}, Invariant installed g t v → Control.selected t →
      t.RIP.toNat = start → Engine.step P t (.run i) = .next u es → u.regValue r = val)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (loPc : lo ≤ s.RIP.toNat) (hiPc : s.RIP.toNat ≤ hi) (site : ch <+: Sub.Kept.callSites h) :
    s.regValue r = val := by
  obtain ⟨pre, e, v, rest, i, eq, iv, dec, active, anch, regs, _⟩ :=
    row inv (ctxOf s) (here_of sel) (liveAt loPc hiPc site)
  exact (regs r (List.mem_singleton_self _)).trans
    (assign iv active (startPc anch) (anchor_step inv eq dec))

/-- At the check instruction the failed branch would leave the entire slice.
So the condition was false, and all protected bytes still equal the compare's poststate. -/
theorem checked {start lo hi tgt : Nat} {cc : BitVec 4} {bs : List (Nat × Nat)}
    (holds : ∀ {h s w}, Invariant installed h s w → (slice start lo hi [] bs).Holds h s)
    (jump : SegC.JccStep lo cc tgt) (reach : ReleasePC.reached tgt = true)
    (off : ((slice start lo hi [] bs).live ++ (slice start lo hi [] bs).anchors).all
      (fun p => !(decide (p.lo ≤ tgt) && decide (tgt ≤ p.hi))) = true)
    (next : ∀ {g t v i u es}, Invariant installed g t v → Control.selected t →
      t.RIP.toNat = start → Engine.step P t (.run i) = .next u es →
      Control.selected u ∧ u.RIP.toNat = lo)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (loPc : lo < s.RIP.toNat) (hiPc : s.RIP.toNat ≤ hi) (site : ch <+: Sub.Kept.callSites h) :
    ∃ g t v i u es, Invariant installed g t v ∧ Control.selected t ∧ t.RIP.toNat = start ∧
      Engine.step P t (.run i) = .next u es ∧ condHolds cc (StatusFlags.ofRFLAGS u.RFLAGS) = false ∧
      ∀ a, (slice start lo hi [] bs).Q a → Control.gateByte s a = Control.gateByte u a := by
  have on := liveAt (start := start) (regs := []) (bs := bs) (Nat.le_of_lt loPc) hiPc site
  obtain ⟨pre, e, v, rest, i, eq, iv, dec, active, anch, _, bytes, stay, _⟩ :=
    holds inv (ctxOf s) (here_of sel) on
  have ip := startPc anch
  have step := anchor_step inv eq dec
  obtain ⟨live, ip'⟩ := next iv active ip step
  exact ⟨_, _, _, _, _, _, iv, active, ip, step,
    SegC.jcc_fell inv sel on eq stay live ip' (Nat.ne_of_gt loPc) jump reach off, bytes⟩

end Caller
end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
