import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotOther

/-! The child-slot invariant along every history, and its three consumers:
* `truncateIssueFailed`: at the truncating open (`0x4003e6`) an outstanding child has a failed
  PID-1 wait4 on it (`TruncateIssueFailed` of `Sub/MTruncate/Issue.lean`);
* `pid1_wait4_arg_outstanding`: a PID-1 wait4 issued while a child is live names that child;
* `cleanup_slot_or_failed`: at gate_cleanup's ACTIVE guard (`0x400607`) an outstanding child
  has a failed wait4, or ACTIVE is 1 and the slot holds the child. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov

private theorem boot_G {s : KernelState} {w : Cursor} (inv : Invariant installed [] s w) : G [] s := by
  have bounds := bounds_of_inv inv
  have r := inv.reached
  generalize hh : ([] : List Edge) = hist at r
  cases r with
  | boot ok loaded =>
    obtain ⟨t, found, user⟩ := (boot_pid1_process loaded).2
    have quiet : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry → False := by
      intro task entry found' carry
      cases Option.some.inj (found'.symm.trans found)
      rcases carry with eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [user] at eq <;> cases eq
    have dead : ∀ tid, ¬ Live [] tid := fun tid live => by cases live.1
    exact ⟨bounds, fun task entry found carry _ => (quiet task entry found carry).elim,
      fun tid live => (dead tid live).elim, fun tid live => (dead tid live).elim⟩
  | snoc => simp at hh

/-- The child-slot invariant at every reached prefix. -/
theorem slot_inv_src {Src} (R : RoutedSrc Src) : ∀ (n : Nat) {h : List Edge} {s : KernelState},
    h.length ≤ n → Hist Src h s → G h s := by
  intro n
  induction n with
  | zero =>
    intro h s len b
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp len)
    obtain ⟨w, inv⟩ := b.inv
    exact boot_G inv
  | succ n ih =>
    intro h s len b
    by_cases short : h.length ≤ n
    · exact ih short b
    obtain ⟨pre, e, rfl, plen⟩ := snoc_of_length (show h.length = n + 1 by omega)
    obtain ⟨b0, rfl, _⟩ := b.last
    have old := ih (by omega) b0
    have earlier : Earlier pre := fun p x t cut =>
      ih (by have := congrArg List.length cut; simp at this; omega) (b0.prefix cut)
    by_cases own : ∃ i, e.decision = .run i ∧ Control.selected e.before
    · obtain ⟨i, d, on⟩ := own
      exact own_step_src R b old earlier d on
    · exact other_step_src R b old (fun i d on => own ⟨i, d, on⟩)

theorem slot_inv {Src} (R : Routed Src) : ∀ (n : Nat) {h : List Edge} {s : KernelState},
    h.length ≤ n → Hist Src h s → G h s :=
  slot_inv_src R.withSource

theorem Hist.slot {Src} (R : Routed Src) {h s} (b : Hist Src h s) : G h s := slot_inv R _ (Nat.le_refl _) b

/-- The history bundle from the consumers' hypotheses. -/
theorem hist_of {Src} {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (mi : MachineInv s) (past : PriorTransfers h) (frames : FrameArchive h) (src : Src h s)
    (pastSrc : PastSrc Src h) : Hist Src h s :=
  ⟨⟨⟨w, inv⟩, mi, past, frames⟩, src, pastSrc⟩

/-- The history bundle at an earlier edge, without the endpoint's machine invariant. -/
theorem hist_at {Src} {h pre tail : List Edge} {s : KernelState} {w : Cursor} {x : Edge}
    (inv : Invariant installed h s w) (past : PriorTransfers h) (frames : FrameArchive h)
    (pastSrc : PastSrc Src h) (cut : h = pre ++ x :: tail) : Hist Src pre x.before := by
  obtain ⟨v, snap⟩ := inv.prefix pre.length x (by rw [cut]; simp)
  have eq : h.take pre.length = pre := by rw [cut]; simp
  rw [eq] at snap
  refine ⟨⟨⟨v, snap⟩, (frames pre x tail cut).1, ?_, ?_⟩, pastSrc cut, PastSrc.prefix pastSrc cut⟩
  · intro a e c eq'
    exact past (pre := a) (e := e) (post := c ++ x :: tail) (by rw [cut, eq']; simp)
  · intro a e c eq'
    exact frames a e (c ++ x :: tail) (by rw [cut, eq']; simp)

/-- **(b) The wait4 argument.** A PID-1 `wait4` completed at edge `k`, issued while `tid` is
outstanding with no failed wait4 on it, names `tid`. -/
theorem pid1_wait4_arg_outstanding {Src : List Edge → KernelState → Prop}
    (slot : ChildSlotStep Src) (boot : BootSlotClear Src) (armed : ForkArmed Src)
    (exact : Pid1WaitExactResult Src) (blocked : Pid1WaitBlockedKept) (pending : Pid1PendingCurrent)
    {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (past : CallSetup.PriorTransfers h) (frames : Census.Prov.FrameArchive h)
    (pastSrc : ∀ {pre : List Edge} {x : Edge} {tail : List Edge}, h = pre ++ x :: tail → Src pre x.before) :
    ∀ (k : Nat) (x : Edge) (c : Call) (tid : Tid), h[k]? = some x → x.call = some c → c.tid = pid1 →
      c.nr = 61 → outstandingChild (h.take k) = some tid → ¬ FailedOn (h.take k) tid →
      c.args.arg1 = BitVec.ofNat 64 tid.val := by
  intro k x c tid at_ call who nr child fresh
  have cut : h = h.take k ++ x :: h.drop (k + 1) := by
    have := List.getElem?_eq_some_iff.mp at_
    obtain ⟨lt, eq⟩ := this
    rw [← eq, ← List.drop_eq_getElem_cons lt]
    exact (List.take_append_drop k h).symm
  have b := hist_at inv past frames pastSrc cut
  have g := b.slot ⟨slot, boot, armed, exact, blocked, pending⟩
  obtain ⟨task, entry, found, carry, cnr, cargs, _⟩ := pid1_record_entry call who
  have E := g.entry tid ⟨child, fresh⟩ task entry found carry
  obtain ⟨pc, site, back, row, _⟩ := entry_row b.mi found carry
  rw [← cnr, nr] at row
  have at270 := wait_row row
  have rp : entry.returnPoint.rip.toNat = 0x400272 := by
    rw [back]
    change (pc.toNat + 2) % 2^64 = _
    rw [at270]
  rw [cargs]
  exact E.wait rp

end ProvableZdr.Gate.Proof.Sub.MTruncate
