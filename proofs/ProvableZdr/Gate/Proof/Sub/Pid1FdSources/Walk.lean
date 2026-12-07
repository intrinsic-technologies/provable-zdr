import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Entry

/-! # Walking PID 1's history back

The generic steps of the boot walk.

* `src_at`, `inv_at`, `step_at`: the source facts, the invariant and the step at an earlier edge.
* `own_from`: an instruction of PID 1 that leaves it showing a context at `p` started at one of
  the PCs `Q` that the census lists as reaching `p` (`incomingOnly p Q`).
* `unmoved_boot`: a context shown since boot is the boot context, at `0x400000`.
* `setter_own`: at PID 1's instruction at `p`, the edge that set its context was its own
  instruction from `Q`, with PID 1 idle since.
* `setter_return`: at PID 1's instruction at a SYSCALL return `p`, the edge that set its context
  completed the call PID 1 carried, with PID 1 idle since.
* `idle_ledger`: idle edges keep the ledger. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

/-! ## Earlier edges -/

theorem src_at {h s pre x tail} (src : SourceFacts h s) (split : h = pre ++ x :: tail) :
    SourceFacts pre x.before :=
  have held := (src.past split).1
  ⟨held.1, held.2, fun {p y t} sp =>
    src.past (pre := p) (x := y) (tail := t ++ x :: tail) (by rw [split, sp]; simp)⟩

theorem inv_at {h s w pre x tail} (inv : Invariant installed h s w) (split : h = pre ++ x :: tail) :
    ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

theorem step_at {h s w pre x tail} (inv : Invariant installed h s w) (split : h = pre ++ x :: tail) :
    Engine.step P x.before x.decision = .next x.after x.events :=
  Sub.Pid1Stack.reached_edge_step inv.reached (e := x) (by rw [split]; simp)

theorem parts_of_src {h s} (src : SourceFacts h s) : Parts h s :=
  partsOfHeld ⟨src.machine, src.extra⟩

/-! ## The PCs that reach a PC -/

/-- The census lists only the PCs `Q` as reaching `p` by a fall-through, a jump or a CALL; `p` is
the continuation of no CALL and the return of no crypto call, and lies in the measured text. -/
def incomingOnly (p : Nat) (Q : List Nat) : Bool :=
  decide (0x400000 < p) && decide (p < 0x407000) &&
  successors.all (fun r =>
    match r.2 with
    | .next ts => !ts.contains p || Q.contains r.1
    | .call t ret => (t != p || Q.contains r.1) && ret != p
    | _ => true) &&
  ReleasePC.cryptoCalls.all (fun r => r.2.2 != p)

/-- An instruction of PID 1 that leaves it showing a context at `p` started in `Q`. -/
theorem own_from {h s w i u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {ctx : ThreadContext} (shown : Control.scrubContext u = some ctx) {Q : List Nat}
    (ok : incomingOnly ctx.RIP.toNat Q = true) : s.RIP.toNat ∈ Q := by
  simp only [incomingOnly, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lo, hi⟩, flows⟩, cryptos⟩ := ok
  rcases inv.endpoint.refined.machine.control active with gate | liveC
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv active rfl step
    have okF := rowFn_of_mem mem
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _, _, _⟩ := spec
      have scrubNone : Control.scrubContext u = none := by
        simp [Control.scrubContext, found, phase, bind, Option.bind]
      rw [scrubNone] at shown
      cases shown
    | ord se np =>
      obtain ⟨row, holds, next⟩ := spec
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      obtain rfl := Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans shown)
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv parts active mem holds next
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        obtain ⟨t, _, frow⟩ := frame_flow inv member
        have one := List.all_eq_true.mp flows _ frow
        have uN : (ThreadContext.capture u).RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by
          change u.RIP.toNat = _
          rw [urip, contEq]
        simp [uN] at one
      | callPush n =>
        obtain ⟨t, shape, _, _⟩ := call_row mem
        have urip : u.RIP = t := by
          rcases shape with rfl | rfl
          · exact next.1
          · exact next.1
        have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) =
            .call t.toNat (s.RIP.toNat + n) := by
          rcases shape with rfl | rfl <;> rfl
        have rowMem : (s.RIP.toNat, Flow.call t.toNat (s.RIP.toNat + n)) ∈ successors :=
          flow ▸ row_mem mem
        have one := List.all_eq_true.mp flows _ rowMem
        have uT : (ThreadContext.capture u).RIP.toNat = t.toNat := by
          change u.RIP.toNat = _
          rw [urip]
        simp only [uT, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at one
        simpa using one.1
      | retireConst v =>
        have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := okF
        simp only [Bool.and_eq_true] at ok
        obtain ⟨ts, flow, uIn⟩ :=
          next_step (se := .retireConst v) parts.stack.toSS active next ok.2
        have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
        have one := List.all_eq_true.mp flows _ rowMem
        have uIn' : ts.contains (ThreadContext.capture u).RIP.toNat = true := by
          change ts.contains u.RIP.toNat = true
          simpa using uIn
        simp only [uIn', Bool.not_true, Bool.false_or] at one
        simpa using one
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step parts.stack.toSS active next okF
        have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
        have one := List.all_eq_true.mp flows _ rowMem
        have uIn' : ts.contains (ThreadContext.capture u).RIP.toNat = true := by
          change ts.contains u.RIP.toNat = true
          simpa using uIn
        simp only [uIn', Bool.not_true, Bool.false_or] at one
        simpa using one
  · exfalso
    have selU := (LiveCryptoDF.liveCrypto_step_stack inv liveC active step).2.2.1
    obtain rfl := Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans shown)
    obtain ⟨pre, e, suffix, im, ret, _, call, _, _, land⟩ := crypto_step inv liveC active step
    have lo' : 0x400000 ≤ u.RIP.toNat := Nat.le_of_lt lo
    have hi' : u.RIP.toNat < 0x407000 := hi
    have hit := (land lo' hi').1
    have one := List.all_eq_true.mp cryptos _ call.call
    simp only [bne_iff_ne, ne_eq] at one
    exact one (hit.symm.trans rfl)

/-! ## The edge that set PID 1's context -/

/-- A context PID 1 has shown since boot is at `0x400000`. -/
theorem unmoved_boot {h s} (r : Reached installed h s) :
    ∀ {ctx : ThreadContext}, Unmoved ctx h → Control.scrubContext s = some ctx →
      ctx.RIP.toNat = 0x400000 := by
  induction r with
  | @boot b s0 _ loaded =>
    intro ctx _ shown
    have bm := boot_machine (img := Img.image) rfl loaded
    obtain ⟨ref, _, _⟩ := bm.user
    have htask : s0.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
    have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
    have sel : Control.selected s0 := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
    obtain rfl := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
    change s0.RIP.toNat = 0x400000
    rw [bm.entry] <;> rfl
  | @snoc hist src d u es _ _ ih =>
    intro ctx since _
    have prev := since ⟨src, d, u, es⟩ (by simp)
    exact ih (fun y mem => since y (List.mem_append_left _ mem)) prev.1

/-- A SYSCALL return position is `pc + 2` for a measured SYSCALL `pc`. -/
theorem complete_rip {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (v : BitVec 64) : ∃ pc nr, (pc, nr) ∈ Coverage.syscallRows ∧
      (entry.complete v).RIP.toNat = pc + 2 ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat = pc := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  obtain ⟨_, small, _⟩ := syscall_fn regs.row
  have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  refine ⟨pc.toNat, _, regs.row, ?_, by rw [issue]⟩
  rw [Census.syscallComplete_rip, rip]
  exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)

/-- At PID 1's instruction at `p`, reached in the census only from `Q` and returned to by no
SYSCALL, the edge that set its context was its own instruction from `Q`; PID 1 has been idle
since. -/
theorem setter_own {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {Q : List Nat} (ok : incomingOnly s.RIP.toNat Q = true)
    (notSys : Coverage.syscallRows.all (fun r => r.1 + 2 != s.RIP.toNat) = true) :
    ∃ pre x post j, h = pre ++ x :: post ∧ x.decision = .run j ∧ Control.selected x.before ∧
      x.before.RIP.toNat ∈ Q ∧ Control.scrubContext x.after = some (ThreadContext.capture s) ∧
      Unmoved (ThreadContext.capture s) post := by
  have shownS : Control.scrubContext s = some (ThreadContext.capture s) :=
    Control.activeContext sel.1 sel.2
  have lo : 0x400000 < s.RIP.toNat := by
    simp only [incomingOnly, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.1
  rcases lastSet inv src _ shownS with since | ⟨pre, x, post, split, set, how, idle⟩
  · have at0 := unmoved_boot inv.reached since shownS
    change s.RIP.toNat = 0x400000 at at0
    omega
  · obtain ⟨c, invX⟩ := inv_at inv split
    have srcX := src_at src split
    have stepX := step_at inv split
    by_cases own : OwnRun x
    · obtain ⟨j, dj, selX⟩ := own
      refine ⟨pre, x, post, j, split, dj, selX, ?_, set, idle⟩
      obtain ⟨xb, xd, xa, xe⟩ := x
      simp only at dj selX set stepX invX srcX ⊢
      subst dj
      exact own_from invX (parts_of_src srcX) selX stepX set ok
    · exfalso
      obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers invX srcX.machine stepX
        (fun i hd sel => own ⟨i, hd, sel⟩)
      rcases frame.visible _ set with prev | ⟨old, entry, v, was, carries, eq⟩
      · exact (how.resolve_left own) prev
      · obtain ⟨pc, nr, row, back, _⟩ := complete_rip srcX.machine was carries v
        have one := List.all_eq_true.mp notSys _ row
        rw [← eq] at back
        change s.RIP.toNat = pc + 2 at back
        simp [back] at one

/-- At PID 1's instruction at a SYSCALL return `p`, reached by no instruction, the edge that set
its context completed the call PID 1 carried at its source; PID 1 has been idle since. -/
theorem setter_return {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ok : incomingOnly s.RIP.toNat [] = true) :
    ∃ pre x post old entry v, h = pre ++ x :: post ∧ ¬ OwnRun x ∧
      x.before.external.task? pid1 = some old ∧ Coverage.Carries old.phase entry ∧
      ThreadContext.capture s = entry.complete v ∧
      Control.scrubContext x.after = some (ThreadContext.capture s) ∧
      Unmoved (ThreadContext.capture s) post := by
  have shownS : Control.scrubContext s = some (ThreadContext.capture s) :=
    Control.activeContext sel.1 sel.2
  have lo : 0x400000 < s.RIP.toNat := by
    simp only [incomingOnly, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.1
  rcases lastSet inv src _ shownS with since | ⟨pre, x, post, split, set, how, idle⟩
  · have at0 := unmoved_boot inv.reached since shownS
    change s.RIP.toNat = 0x400000 at at0
    omega
  · obtain ⟨c, invX⟩ := inv_at inv split
    have srcX := src_at src split
    have stepX := step_at inv split
    by_cases own : OwnRun x
    · exfalso
      obtain ⟨j, dj, selX⟩ := own
      obtain ⟨xb, xd, xa, xe⟩ := x
      simp only at dj selX set stepX invX srcX
      subst dj
      have := own_from invX (parts_of_src srcX) selX stepX set ok
      cases this
    · obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers invX srcX.machine stepX
        (fun i hd sel => own ⟨i, hd, sel⟩)
      rcases frame.visible _ set with prev | ⟨old, entry, v, was, carries, eq⟩
      · exact ((how.resolve_left own) prev).elim
      · exact ⟨pre, x, post, old, entry, v, split, own, was, carries, eq, set, idle⟩

/-! ## Idle edges keep the ledger -/

theorem fdSafe_single (p : Nat) : fdSafe [Span.at p] = true := by
  simp only [fdSafe, List.all_eq_true]
  intro x _
  simp only [List.any_cons, List.any_nil, Bool.or_false, Span.has, Span.at, Bool.or_eq_true,
    Bool.not_eq_true']
  by_cases hx : p = x
  · subst hx
    right
    simp
  · left
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    omega

/-- Idle edges after `x`, with PID 1 showing one context at the end, keep the ledger. -/
theorem idle_ledger {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {pre : List Edge} {x : Edge} {post : List Edge} {ctx : ThreadContext}
    (split : h = pre ++ x :: post) (since : Unmoved ctx post)
    (shown : Control.scrubContext s = some ctx) :
    pid1FdLedger h = pid1FdLedger (pre ++ [x]) := by
  have onP : ∀ (g : List Edge) (c : ThreadContext), c = ctx →
      ∃ p ∈ [Span.at ctx.RIP.toNat], onSpan g c p := by
    rintro g c rfl
    exact ⟨_, List.mem_singleton_self _, ⟨Nat.le_refl _, Nat.le_refl _, List.nil_prefix⟩⟩
  refine ledger_stays (fdSafe_single ctx.RIP.toNat) (pre ++ [x]) h.length (Nat.le_refl _) inv
    (fun sp => (src.past sp).1.1) post (by rw [split]; simp) ?_ ?_ ⟨ctx, .inl shown⟩
  · intro pre' y post' sp c here _
    have shownY := (since y (by rw [sp]; simp)).1
    exact onP _ c (Here.unique here (.inl shownY))
  · intro c here _
    exact onP _ c (Here.unique here (.inl shown))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
