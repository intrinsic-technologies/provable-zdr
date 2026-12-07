import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmCore

/-! Machine helpers for the release sleep loop (piece 4 (d)).

* `PartsOfInv` is the main proof's `Sub.Kept.parts_of_inv` as a premise (it reads `inv.sourceFacts`).
* `BlockedShownByResume` (premise, machine frame): while PID 1 is blocked in a syscall, only a
  resume of PID 1 shows its context again.
* `taskPhases`: `Batch.TaskPhases` at every reachable state (G2 on the parts).
* `call_site`: a PID-1 call's saved entry was issued at a measured SYSCALL of its number, and its
  saved issue context is a `Here` context of the source.
* `completion_shown`: a PID-1 call that records a value shows PID 1 at the entry's return point.
* `arrival_call`: an edge that ends PID 1's saved call and shows PID 1 is a PID-1 call.
* `next_own`: after an edge that shows PID 1's context, the other tasks keep it until PID 1's next
  own instruction, which starts from it. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept

/-! ## Premises -/

/-- The engine's parts at every reachable state (main proof: `Sub.Kept.parts_of_inv`). -/
def PartsOfInv : Prop := ∀ {h s w}, Invariant installed h s w → Parts h s

theorem PartsOfInv.past (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
  intro pre x tail split
  obtain ⟨c, inv'⟩ := inv_split inv split
  exact parts inv'

/-- While PID 1 is blocked in a syscall, only a resume of PID 1 shows its context again. -/
def BlockedShownByResume : Prop :=
  ∀ {h s w d u es} {task : Task} {entry : SyscallEntry} {wait : Wait}, Invariant installed h s w →
    s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    Engine.step P s d = .next u es → Control.scrubContext u ≠ none →
    ∃ answers, d = .resume pid1 answers

/-! ## Task phases -/

theorem taskPhases (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w) :
    Batch.TaskPhases s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded => exact Sub.KfFields.TaskPhases.boot loaded
  | @snoc hist src d dst es _ step ih =>
    obtain ⟨v, archived⟩ := inv.prefix hist.length ⟨src, d, dst, es⟩ (by simp)
    have before : Invariant installed hist src v := by simpa using archived
    exact Sub.KfFields.TaskPhases.step (parts before).machine (ih before) step

/-! ## Calls and contexts -/

theorem scrub_none_of_carries {s : KernelState} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Control.scrubContext s = none := by
  cases hs : Control.scrubContext s with
  | none => rfl
  | some ctx => exact (not_carries_of_shown hs found carries).elim

/-- An edge whose source shows PID 1 makes no PID-1 call. -/
theorem no_call_of_shown {y : Edge} {ctx : ThreadContext} (shown : Control.scrubContext y.before = some ctx)
    {c : Call} (call : y.call = some c) : c.tid ≠ pid1 := by
  intro pid
  obtain ⟨task, entry, found, carries, _⟩ := Pid1Entries.carried_of_call call pid
  exact not_carries_of_shown shown found carries

/-- A run edge makes no call. -/
theorem no_call_of_run {y : Edge} {i : StepInputs} (run : y.decision = .run i) {c : Call}
    (call : y.call = some c) : False := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩ <;> rw [run] at d <;> cases d

/-- A PID-1 call's saved entry was issued at a measured SYSCALL of its number. -/
theorem call_site {y : Edge} {c : Call} (mi : MachineInv y.before) (call : y.call = some c)
    (pid : c.tid = pid1) :
    ∃ task entry pc, y.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = pc + 2 ∧ (pc.toNat, c.nr) ∈ Coverage.syscallRows ∧
      Here y.before (Pid1Prov.savedIssueContext entry) ∧ (Pid1Prov.savedIssueContext entry).RIP = pc :=
  call_site_of_machine mi call pid

/-- A step from a state hiding PID 1's context to one showing it completes PID 1's saved call,
whose return point is the shown PC. (a copy of `Sub.Kept`'s private `hidden_install`.) -/
theorem hidden_install {h w} {e : Edge} {target : BitVec 64}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (shown : parentAt e.after target) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = target := by
  obtain ⟨ctx, shownCtx, rip⟩ := shown
  have idle : ¬ Control.selected e.before := fun selected => by
    have live := Control.activeContext selected.1 selected.2
    rw [hidden] at live
    cases live
  have unparked : ∀ task saved, e.before.external.task? pid1 = some task →
      task.phase ≠ .parked saved := by
    intro task saved found phase
    simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at hidden
  have measured : ∀ {held : ThreadContext}, Coverage.Source e.before held →
      ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
        held.RIP = entry.returnPoint.rip := by
    rintro held (⟨selected, _⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩)
    · exact (idle selected).elim
    · exact (unparked task held found phase).elim
    · exact ⟨task, entry, found, carries, rfl⟩
  have frame := peerContextFrame inv mi step (fun _ _ => idle)
  cases lookup : e.after.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shownCtx
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have user : (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        have live := Control.activeContext (s := e.after) current user
        obtain rfl : ThreadContext.capture e.after = ctx := Option.some.inj (live.symm.trans shownCtx)
        obtain ⟨held, source, rip', _⟩ := frame.live ⟨current, user⟩
        obtain ⟨t, en, found, carries, r⟩ := measured source
        exact ⟨t, en, found, carries, r.symm.trans (rip'.symm.trans rip)⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at shownCtx
    | parked saved =>
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using shownCtx
      subst eq
      obtain ⟨prev, was, kept | ⟨selected, _⟩⟩ := frame.task task lookup
      · rw [phase] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact (unparked prev _ was same).elim
        · exact ⟨prev, entry, was, carries, rip⟩
      · exact (idle selected).elim
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at shownCtx

/-- A PID-1 call that records a value shows PID 1 at the return point of its saved entry. -/
theorem completion_shown (parts : PartsOfInv) {h w w'} {y : Edge}
    (inv : Invariant installed h y.before w) (invA : Invariant installed (h ++ [y]) y.after w')
    (step : Engine.step P y.before y.decision = .next y.after y.events)
    {c : Call} (call : y.call = some c) (pid : c.tid = pid1) {n : Int} (res : c.result = some n) :
    ∃ ctx task entry, Control.scrubContext y.after = some ctx ∧
      y.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      ctx.RIP = entry.returnPoint.rip := by
  obtain ⟨task, entry, found, carries, _⟩ := Pid1Entries.carried_of_call call pid
  have value := Pid1Entries.call_value call
  rw [res, pid] at value
  have shown : ∃ ctx, Control.scrubContext y.after = some ctx := by
    unfold Contracts.Attempt.callValue at value
    cases lookup : y.after.external.task? pid1 with
    | none => simp [lookup] at value
    | some t =>
      cases phase : t.phase with
      | user =>
        have cur := (taskPhases parts invA).user pid1 t lookup phase
        have user : (y.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        exact ⟨_, Control.activeContext cur user⟩
      | parked saved =>
        exact ⟨saved, by simp [Control.scrubContext, lookup, phase, bind, Option.bind, pure]⟩
      | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
        simp [lookup, phase] at value
  obtain ⟨ctx, shownCtx⟩ := shown
  obtain ⟨task', entry', found', carries', ret⟩ :=
    hidden_install inv (parts inv).machine step (scrub_none_of_carries found carries) ⟨ctx, shownCtx, rfl⟩
  cases Option.some.inj (found.symm.trans found')
  cases carries_inj carries carries'
  exact ⟨ctx, task, entry, shownCtx, found, carries, ret.symm⟩

/-- An edge that ends PID 1's saved call and shows PID 1 is a PID-1 call. -/
theorem arrival_call (parts : PartsOfInv) (blockedRes : BlockedShownByResume) {h w} {y : Edge}
    (inv : Invariant installed h y.before w)
    (step : Engine.step P y.before y.decision = .next y.after y.events)
    {task : Task} {entry : SyscallEntry} (found : y.before.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) {ctx : ThreadContext}
    (shown : Control.scrubContext y.after = some ctx) :
    ∃ c, y.call = some c ∧ c.tid = pid1 := by
  obtain ⟨b, d, a, es⟩ := y
  dsimp only at found step shown ⊢
  rcases carries with p | ⟨wait, bl⟩ | ⟨code, ir⟩
  · have cur := (taskPhases parts inv).pending pid1 task entry found p
    obtain ⟨call, pending, _, _⟩ := LinuxUserProofs.pendingSyscall?_of cur found p
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      have cur' : b.external.current = some pid1 := cur
      have pend' : b.external.pendingSyscall? pid1 = some call := pending
      simp [Edge.call, cur', pend']
    · obtain ⟨_, found', _⟩ :=
        pending_nonreply_frame cur found p (fun a eq => isReply ⟨a, eq⟩) step
      rw [scrub_none_of_carries found' (.inl p)] at shown
      cases shown
  · obtain ⟨answers, rfl⟩ := blockedRes inv found bl step (by rw [shown]; simp)
    simp [Edge.call, found, bl]
  · exact ((parts inv).machine.pid1Ctx.not_interrupted found ir).elim

/-! ## PID 1's next own instruction -/

/-- After an edge that shows PID 1's context `ctx`, the other tasks keep it until PID 1's next own
instruction, which starts from it; with no such instruction, the endpoint shows it. -/
theorem next_own (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w) :
    ∀ (post : List Edge) {pre : List Edge} {e : Edge} {ctx : ThreadContext}, h = pre ++ e :: post →
      Control.scrubContext e.after = some ctx →
      Control.scrubContext s = some ctx ∨
      ∃ mid z rest, post = mid ++ z :: rest ∧ (∀ x ∈ mid, parentInstruction x = none) ∧
        Control.selected z.before ∧ (∃ i, z.decision = .run i) ∧ ThreadContext.capture z.before = ctx
  | [], pre, e, ctx, split, shown => by
    have reach : Reached installed (pre ++ e :: []) s := split ▸ inv.reached
    rcases (after_edge reach).2 with ⟨_, rfl⟩ | ⟨x, post, eq, _⟩
    · exact .inl shown
    · cases eq
  | x :: post, pre, e, ctx, split, shown => by
    have reach : Reached installed (pre ++ e :: x :: post) s := split ▸ inv.reached
    obtain ⟨_, after⟩ := after_edge reach
    have xb : x.before = e.after := by
      rcases after with ⟨eq, _⟩ | ⟨x', post', eq, xb⟩
      · cases eq
      · cases eq; exact xb
    have split' : h = (pre ++ [e]) ++ x :: post := by simp [split]
    have reach' : Reached installed ((pre ++ [e]) ++ x :: post) s := split' ▸ inv.reached
    have stepX := (after_edge reach').1
    obtain ⟨cx, invX⟩ := inv_split inv split'
    have shownX : Control.scrubContext x.before = some ctx := by rw [xb]; exact shown
    cases own : parentInstruction x with
    | none =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX (parts invX).machine
        stepX own shownX
      rcases next_own parts inv post split' keep with left | ⟨mid, z, rest, eq, idle, sel, run, cap⟩
      · exact .inl left
      · refine .inr ⟨x :: mid, z, rest, by simp [eq], ?_, sel, run, cap⟩
        intro y mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact own
        · exact idle y m
    | some q =>
      obtain ⟨i, dec, selX, _⟩ := parentInstruction_source own
      refine .inr ⟨[], x, post, rfl, by simp, selX, ⟨i, dec⟩, ?_⟩
      exact Option.some.inj ((Control.activeContext selX.1 selX.2).symm.trans shownX)

end Sub.SealSite
end ProvableZdr.Gate.Proof
