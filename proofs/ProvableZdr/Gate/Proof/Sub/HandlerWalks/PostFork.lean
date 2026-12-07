import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Contracts.Reply.ForkEvents
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Pid1OpenSites.Launch

/-- The clock was sampled before a post-fork close, including the closes in cleanup. -/
def CloseSampled : Prop :=
  ∀ {h s w task entry i q}, Invariant installed h s w → SavedCall h s task entry 3 →
    ¬ Prepare h s → Active h i q → q.t.isSome = true

theorem closeSampled_of_postForkSampled (sampled : PostForkSampled) : CloseSampled :=
  fun inv saved post active => sampled inv saved post active

/-- The entry supplying the observed registers also supplies the file. A resume resolves the
held description even if its saved descriptor number has since been reused. -/
theorem saved_of_call {h} {e : Edge} {c : Call} (site : siteAt h e.before = .launch)
    (call : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, SavedCall h e.before task entry c.nr ∧
      c.args = Engine.syscallArguments entry.context ∧ e.callFile c = savedFile e.before task entry := by
  cases dec : e.decision with
  | reply answers =>
    obtain ⟨ref, _, nr, args, _⟩ := Contracts.Attempt.call_reply dec call
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
    exact ⟨ref.task, ref.entry, ⟨site, who ▸ found, Or.inl phase, nr.symm⟩, args,
      by simp [Edge.callFile, dec, savedFile, phase, args, who]⟩
  | resume tid answers =>
    obtain ⟨pid, task, entry, wait, found, phase, nr, args, _⟩ := Contracts.Attempt.call_resume dec call
    have parent := pid.symm.trans who
    exact ⟨task, entry, ⟨site, parent ▸ found, Or.inr ⟨wait, phase⟩, nr.symm⟩, args,
      by
        cases head : wait.references.head? <;>
          simp [Edge.callFile, dec, found, savedFile, phase, Task.heldWait, head, bind, Option.bind]⟩
  | _ => simp [Edge.call, dec] at call

theorem Active.unique {h i q j a} (left : Active h i q) (right : Active h j a) :
    i = j ∧ q = a := by
  obtain rfl := Option.some.inj (left.1.symm.trans right.1)
  exact ⟨rfl, Option.some.inj (left.2.symm.trans right.2)⟩

theorem active_not_receiving {h i q} (active : Active h i q) :
    ¬ Contracts.Wire.Receiving (monAt installed h).session.phase := by
  obtain ⟨a, _, phase⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active i active.1
  generalize (monAt installed h).session.phase = p at *
  intro receiving
  cases receiving <;> exact phase

theorem pending_of_active {h s w i q} (inv : Invariant installed h s w) (active : Active h i q) :
    (monAt installed h).session.pending.size < 8 :=
  inv.endpoint.memory.sendPending (active_not_receiving active)

/-- Inputs which a post-fork syscall can feed to the reference session. -/
inductive LaunchInput : Input → Prop
  | forkResult (ok : Bool) : LaunchInput (.forkResult ok)
  | wake (when : Nat) : LaunchInput (.wake when)
  | engine (status marker out) : LaunchInput (.engine status marker out)
  | waitError : LaunchInput .waitError
  | fatal : LaunchInput .fatal

open Contracts.Attempt (advance_def drain_def emit_def pause_def noChild_def
  sealBeforeSleep_def sendFrame_def)

private theorem advance_pending {session : Session} {input : Input} (short : session.pending.size < 8)
    (allowed : LaunchInput input) :
    ((privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance) session input).pending.size < 8 := by
  have sealedPending (s : Session) (k : Keys) (i r : Nat) (ending : Ending) (out : ByteArray)
      (prior : s.pending.size < 8) :
      ((privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sealBeforeSleep)
        s k i r ending out).pending.size < 8 := by
    rw [sealBeforeSleep_def]
    split
    · exact (by decide : 0 < 8)
    · exact prior
  cases allowed with
  | forkResult ok =>
    cases ok <;> cases ph : session.phase <;> rw [advance_def, ph] <;> first
      | exact short
      | exact sealedPending _ _ _ _ _ _ short
  | wake when =>
    cases ph : session.phase <;> rw [advance_def, ph] <;> first
      | exact short
      | (dsimp only; split <;> exact short)
  | engine status marker out =>
    cases ph : session.phase <;> rw [advance_def, ph] <;> first
      | exact short
      | exact sealedPending _ _ _ _ _ _ short
  | waitError | fatal =>
    cases ph : session.phase <;> rw [advance_def, ph] <;> first | exact short | exact (by decide : 0 < 8)

theorem pending_of_session {h s w i q} {session : Session} {input : Option Input}
    (inv : Invariant installed h s w) (active : Active h i q)
    (state : session = match input with
      | none => (monAt installed h).session
      | some x => Spec.Gate.step (monAt installed h).session x)
    (inputs : ∀ x, input = some x → LaunchInput x) : session.pending.size < 8 := by
  have old := pending_of_active inv active
  cases input with
  | none => exact state ▸ old
  | some x =>
    rw [state]
    let advanced := (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance)
      (monAt installed h).session x
    have short : advanced.pending.size < 8 := advance_pending old (inputs x rfl)
    change ((privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain)
      (advanced.pending.size / 8 + 1) advanced).pending.size < 8
    rw [drain_def]
    simp only [Id.run, short, decide_true, Bool.or_true, ite_true, pure]

/-- At a non-clock edge a deadline overflow in the extended history already occurred in
the source history. -/
theorem overflowSeen_iff {h : List Edge} {e : Edge} {c} (call : e.call = some c)
    (number : c.nr ≠ 228) : OverflowSeen (h ++ [e]) ↔ OverflowSeen h := by
  constructor
  · rintro ⟨x, member, overflow⟩
    rcases List.mem_append.mp member with earlier | last
    · exact ⟨x, earlier, overflow⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨recorded, _, seen, _, clock, _⟩ := overflow
      cases Option.some.inj (call.symm.trans seen)
      exact (number clock).elim
  · rintro ⟨x, member, overflow⟩
    exact ⟨x, List.mem_append_left _ member, overflow⟩

theorem noOverflow_of_child {h s w i q tid} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = some tid) : ¬ OverflowSeen h := by
  intro seen
  obtain ⟨_, ⟨j, a, _, act, lookup, _, _, absent, _⟩, _⟩ := inv.endpoint.overflow seen
  obtain ⟨_, rfl⟩ := Active.unique active (j := j) ⟨act, lookup⟩
  rw [absent] at child
  contradiction

theorem noOverflow_of_scheduled_phase {h s w} (inv : Invariant installed h s w)
    (phase : (∃ k i t r, (monAt installed h).session.phase = .forking k i t r) ∨
      ∃ k i t r, (monAt installed h).session.phase = .waitingToKill k i t r) :
    ¬ OverflowSeen h := by
  intro seen
  have cut := (inv.endpoint.overflow seen).1
  rcases phase with ⟨_, _, _, _, ph⟩ | ⟨_, _, _, _, ph⟩ <;> rw [ph] at cut <;> exact cut

theorem noOverflow_of_waited {h s w i q status} (inv : Invariant installed h s w)
    (active : Active h i q) (waited : q.waited = some status) : ¬ OverflowSeen h := by
  cases child : q.child with
  | some tid => exact noOverflow_of_child inv active child
  | none =>
    have good := (Contracts.Attempt.monitor_inv installed (history h)).good i q active.2
    have absent := good.2.2.2.2 child
    rw [waited] at absent
    contradiction

theorem parentInWindow_of_user {h : List Edge} {e : Edge}
    (user : Control.selected e.after → e.after.RIP.toNat ∈ wrapperRets) : ParentInWindow h e := by
  have rets : ∀ pc ∈ wrapperRets, ChildWindow pc := by decide
  exact fun _ _ current running => rets _ (user ⟨current, running⟩)

theorem wrapperRet_of_saved {h s task entry nr} (mi : MachineInv s)
    (saved : SavedCall h s task entry nr) (launch : nr ∈ launchNumbers) :
    entry.returnPoint.rip.toNat ∈ wrapperRets := by
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved.saved with ph | ⟨wait, ph⟩
    · exact mi.pid1Ctx.pending saved.found ph
    · exact mi.pid1Ctx.blocked saved.found ph
  obtain ⟨pc, ret, regs, _⟩ := measured
  have table : ∀ row ∈ Coverage.syscallRows, row.2 ∈ launchNumbers →
      (row.1 + 2) % 2^64 ∈ wrapperRets := by decide
  rw [ret]
  change (pc + 2).toNat ∈ wrapperRets
  rw [BitVec.toNat_add]
  exact table _ regs.row (saved.number ▸ launch)

/-- Provenance of either sink read before consulting the read result. -/
inductive ReadSiteFacts (e : Edge) (c : Call) (q : Attempt) : Prop
  | marker {file id status} : e.callFile c = some file → file.target = .pipe id →
      q.pipes[2]? = some id → q.waited = some status → q.marker = none →
      c.args.arg3 = 1 → ReadSiteFacts e c q
  | output {file id status marker k} : e.callFile c = some file → file.target = .pipe id →
      q.pipes[1]? = some id → q.waited = some status → q.marker = some marker →
      c.args.arg3 ≠ 0 → q.drained = false → q.kill = some k → (k = 0 ∨ k = -3) →
      ReadSiteFacts e c q

theorem readSiteFacts {h} {e : Edge} {c w i q} (inv : Invariant installed h e.before w)
    (site : siteAt h e.before = .launch) (cs : CallStep h e c i q) (nr : c.nr = 0)
    (markerSite : MarkerReadSite) (outputSite : OutputReadSite) : ReadSiteFacts e c q := by
  obtain ⟨task, entry, saved, args, file⟩ := saved_of_call site cs.call cs.tid
  rw [nr] at saved
  cases marker : q.marker with
  | none =>
    obtain ⟨f, id, status, found, pipe, index, waited, one⟩ := markerSite inv saved cs.active marker
    exact .marker (file.trans found) pipe index waited marker (args ▸ one)
  | some m =>
    obtain ⟨f, id, status, k, found, pipe, index, waited, count, drained, kill, ok⟩ :=
      outputSite inv saved cs.active marker
    exact .output (file.trans found) pipe index waited marker (args ▸ count) drained kill ok

theorem ReadSiteFacts.file {e c q} (site : ReadSiteFacts e c q) :
    ∃ file id, e.callFile c = some file ∧ file.target = .pipe id := by
  cases site with
  | marker found pipe _ _ _ _ => exact ⟨_, _, found, pipe⟩
  | output found pipe _ _ _ _ _ _ _ => exact ⟨_, _, found, pipe⟩

theorem ReadSiteFacts.waited {e c q} (site : ReadSiteFacts e c q) : ∃ status, q.waited = some status := by
  cases site with
  | marker _ _ _ waited _ _ => exact ⟨_, waited⟩
  | output _ _ _ waited _ _ _ _ _ => exact ⟨_, waited⟩

theorem ReadSiteFacts.row {e c q n bytes} (a : Monitor) (site : ReadSiteFacts e c q)
    (nonneg : 0 ≤ n) (returned : returnedBytes e c c.args.arg2 = some bytes)
    (bound : bytes.size ≤ c.args.arg3.toNat) : ∃ f, ReadRow e c a q n f := by
  cases site with
  | marker found pipe index waited noMarker count =>
    have size : bytes.size ≤ 1 := by simpa [count] using bound
    have sink : SinkRead e c q n _ bytes :=
      ⟨⟨_, found, pipe⟩, nonneg, by simp [waited], by simp [count], returned⟩
    exact ⟨_, .marker sink index noMarker size⟩
  | output found pipe index waited marker count drained kill ok =>
    have sink : SinkRead e c q n _ bytes :=
      ⟨⟨_, found, pipe⟩, nonneg, by simp [waited], count, returned⟩
    by_cases pos : 0 < n
    · exact ⟨_, .output sink index drained marker pos⟩
    · exact ⟨_, .eof sink index drained marker (by omega) kill ok⟩

theorem killRow_of_site {h w} {e : Edge} {c i q} (inv : Invariant installed h e.before w)
    (site : siteAt h e.before = .launch) (cs : CallStep h e c i q) (nr : c.nr = 62) (n : Int) :
    ∃ f, KillRow e c (monAt installed h) q n f := by
  obtain ⟨task, entry, saved, args, _⟩ := saved_of_call site cs.call cs.tid
  rw [nr] at saved
  obtain ⟨⟨j, a, tid, active, atIndex, eligible, child, _, _, target, _, proc⟩, sig⟩ := killSite inv saved
  obtain ⟨_, rfl⟩ := Active.unique cs.active (j := j) ⟨active, atIndex⟩
  obtain ⟨first, unwaited, waitOk, route⟩ := eligible
  have valid : KillTarget e c q tid :=
    ⟨child, args ▸ target, args ▸ sig, first, unwaited, waitOk, proc⟩
  cases cleanup : q.cleanupNeeded with
  | true => exact ⟨_, .cleanup valid cleanup⟩
  | false =>
    rcases route with needed | ⟨sleep, keys, j, deadline, phase⟩
    · rw [cleanup] at needed
      contradiction
    · exact ⟨_, .deadline valid cleanup sleep phase⟩

/-- A blocked PID-1 entry cannot be fork. An ordinary fork reply records its signed handler
result, even when allocation fails. Thus the no-result and zero-result arms need no transport. -/
theorem fork_completed {h s w d u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 57) :
    ∃ n, c.result = some n ∧ n ≠ 0 := by
  rcases fork_observation_origin call who nr with
    ⟨answers, reply, ref, pending, number⟩ | ⟨_, _, _, _, _, found, ph, number⟩
  · change d = .reply answers at reply
    subst d
    have fork : Engine.syscallNumber ref.entry.context = 57 := BitVec.toNat_inj.mp number
    obtain ⟨v, _, _, _, observed, bounds, _⟩ := Extra.ChildTrack.fork_return_state inv mi pending fork step
    cases Option.some.inj (call.symm.trans observed)
    exact ⟨_, rfl, by rcases bounds with neg | ⟨pos, _⟩ <;> omega⟩
  · exact (mi.pid1Ctx.blocked_number found ph number).elim

theorem forkRow_of_site {h} {e : Edge} {c w i q} {n : Int} (inv : Invariant installed h e.before w)
    (site : siteAt h e.before = .launch) (cs : CallStep h e c i q) (nr : c.nr = 57)
    (forkSite : ForkSite) (nonzero : n ≠ 0) :
    ∃ f, ForkRow e c (monAt installed h) q n f := by
  obtain ⟨task, entry, saved, _, _⟩ := saved_of_call site cs.call cs.tid
  rw [nr] at saved
  obtain ⟨_, _, _, _, _, _, active, phase, time, child⟩ := forkSite inv saved
  obtain ⟨_, rfl⟩ := Active.unique cs.active active
  exact ⟨_, .fork phase nonzero time child⟩

/-- A selected, completed parent call is visible at its return point. -/
theorem parentAfter_of_return {h : List Edge} {e : Edge} {task entry nr v}
    (mi : MachineInv e.before) (saved : SavedCall h e.before task entry nr)
    (nrMem : nr ∈ launchNumbers) (selected : Control.selected e.after)
    (returned : Machine.ThreadContext.capture e.after = entry.complete v) : ParentAfter e := by
  have ret := wrapperRet_of_saved mi saved nrMem
  have atRet : e.after.RIP.toNat ∈ wrapperRets := by
    have pc := congrArg Machine.ThreadContext.RIP returned
    change e.after.RIP = entry.returnPoint.rip at pc
    rw [pc]
    exact ret
  refine ⟨fun _ => atRet, fun _ => List.mem_append_right _ atRet, ?_, ?_⟩
  · intro t ctx row parked
    have user := selected.2
    simp [row, parked, Task.Phase.isUser] at user
  · intro t en row kept
    have user := selected.2
    rcases kept with pending | ⟨wait, blocked⟩
    · simp [row, pending, Task.Phase.isUser] at user
    · simp [row, blocked, Task.Phase.isUser] at user

/-- Both allocation branches have an empty event list and preserve the parent's NSM log.
The positive branch creates the child's parked context and changes its tables. -/
theorem fork_kernel_frame {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 57) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (siteAt h s = .launch → ParentAfter ⟨s,d,u,es⟩) := by
  rcases fork_observation_origin call who nr with
    ⟨answers, reply, ref, pending, number⟩ | ⟨_, _, _, _, _, found, ph, number⟩
  · change d = .reply answers at reply
    subst d
    have fork : Engine.syscallNumber ref.entry.context = 57 := BitVec.toNat_inj.mp number
    obtain ⟨r, dispatch, done_⟩ := launch_reply_dispatch inv pending step
    rw [fork] at dispatch
    have events := Contracts.Reply.fork_reply_events inv ref.selected dispatch done_
    obtain ⟨v, last, t, raw, observed, bounds, post, selected, capture⟩ :=
      Extra.ChildTrack.fork_return_state inv mi pending fork step
    have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
      rcases bounds with neg | ⟨lo, _⟩
      · have same := fork_nonpositive_keeps_kernel ref.selected (Int.le_of_lt neg) raw
        rw [post, same]
        rfl
      · let tid : Tid := ⟨v.toInt.toNat⟩
        have val : Int.ofNat tid.val = v.toInt := Int.toNat_of_nonneg (by omega)
        rw [← val] at observed lo
        exact (Extra.ChildTrack.forkCopies_quiet_of_reply inv mi pending fork step observed).1.nsmRequests
    obtain ⟨_, found, ph⟩ := pendingSyscall_lookup ref
    refine ⟨events, log, ?_⟩
    intro site
    have saved : SavedCall h s ref.task ref.entry 57 := ⟨site, found, .inl ph, number⟩
    exact parentAfter_of_return mi saved (by decide) selected capture
  · exact (mi.pid1Ctx.blocked_number found ph number).elim

private theorem saved_entry_unique {phase : Task.Phase} {entry other : SyscallEntry}
    (saved : Saved phase entry) (carried : Coverage.Carries phase other) : other = entry := by
  rcases saved with rfl | ⟨w, rfl⟩ <;> simp [Coverage.Carries] at carried <;> exact carried.symm

/-- A reply or resume uses the only saved PID-1 entry. Every visible successor context is the
completion of that entry, and any entry still in progress carries its original registers. -/
theorem parentAfter_of_call {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (site : siteAt h s = .launch)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr ∈ launchNumbers)
    (onCPU : u.external.current = some pid1 → Control.selected u)
    (blockable : c.result = none → c.nr ∈ [0, 1, 61, 230]) : ParentAfter ⟨s,d,u,es⟩ := by
  obtain ⟨task, entry, saved, _, _⟩ := saved_of_call site call who
  have ret := wrapperRet_of_saved mi saved nr
  have noRun : ∀ i, d = .run i → ¬Control.selected s := by
    rintro i rfl
    contradiction
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Pid1Stack.handlers inv mi step noRun
  have sameEntry {t en} (row : s.external.task? pid1 = some t) (carries : Coverage.Carries t.phase en) :
      en = entry := by
    cases Option.some.inj (row.symm.trans saved.found)
    exact saved_entry_unique saved.saved carries
  have visible (ctx : Machine.ThreadContext) (seen : Control.scrubContext u = some ctx) :
      ctx.RIP.toNat ∈ wrapperRets := by
    rcases frame.visible ctx seen with old | ⟨t, en, v, row, carried, rfl⟩
    · rcases saved.saved with ph | ⟨wait, ph⟩ <;>
        simp [Control.scrubContext, saved.found, ph, bind, Option.bind] at old
    · cases sameEntry row carried
      exact ret
  have user (selected : Control.selected u) : u.RIP.toNat ∈ wrapperRets :=
    visible _ (Control.activeContext selected.1 selected.2)
  refine ⟨user, fun current => List.mem_append_right _ (user (onCPU current)),
    fun _ _ row parked => visible _ (Pid1Stack.scrub_of_parked row parked), ?_⟩
  intro t en row kept
  have carries : Coverage.Carries t.phase en := kept.elim Or.inl (Or.inr ∘ Or.inl)
  obtain ⟨before, was, prev⟩ := frame.carries t en row carries
  have number : (Engine.syscallNumber en.context).toNat = c.nr := sameEntry was prev ▸ saved.number
  rw [number]
  apply blockable
  have result : c.result = (Contracts.Attempt.callValue u pid1).map BitVec.toInt := by
    rcases Contracts.Attempt.call_cases call with ⟨_, choice, _⟩ | ⟨_, choice⟩
    · obtain ⟨_, _, _, _, res⟩ := Contracts.Attempt.call_reply choice call
      simpa only [who] using res
    · obtain ⟨_, _, _, _, _, _, _, _, res⟩ := Contracts.Attempt.call_resume choice call
      simpa only [who] using res
  rcases kept with ph | ⟨wait, ph⟩ <;> simpa [Contracts.Attempt.callValue, row, ph] using result

/-- Resolve the monitor's file and number tests from the saved entry, including the held file
on a resume. A post-fork parent cannot write, and both of its possible reads are pipe reads. -/
theorem postFork_observation {h} {e : Edge} {c w i q} (inv : Invariant installed h e.before w)
    (site : siteAt h e.before = .launch) (cs : CallStep h e c i q) (post : ¬Prepare h e.before)
    (numbers : PostForkNumbers) (closeSite : ParentCloseSite) (markerSite : MarkerReadSite)
    (outputSite : OutputReadSite) :
    c.nr ∈ [0, 3, 57, 61, 62, 230] ∧
    (∀ other, e.call = some other → other.nr ∈ launchNumbers) ∧
    (∀ other f, e.call = some other → other.nr ∈ [0, 1] → e.callFile other = some f →
      ∃ id, f.target = .pipe id) ∧
    (c.nr ∈ [0, 3] → ∀ f, e.callFile c = some f → ∃ id, f.target = .pipe id) := by
  obtain ⟨task, entry, saved, _, file⟩ := saved_of_call site cs.call cs.tid
  have nr := numbers inv saved post
  have pipe (read : c.nr = 0) (f : OpenFile) (found : e.callFile c = some f) :
      ∃ id, f.target = .pipe id := by
    obtain ⟨other, id, atFile, target⟩ := (readSiteFacts inv site cs read markerSite outputSite).file
    cases Option.some.inj (atFile.symm.trans found)
    exact ⟨id, target⟩
  refine ⟨nr, ?_, ?_, ?_⟩
  · intro other seen
    cases Option.some.inj (cs.call.symm.trans seen)
    have subset : ∀ n ∈ [0, 3, 57, 61, 62, 230], n ∈ launchNumbers := by decide
    exact subset _ nr
  · intro other f seen rwNumber found
    cases Option.some.inj (cs.call.symm.trans seen)
    have unique : ∀ n ∈ [0, 3, 57, 61, 62, 230], n ∈ [0, 1] → n = 0 := by decide
    exact pipe (unique _ nr rwNumber) f found
  · intro rc f found
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at rc
    rcases rc with read | close
    · exact pipe read f found
    · exact closeSite inv (close ▸ saved) post f (file.symm.trans found)

/-- A previously observed overflow rules out all post-fork calls except close. -/
theorem overflow_only_close {h} {e : Edge} {c w i q} (inv : Invariant installed h e.before w)
    (site : siteAt h e.before = .launch) (cs : CallStep h e c i q) (post : ¬Prepare h e.before)
    (numbers : PostForkNumbers) (forkSite : ForkSite) (sleepSite : SleepSite)
    (waitSite : WaitSite) (markerSite : MarkerReadSite) (outputSite : OutputReadSite)
    (seen : OverflowSeen h) : c.nr = 3 := by
  obtain ⟨task, entry, saved, _, _⟩ := saved_of_call site cs.call cs.tid
  have cases_ := numbers inv saved post
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at cases_
  rcases cases_ with read | close | fork | wait | kill | sleep
  · obtain ⟨_, waited⟩ := (readSiteFacts inv site cs read markerSite outputSite).waited
    exact (noOverflow_of_waited inv cs.active waited seen).elim
  · exact close
  · obtain ⟨_, _, _, _, _, _, _, phase, _⟩ := forkSite inv (fork ▸ saved)
    exact (noOverflow_of_scheduled_phase inv (.inl ⟨_, _, _, _, phase⟩) seen).elim
  · obtain ⟨_, _, _, active, child, _⟩ := waitSite inv (wait ▸ saved)
    exact (noOverflow_of_child inv active child seen).elim
  · obtain ⟨⟨_, _, _, active, lookup, _, child, _⟩, _⟩ := killSite inv (kill ▸ saved)
    exact (noOverflow_of_child inv ⟨active, lookup⟩ child seen).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, phase, _⟩ := sleepSite inv (sleep ▸ saved)
    exact (noOverflow_of_scheduled_phase inv (.inr ⟨_, _, _, _, phase⟩) seen).elim

/-- At a wrapper return no cleanup or truncate-open PC is live. A close can therefore carry
the overflow obligation using just the old log, monitor fields, and descriptor removal. -/
theorem overflow_of_close {h} {e : Edge} {c w} (inv : Invariant installed h e.before w)
    (call : e.call = some c) (nr : c.nr = 3) (after : ParentAfter e)
    (unchanged : OverflowSeen h →
      (monAt installed (h ++ [e])).session = (monAt installed h).session ∧
      (monAt installed (h ++ [e])).active = (monAt installed h).active ∧
      (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts ∧
      (monAt installed (h ++ [e])).truncateAttempted = (monAt installed h).truncateAttempted)
    (pipes : NoGatePipes e.before → NoGatePipes e.after) :
    OverflowCleanup installed (h ++ [e]) e.after := by
  intro extended
  have seen := (overflowSeen_iff call (by omega)).mp extended
  obtain ⟨phase, attempt, oldPipes⟩ := inv.endpoint.overflow seen
  obtain ⟨session, active, attempts, truncated⟩ := unchanged seen
  refine ⟨session ▸ phase, ?_, ?_⟩
  · simpa only [active, attempts] using attempt
  · rintro (⟨current, cleanup⟩ | attempted)
    · have disjoint : ∀ pc ∈ wrapperSyscalls ++ wrapperRets,
          pc ∉ ReleasePC.cleanup :: ReleasePC.truncateOpens := by decide
      exact (disjoint _ (after.live current) cleanup).elim
    · exact pipes (oldPipes (.inr (truncated ▸ attempted)))

/-- The only memory observation required by a collecting wait is the four-byte status local.
Errors, a blocked call, and a reply that fails the target check require no readback. -/
def WaitStatusCopy : Prop :=
  ∀ {h s w d u es c} {tid : Tid}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    c.tid = pid1 → c.nr = 61 → c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 →
    c.result = some (Int.ofNat tid.val) → ∃ bytes, memory u pid1 c.args.arg2.toNat 4 = some bytes

/-- The count delivered by a nonnegative pipe read fits the requested count, and the reported
prefix is readable from the parent after the wrapper returns. -/
def ReadCopy : Prop :=
  ∀ {h s w d u es c i q n}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    Engine.step P s d = .next u es → CallStep h ⟨s,d,u,es⟩ c i q → c.nr = 0 →
    ReadSiteFacts ⟨s,d,u,es⟩ c q → c.result = some n → 0 ≤ n →
    ∃ bytes, returnedBytes ⟨s,d,u,es⟩ c c.args.arg2 = some bytes ∧ bytes.size ≤ c.args.arg3.toNat

/-- A completed wait at either parent call site has a transport row unless the nonnegative
result mismatches the requested child, which sends the monitor a fatal input. -/
theorem waitRow_of_status {h s w d u es c i q n} (inv : Invariant installed h s w)
    (site : siteAt h s = .launch)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr = 61) (result : c.result = some n)
    (waitSite : WaitSite) (copy : ∀ {tid : Tid}, c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 →
      c.result = some (Int.ofNat tid.val) → ∃ bytes, memory u pid1 c.args.arg2.toNat 4 = some bytes) :
    (∃ f, WaitRow ⟨s,d,u,es⟩ c (monAt installed h) q n f) ∨
    ∃ tid, q.child = some tid ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0 ∧
      0 ≤ n ∧ n ≠ Int.ofNat tid.val := by
  by_cases negative : n < 0
  · exact .inl ⟨_, .failed negative⟩
  obtain ⟨task, entry, saved, args, _⟩ := saved_of_call site cs.call cs.tid
  obtain ⟨_, _, tid, active, child, target, flags⟩ := waitSite inv (nr ▸ saved)
  obtain ⟨_, rfl⟩ := Active.unique cs.active active
  have arg1 : c.args.arg1 = BitVec.ofNat 64 tid.val := args ▸ target
  have arg3 : c.args.arg3 = 0 := args ▸ flags
  by_cases matchTid : n = Int.ofNat tid.val
  · obtain ⟨bytes, copied⟩ := copy arg1 arg3 (matchTid ▸ result)
    exact .inl ⟨_, .collected child matchTid arg1 arg3 copied⟩
  · exact .inr ⟨tid, child, arg1, arg3, by omega, matchTid⟩

theorem waitRow_of_site {h s w d u es c i q n} (inv : Invariant installed h s w)
    (mi : MachineInv s) (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr = 61) (result : c.result = some n)
    (waitSite : WaitSite) (copy : WaitStatusCopy) :
    (∃ f, WaitRow ⟨s,d,u,es⟩ c (monAt installed h) q n f) ∨
    ∃ tid, q.child = some tid ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0 ∧
      0 ≤ n ∧ n ≠ Int.ofNat tid.val :=
  waitRow_of_status inv site cs nr result waitSite (fun a b value => copy inv mi site step cs.call cs.tid nr a b value)

/-- A blocked observation cannot collect a child. Close, read and sleep also preserve
the fork/wait accounting for every return value. -/
theorem childAfter_kept {e : Edge} {c} (child : Option Tid) (call : e.call = some c)
    (who : c.tid = pid1) (nr : c.nr ∈ [0,3,61,230]) (wait : c.nr = 61 → c.result = none) :
    childAfter child e = child := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at nr
  rcases nr with read | close | waitNr | sleep
  · simp [childAfter, call, who, read]
  · simp [childAfter, call, who, close]
  · simp [childAfter, call, who, waitNr, wait waitNr]
  · simp [childAfter, call, who, sleep]

theorem lifetime_kept {h} {e : Edge} (life : ChildLifetime h e.before) (after : ParentAfter e)
    (accounting : childAfter (outstandingChild h) e = outstandingChild h)
    (tasks : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks)
    (groups : ∀ p, p ∈ e.after.external.processes → p ∈ e.before.external.processes) :
    ChildLifetime (h ++ [e]) e.after :=
  life.advance accounting tasks groups (fun _ tracked => parentInWindow_of_user after.user _
    (by rwa [outstandingChild_snoc, accounting]))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
