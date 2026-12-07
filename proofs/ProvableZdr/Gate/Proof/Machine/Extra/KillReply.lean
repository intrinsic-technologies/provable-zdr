import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Reply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigKill
import ProvableZdr.Gate.Proof.Machine.ProcessKill

/-! PID 1's `kill` of its child. The handler raises wake flags on the child's rows, queues
`SIGKILL` on the child's group and may commit the group's exit; nothing else changes. The return
frame of `CallerEdit` is restated for such rows. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

namespace KillReply

/-- A row without its shared-signal wake flag. -/
def erase (t : Task) : Task := {t with sharedSignalWake := false}

/-- Every row is the source's up to its wake flag. -/
def WakeRows (k u : KernelData) : Prop := ∀ id, (u.task? id).map erase = (k.task? id).map erase

/-- Process rows keep their signal actions; their shared queues gain only signals that do
not stop. -/
def QueueKept (k u : KernelData) : Prop :=
  ∀ pid p, u.process? pid = some p → ∃ q, k.process? pid = some q ∧
    (∀ i ∈ p.sharedPending, i ∈ q.sharedPending ∨ Signal.defaultAction i.number ≠ .stop) ∧
    p.signalActions = q.signalActions

theorem WakeRows.of {k u : KernelData} (rows : WakeRows k u) {id t} (hit : u.task? id = some t) :
    ∃ t0, k.task? id = some t0 ∧ erase t = erase t0 := by
  have eq := rows id
  rw [hit] at eq
  cases h0 : k.task? id with
  | none => rw [h0] at eq; cases eq
  | some t0 => rw [h0] at eq; exact ⟨t0, rfl, Option.some.inj eq⟩

end KillReply
open KillReply

theorem Row.erase {base id} {t t0 : Task} (r : Row base id t0) (eq : erase t = erase t0) : Row base id t := by
  have ph : t.phase = t0.phase := by have := congrArg Task.phase eq; exact this
  have hw : t.heldWait = t0.heldWait := by have := congrArg Task.heldWait eq; exact this
  have sp : t.space = t0.space := by have := congrArg Task.space eq; exact this
  have rb : t.robustHead = t0.robustHead := by have := congrArg Task.robustHead eq; exact this
  have ew : t.exitWork = t0.exitWork := by have := congrArg Task.exitWork eq; exact this
  refine ⟨fun w held => r.held w (hw ▸ held), rb ▸ r.robust, fun w work => r.store w (ew ▸ work),
    fun c a bad => r.start c a (ph ▸ bad), fun e w bad => ?_⟩
  obtain ⟨old, was, phase, space⟩ := r.blocked e w (ph ▸ bad)
  exact ⟨old, was, phase, space.trans sp.symm⟩

theorem caller_frame_wake_return_at {h s u w tid old edited entry value answers es events grown k}
    (inv : Invariant installed h s w) (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some old)
    (oldPhase : old.phase = .syscall entry) (edit : TaskEdit old edited)
    (growth : KernelFrame.Grows s.external grown)
    (same : strip k = strip s.external)
    (atCaller : k.task? tid = some edited) (rows : WakeRows s.external k)
    (groups : QueueKept s.external k)
    (exe : ∀ id, (k.space? id).bind (·.executable) = (grown.space? id).bind (·.executable))
    (peersAt : ∀ id before e w, id ≠ tid → s.external.task? id = some before →
      before.phase = .blocked e w → k.space? before.space = grown.space? before.space)
    (done_ : Engine.completeSyscall P s tid ⟨.returns value,k,events⟩ = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have phase : edited.phase = .syscall entry := edit.phase.trans oldPhase
  have unregistered : edited.rseq = none := edit.rseq.trans (mi.childCalls.rseq tid old found)
  have robust : edited.robustHead = 0 := edit.robust.trans (stop.exitWork _ _ found).1
  have kCurrent : k.current = s.external.current := by have := congrArg KernelData.current same; exact this
  have editedAt : k.task? tid = some edited := atCaller
  obtain ⟨ref,pending,taskEq,entryEq⟩ := pendingSyscall?_of (k := k) (kCurrent.trans current) editedAt phase
  let next := Engine.resumeSyscall {s with external := k} ref (Engine.returnFromSyscall ref.entry value)
  let active := {ref.task with phase := Task.Phase.user}
  have row : next.external.task? tid = some active := by simp [next,active,Engine.resumeSyscall,task?_setTask]
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  case isTrue =>
    exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  simp only [pending] at done_
  change Engine.deliverSignals P next tid events = .next u es at done_
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have actions : Files.defaultActions k := by
    intro pid p hit sig
    obtain ⟨q,was,_,acts⟩ := groups pid p hit
    have := ready.actions pid q was sig
    simpa only [Process.action,acts] using this
  have live : Files.DeliveryReady next.external := by
    refine ⟨(congrArg (fun k => k.hostFacts.nestedPidNamespace) same).trans ready.root,?_,?_⟩
    · change ((k.setTask tid active).task? pid1).map _ = _
      by_cases same : tid = pid1
      · subst tid
        simpa only [task?_setTask,ite_true,Option.map_some,active,taskEq,edit.process,found] using ready.init
      · have kAt : ((k.setTask tid active).task? pid1).map Task.process =
            (s.external.task? pid1).map Task.process := by
          rw [task?_setTask,if_neg same]
          have := congrArg (Option.map Task.process) (rows pid1)
          simpa only [Option.map_map,Function.comp_def,erase] using this
        rw [kAt]
        exact ready.init
    · intro pid p hit
      exact actions pid p hit
  have inactive (t : Task) (hit : next.external.task? tid = some t) : t.rseq = none := by
    cases Option.some.inj (row.symm.trans hit)
    simpa only [active,taskEq] using unregistered
  have debug : clear entry.context := by
    have saved := saved_of_stop stop _ _ found
    rw [oldPhase] at saved
    exact saved
  have editRow : Row s.external tid edited := by
    refine ⟨?_,robust,?_,?_,?_⟩
    · simp [Task.heldWait,phase]
    · simp [Task.exitWork,phase]
    · simp [phase]
    · simp [phase]
  have setRes := (Resources.initial stop noStart).set tid found editRow edit.process edit.pending
  have resources : Resources s.external k := by
    refine ⟨(congrArg KernelData.openFiles same).trans setRes.files,
      (congrArg KernelData.sockets same).trans setRes.sockets,
      (congrArg KernelData.pipes same).trans setRes.pipes,
      (congrArg KernelData.nextPidIdentity same).trans setRes.ident,
      fun id t hit => ?_,?_⟩
    · by_cases here : id = tid
      · subst id
        cases Option.some.inj (atCaller.symm.trans hit)
        exact setRes.rows tid edited (by rw [task?_setTask,if_pos rfl])
      · obtain ⟨t0,was,eq⟩ := rows.of hit
        exact (setRes.rows id t0 (by rw [task?_setTask,if_neg (Ne.symm here)]; exact was)).erase eq
    intro id t p hit group i queued
    obtain ⟨q,was,pend,_⟩ := groups _ p group
    have viaRow (t0 : Task) (row : (s.external.setTask tid edited).task? id = some t0)
        (proc : t0.process = t.process) (pendEq : t0.pendingSignals = t.pendingSignals) :
        Signal.defaultAction i.number ≠ .stop := by
      rcases queued with own | shared
      · exact setRes.signals id t0 q row (proc ▸ was) i (.inl (pendEq ▸ own))
      · rcases pend i shared with old | quiet
        · exact setRes.signals id t0 q row (proc ▸ was) i (.inr old)
        · exact quiet
    by_cases here : id = tid
    · subst id
      cases Option.some.inj (atCaller.symm.trans hit)
      exact viaRow edited (by rw [task?_setTask,if_pos rfl]) rfl rfl
    · obtain ⟨t0,was0,eq⟩ := rows.of hit
      exact viaRow t0 (by rw [task?_setTask,if_neg (Ne.symm here)]; exact was0)
        (by have := congrArg Task.process eq; exact this.symm)
        (by have := congrArg Task.pendingSignals eq; exact this.symm)
  have refRow : Row s.external tid ref.task := taskEq ▸ editRow
  have after : Resources s.external next.external :=
    resources.set tid editedAt (refRow.active .user (.inl rfl)) (by simp [taskEq]) (by simp [taskEq])
  have savedEdit : saved k := by
    intro id t hit
    by_cases here : id = tid
    · subst id
      cases Option.some.inj (atCaller.symm.trans hit)
      simpa only [phase,savedClear] using debug
    · obtain ⟨t0,was,eq⟩ := rows.of hit
      have ph : t.phase = t0.phase := by have := congrArg Task.phase eq; exact this
      rw [ph]
      exact saved_of_stop stop id t0 was
  have initial : ScheduleState s.external next.external := ⟨after,saved_set savedEdit tid active True.intro⟩
  have final := initial.delivery live inactive done_
  have kept := ChildKept.default_delivery live done_
  have area := KernelFrame.delivery_storage live inactive done_
  have clearU : Machine.debugPending u = false := by
    apply (delivery_debug live done_).trans
    change Machine.debugPending ((Engine.returnFromSyscall ref.entry value).installUser {s with external := k}) = false
    change SavedDebug.clear ref.entry.context
    rw [entryEq]
    exact debug
  have executable (id) : (u.external.space? id).bind (·.executable) = (s.external.space? id).bind (·.executable) :=
    (kept.exe id).trans ((exe id).trans (growth.quiet.exe id))
  apply final.resources.stop stop executable (debug_of_saved final.saved (fun _ _ _ _ _ => clearU))
  · intro id task e target savedEntry
    obtain ⟨before,atNext,frame⟩ := kept.tasks id task target
    have was := saved_entry frame savedEntry
    by_cases same : id = tid
    · subst id
      cases Option.some.inj (row.symm.trans atNext)
      cases was
    · have nextAt : next.external.task? id = k.task? id := by
        change (k.setTask tid active).task? id = _
        rw [task?_setTask,if_neg (Ne.symm same)]
      obtain ⟨t0,oldAt,eq⟩ := rows.of (nextAt ▸ atNext)
      have was0 : entryOf t0.phase = some e := by
        have ph : before.phase = t0.phase := by have := congrArg Task.phase eq; exact this
        rw [← ph]; exact was
      exact issued_next (stop.issue id t0 e oldAt was0) _ ⟨_,oldAt,was0⟩ ⟨_,target,savedEntry⟩
  · intro id before new e wait seen _ blocked _ space _ _ args
    have ne : tid ≠ id := by
      rintro rfl
      cases Option.some.inj (found.symm.trans seen)
      rw [oldPhase] at blocked
      cases blocked
    have eq : u.external.space? new.space = grown.space? before.space := by
      rw [← space]
      exact (congrArg (fun m => m.get? before.space) area.spaces).trans (peersAt id before e wait (Ne.symm ne) seen blocked)
    have disk : u.external.fileSystem = grown.fileSystem := by
      have stored := congrArg KernelData.fileSystem area.fields
      have kept : k.fileSystem = s.external.fileSystem := by
        have := congrArg KernelData.fileSystem same; exact this
      have grew : grown.fileSystem = s.external.fileSystem := by
        have := congrArg KernelData.fileSystem (CopyGrowth.kernel_after_growth growth); exact this
      rw [grew,← kept]
      exact stored
    exact waitArgs_of_space (s := {s with external := grown}) eq disk (CopyGrowth.waitArgs_after_growth growth args)

namespace KillReply

theorem wake_fields (k : KernelData) (g : ProcessId) (t : Tid) (sig : Nat) :
    strip (k.wakeForSignal g t sig).1 = strip k ∧ (k.wakeForSignal g t sig).1.spaces = k.spaces ∧
      (k.wakeForSignal g t sig).1.openFiles = k.openFiles ∧ (k.wakeForSignal g t sig).1.kvm = k.drivers.kvm := by
  unfold KernelData.wakeForSignal
  dsimp only
  repeat' first | exact ⟨rfl, rfl, rfl, rfl⟩ | split

theorem wake_rows (k : KernelData) (g : ProcessId) (t : Tid) (sig : Nat) :
    WakeRows k (k.wakeForSignal g t sig).1 := by
  have one (m : KernelData) (x : Tid) (rows : WakeRows k m) :
      WakeRows k (m.modifyTask x fun task => {task with sharedSignalWake := true}) := by
    intro id
    rw [task?_modifyTask]
    split
    · subst x
      rw [← rows]
      cases m.task? _ <;> rfl
    · exact rows id
  unfold KernelData.wakeForSignal
  dsimp only
  repeat' first | exact fun _ => rfl | exact one _ _ (fun _ => rfl) | split

theorem wake_groups (k : KernelData) (g : ProcessId) (t : Tid) (sig : Nat) :
    GroupsKept k (k.wakeForSignal g t sig).1 := by
  have keepTasks (m : KernelData) (x : Tid) (f : Task → Task) (old : GroupsKept k m) :
      GroupsKept k (m.modifyTask x f) := fun pid p hit => old pid p hit
  unfold KernelData.wakeForSignal
  dsimp only
  repeat' first
    | exact GroupsKept.refl k
    | exact keepTasks _ _ _ (GroupsKept.refl k)
    | exact keepTasks _ _ _ ((GroupsKept.refl k).modify _ _ (fun _ => rfl) (fun _ => rfl))
    | split

/-- The kernel fields the kill leaves: all but rows' wake flags and the target's process row. -/
theorem kill_frame {k u : KernelData} {group tid} (effect : KfSigkill.KillQ k group tid u) :
    strip u = strip k ∧ u.spaces = k.spaces ∧ WakeRows k u ∧ u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm := by
  obtain ⟨strip', spaces, files, kvm⟩ := wake_fields k group tid Signal.SIGKILL
  cases effect with
  | unchanged => exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
  | queued q _ _ _ => exact ⟨strip'.trans rfl, spaces.trans rfl, wake_rows k group tid _, files.trans rfl, kvm.trans rfl⟩
  | committed q _ _ => exact ⟨strip'.trans rfl, spaces.trans rfl, wake_rows k group tid _, files.trans rfl, kvm.trans rfl⟩

theorem kill_queue {k u : KernelData} {group tid} (effect : KfSigkill.KillQ k group tid u) : QueueKept k u := by
  have base := wake_groups k group tid Signal.SIGKILL
  have queued (q : List Signal.Info) (hq : ∀ i ∈ q, (∃ p, k.process? group = some p ∧ i ∈ p.sharedPending) ∨
      i.number = Signal.SIGKILL) :
      QueueKept k ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group
        fun p => {p with sharedPending := q}) := by
    intro pid p hit
    rw [Procs.process?_modifyProcess] at hit
    split at hit
    · rename_i same; subst same
      obtain ⟨p',was,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨q0,at0,_,acts⟩ := base _ p' was
      refine ⟨q0,at0,fun i mem => ?_,acts⟩
      rcases hq i mem with ⟨p0,h0,m0⟩ | kill
      · obtain rfl := Option.some.inj (h0.symm.trans at0); exact .inl m0
      · exact .inr (by rw [kill]; decide)
    · obtain ⟨q0,at0,pend,acts⟩ := base pid p hit
      exact ⟨q0,at0,fun i mem => .inl (pend ▸ mem),acts⟩
  cases effect with
  | unchanged => exact fun pid p hit => ⟨p,hit,fun i mem => .inl mem,rfl⟩
  | queued q hq _ _ => exact queued q hq
  | committed q hq _ =>
    intro pid p hit
    rw [Procs.process?_modifyProcess] at hit
    split at hit
    · rename_i same; subst same
      obtain ⟨p',was,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact queued q hq _ p' was
    · exact queued q hq pid p hit

/-- A handler's returned outcome and result kernel, after the driver sweep that follows a
return. -/
theorem dispatch_returning {R : KernelData → Prop} {k : KernelData} {nr raw answers cpu result handler}
    (free : ∀ {v}, R v → VM.NoKvm v) (catalogAt : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      (∃ v, out = .returns v) ∧ R last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    (∃ v, result.outcome = .returns v) ∧ R result.kernel := by
  unfold Syscalls.execute at ran
  rw [catalogAt] at ran
  obtain ⟨last, wrapped, finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out, mid, act, tail⟩ := run_bind_ok wrapped
  dsimp only at tail
  split at tail
  · obtain ⟨ret, keep⟩ := body act
    obtain ⟨t, c1, lookup, tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok tail
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (free keep).allKvmReferenced] at sweep
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [← same] at tail
    obtain ⟨o, l⟩ := Prod.mk.inj (Except.ok.inj tail)
    obtain ⟨v, hv⟩ := ret
    exact ⟨⟨v, o.symm.trans hv⟩, l ▸ keep⟩
  · obtain ⟨ret, keep⟩ := body act
    obtain ⟨o, l⟩ := Prod.mk.inj (Except.ok.inj tail)
    obtain ⟨v, hv⟩ := ret
    exact ⟨⟨v, o.symm.trans hv⟩, l ▸ keep⟩

end KillReply

/-- PID 1's `kill` of its child with `SIGKILL` keeps every blocked peer's saved ranges and
queues only a terminating signal. -/
theorem kill_reply_step {h s u w answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  let args := Engine.syscallArguments call.entry.context
  obtain ⟨present, phase', selected⟩ := Contracts.Attempt.ref_task call
  obtain ⟨target, sig⟩ := inv.endpoint.refined.kill.pending call.task call.entry present (.inl phase')
    (by rw [number]; rfl)
  obtain ⟨_, _, childTid, _, _, _, _, lo, hi, arg, groupAt, family, groupFound, _⟩ := target
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = childTid := by
    simpa only [args, arg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = childTid.val := congrArg Tid.val decoded
  have positive := BitVec.toInt_eq_toNat_of_lt (x := args.arg1.setWidth 32) (by
    rw [idNat]
    change childTid.val < 2^22 at hi
    omega)
  obtain ⟨parent, hit, owner, _⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (hit.symm.trans present)
  let R := KfSigkill.KillQ s.external childTid.toProcessId ⟨(args.arg1.setWidth 32).toNat⟩
  have free {k} (effect : R k) : VM.NoKvm k := by
    obtain ⟨_, _, _, files, kvm⟩ := KillReply.kill_frame effect
    exact ⟨by rw [files]; exact mi.pid1.noKvm.files, by rw [kvm]; exact mi.pid1.noKvm.vms⟩
  obtain ⟨⟨v,returned⟩,effect⟩ := KillReply.dispatch_returning (R := R) free
    (rfl : catalog.lookup 62 = some Kill.execute) (fun {last out} run => by
      obtain ⟨n, rfl, effect, _⟩ := KfSigkill.kill_child_effect_q args selected present owner
        (group := childTid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
        (by intro eq; have same := congrArg ProcessId.val eq; change childTid.val = 1 at same; omega)
        (by change ((Engine.syscallArguments call.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
        (by rw [positive, idNat]; omega) (by rw [positive, idNat]; exact_mod_cast hi) run
      exact ⟨⟨n, rfl⟩, effect⟩) ran
  obtain ⟨same, spaces, rows, _, _⟩ := KillReply.kill_frame effect
  have groups := KillReply.kill_queue effect
  obtain ⟨edited, atCaller, eq⟩ : ∃ e, r.kernel.task? pid1 = some e ∧ erase e = erase call.task := by
    have := rows pid1
    rw [present] at this
    cases h0 : r.kernel.task? pid1 with
    | none => rw [h0] at this; cases this
    | some e => rw [h0] at this; exact ⟨e, rfl, Option.some.inj this⟩
  have field {α : Type} (g : Task → α) (keep : ∀ t, g (erase t) = g t) : g edited = g call.task := by
    rw [← keep edited, ← keep call.task, eq]
  have edit : TaskEdit call.task edited :=
    ⟨field Task.phase (fun _ => rfl), field Task.process (fun _ => rfl),
      fun i m => by rw [field Task.pendingSignals (fun _ => rfl)] at m; exact m,
      field Task.rseq (fun _ => rfl), field Task.robustHead (fun _ => rfl), field Task.space (fun _ => rfl)⟩
  obtain ⟨out,kernel,events⟩ := r
  cases returned
  apply caller_frame_wake_return_at inv stop mi noStart current found phase edit .refl same atCaller rows groups
    _ _ finish
  · intro id
    exact congrArg (fun m => (m.get? id).bind (·.executable)) spaces
  · intro id before e w _ _ _
    exact congrArg (fun m => m.get? before.space) spaces

end ProvableZdr.Gate.Proof.Extra.KernelStop
