import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePipe
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDelivery
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs.Retry.Write

private abbrev Normal (op : SysM (BitVec 64)) := Produces op (fun v => Errno.restartCode? v = none)

private theorem ordinaryEffect (v : BitVec 64) (k : KernelData) (ok : Errno.restartCode? v = none) :
    Normal (applyEffect (.returning v k)) := by
  rintro _ _ _ ⟨⟩
  exact ok

private theorem ordinaryPure (v : BitVec 64) (ok : Errno.restartCode? v = none) : Normal (pure v) :=
  fun ran => (Contracts.Attempt.pure_run ran).1 ▸ ok

private theorem storeValue (k : KernelData) (address pair n) : Normal (Prlimit64.storePair k address pair n) := by
  unfold Prlimit64.storePair
  repeat' first
    | (with_reducible apply ordinaryEffect; first | decide | split <;> decide)
    | (with_reducible apply ordinaryPure; first | decide | split <;> decide)
    | with_reducible apply produces_throw
    | with_reducible refine produces_bind (fun _ => ?_)
    | dsimp only
    | split

private theorem deniedValue (a : Prlimit64.Arguments) (k : KernelData) (tid : Tid) (p : ProcessId)
    (e : Errno) (nonnegative : ¬a.pid.toInt < 0)
    (target : a.pid = 0 ∨ ∃ t, k.task? ⟨a.pid.toNat⟩ = some t ∧ t.process = p)
    (allowed : Prlimit64.mayFailWith a (.of k a tid p) true e = true) : Errno.restartCode? e.result = none := by
  have inside : Prlimit64.Target.of k a tid p ≠ .outsideModel := by
    rcases target with zero | ⟨t,found,same⟩
    · simp [Prlimit64.Target.of,zero]
    · unfold Prlimit64.Target.of
      split <;> simp [found,same]
  cases form : Prlimit64.Target.of k a tid p <;> rw [form] at allowed
  case outsideModel => exact (inside form).elim
  all_goals
    have same {x y : Errno} (h : x.val = y.val) : x = y := by cases x; cases y; congr
    simp [Prlimit64.mayFailWith, Prlimit64.failureErrnos, nonnegative] at allowed
    have cases_ : e = Errno.EFAULT ∨ e = Errno.EPERM := by first | exact .inl (same allowed.2) | (rcases allowed with h | h; exact .inl (same h.2); first | exact .inr h | exact .inr (same h))
    rcases cases_ with rfl | rfl <;> decide

private theorem ifValue {p : Prop} [Decidable p] {a b : SysM (BitVec 64)}
    (yes : p → Normal a) (no : ¬p → Normal b) : Normal (if p then a else b) := by
  by_cases h : p
  · simpa only [ite_eq_left h] using yes h
  · simpa only [ite_eq_right h] using no h

private theorem throwBefore {α β : Type} {stop : Stop} {f : α → SysM β} {p : β → Prop} :
    Produces ((throw stop : SysM α) >>= f) p := by rintro _ _ _ ⟨⟩

private theorem earlyDenied {a e} (hit : (a && e == Errno.EFAULT) = true) : Errno.restartCode? e.result = none := by
  cases beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
  decide

private theorem checkedDenied {a : Prlimit64.Arguments} {k : KernelData} {tid : Tid} {p : ProcessId}
    {e : Errno} {input : Option (Option ResourceLimit)} {read}
    (allowed : Prlimit64.mayFailWith a (.of k a tid p) input.isSome e = true)
    (ok : input = some read) (positive : ¬a.pid.toInt < 0)
    (target : a.pid = 0 ∨ ∃ t, k.task? ⟨a.pid.toNat⟩ = some t ∧ t.process = p) :
    Errno.restartCode? e.result = none :=
  deniedValue a k tid p e positive target (by simpa only [ok,Option.isSome_some] using allowed)

set_option pp.maxSteps 500 in
set_option maxHeartbeats 1800000 in
private theorem limitValue (args : Prlimit64.Arguments) : Normal (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  dsimp only
  repeat' first
    | (with_reducible apply ordinaryPure; decide)
    | (with_reducible apply ordinaryEffect; decide)
    | with_reducible apply storeValue
    | (with_reducible apply ifValue <;> intro h)
    | with_reducible apply throwBefore
    | with_reducible apply produces_throw
    | with_reducible refine produces_bind (fun _ => ?_)
    | dsimp only
    | split
  all_goals apply ordinaryPure
  all_goals first
    | exact earlyDenied (by assumption)
    | (refine checkedDenied (by assumption) (by assumption) (by assumption) ?_
       first
         | (left; simpa using (show ¬(args.pid != 0) = true from by assumption))
         | (right; exact ⟨_,by assumption,Classical.byContradiction (fun ne => (show ¬(_ != _) = true from by assumption) (bne_iff_ne.mpr ne))⟩))

/-- A child's ordinary return may deliver its pending signals. Limits may change
the process row, but the group's queue must still be the source queue. -/
theorem childReturn {h s tid r v} (src : SourceFacts h s) (ready : Files.DeliveryReady r.kernel)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (out : r.outcome = .returns v) (normal : Errno.restartCode? v = none)
    (cur : r.kernel.current = some tid) (atTask : r.kernel.task? tid = some call.task)
    {old now : Process} (group : s.external.process? call.task.process = some old)
    (groupR : r.kernel.process? call.task.process = some now) (queue : now.sharedPending = old.sharedPending) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨_,source,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨next,pending,task,_⟩ := pendingSyscall?_of cur atTask phase
  simp only [Engine.completeSyscall, Rseq.guardTransition, Quiet.areasKept_of_source src.machine.childCalls.rseq,
    ite_true, out, normal, Option.isSome_none, Bool.false_eq_true, ite_false, pending]
  let ret := Engine.resumeSyscall {s with external := r.kernel} next (Engine.returnFromSyscall next.entry v)
  let resumed := {next.task with phase := .user}
  have row : ret.external.task? tid = some resumed := by simp [ret,resumed,Engine.resumeSyscall,task?_setTask]
  change Quiet.SafeResult (Engine.deliverSignals P ret tid r.events)
  apply childDelivery row (proc := now)
  · change r.kernel.process? next.task.process = some now
    rwa [task]
  · change next.task.rseqNotify = false
    rw [task]
    exact src.extra.prefixRest.noNotify _ _ source
  · change next.task.process ≠ ProcessId.namespaceInit
    rw [task,facts.leaders _ _ source]
    exact fun eq => child (congrArg ProcessId.leaderTid eq)
  · simpa only [ret, Engine.resumeSyscall, task?_setTask, ite_eq_right child] using ready.init
  · exact ready.actions _ _ groupR
  · intro i queued
    apply src.extra.stop.signals tid call.task old source group
    simpa only [resumed,task,queue] using queued

private structure LimitRows (tid : Tid) (t : Task) (old : Process) (k : KernelData) : Prop where
  current : k.current = some tid
  row : k.task? tid = some t
  group : ∃ p, k.process? t.process = some p ∧ p.sharedPending = old.sharedPending
  clean : VM.NoKvm k

private theorem LimitRows.same {tid t old k u} (held : LimitRows tid t old k)
    (tables : Contracts.Attempt.SameTables k u) : LimitRows tid t old u := by
  obtain ⟨p,atP,queued⟩ := held.group
  refine ⟨tables.current.trans held.current,?_,⟨p,?_,queued⟩,?_,?_⟩
  · simpa only [KernelData.task?,tables.tasks] using held.row
  · simpa only [KernelData.process?,tables.processes] using atP
  · rw [tables.openFiles]; exact held.clean.files
  · rw [tables.kvm]; exact held.clean.vms

private theorem LimitRows.modify {tid t old k} (held : LimitRows tid t old k) (id resource limit) :
    LimitRows tid t old (k.modifyProcess id fun g => {g with limits := g.limits.insert resource limit}) := by
  obtain ⟨p,atP,queued⟩ := held.group
  refine ⟨held.current,held.row,?_,held.clean.files,held.clean.vms⟩
  rw [Procs.process?_modifyProcess]
  split
  · rename_i eq
    subst id
    rw [atP]
    exact ⟨_,rfl,queued⟩
  · exact ⟨p,atP,queued⟩

theorem prlimitCompleted : Completed 302 := by
  intro h s w tid answers r inv src call pending turn number ran ready nonrestore needs
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨proc,group⟩ := Procs.row_process facts.tasks found
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs,_⟩ := src.machine.pid1Ctx.pending found phase
    have mem := regs.allowed
    rw [number] at mem
    exact (by decide : (302 : Nat) ∉ _) mem
  obtain ⟨v,mid,space,post,acted,out,sweep,final⟩ := Files.dispatch_return
    (show catalog.lookup 302 = some (Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (.decode raw))) from rfl) ran
  have initial : LimitRows tid call.task proc s.external :=
    ⟨cur,found,⟨proc,group,rfl⟩,src.machine.pid1.noKvm⟩
  obtain ⟨normal,held⟩ : Errno.restartCode? v = none ∧ LimitRows tid call.task proc mid.kernel := by
    apply KernelFrame.stack_retries (Q := fun x k => Errno.restartCode? x = none ∧ LimitRows tid call.task proc k) _ acted
    intro c last x grown body
    have start := grown.induct_state initial (fun k id a n m _ h => h.same (Contracts.Attempt.sameTables_grow k id a n _ _))
    exact ⟨limitValue _ body,KernelFrame.prlimit_body (fun copy prev => prev.same (Contracts.Attempt.copyToUser_frame copy).1)
      (fun _ id res limit prev => prev.modify id res limit) _ start body⟩
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ held.clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  obtain ⟨now,seen,queue⟩ := held.group
  exact childReturn src ready call child out normal (final ▸ held.current) (final ▸ held.row) group (final ▸ seen) queue

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
