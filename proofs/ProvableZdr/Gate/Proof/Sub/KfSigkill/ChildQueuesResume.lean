import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueuesHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedResume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReap
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

/-! # The queue part of a resume decision (`resumeQueues_of`)

`RangedResume.ranged_resume`'s walk with `QStep` in place of `Ranged`. The resumed wait's body is
the only part that can queue a signal:
* pipe reads, a pipe write's interruption, the vsock connect retry and `nanosleep` are setter frames;
* `pause` and an interrupted `wait4` change nothing;
* the vsock transfer retries and the pipe write retry are `SigIO` transfer walks (`IoKeeps`: the
  owner's SIGPIPE is queued on the owner or ends its group);
* the `wait4` retry is `SigReap.doWait_sig`.

The resumed task's own queue: a pre-exec child waits only in `pause` or a pipe write
(`Extra.KernelStop.childWait`). Everything but the pipe write's retry keeps every queue and mask
(`OwnerSub`); the retry is the premise `ResumeWriteOwner` (its SIGPIPE case), proved in
`ChildQueuesWrite`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket

namespace ChildQueues

/-- The owner's row after the update was there before, with every entry of its private queue and
the same mask. -/
def OwnerSub (owner : Tid) (k u : KernelData) : Prop :=
  ∀ t, u.task? owner = some t → ∃ old, k.task? owner = some old ∧
    (∀ i ∈ t.pendingSignals, i ∈ old.pendingSignals) ∧ t.blockedSignals = old.blockedSignals

theorem OwnerSub.of_sub {owner : Tid} {k u : KernelData} (sub : QueueSub k u) : OwnerSub owner k u := by
  intro t found
  obtain ⟨old, was⟩ := Option.isSome_iff_exists.mp (sub.back owner (by simp [found]))
  refine ⟨old, was, fun i m => ?_, sub.mask owner t old found was⟩
  obtain ⟨o, wo, mo⟩ := sub.pending owner t found i m
  rw [was] at wo; cases wo; exact mo

theorem OwnerSub.trans {owner : Tid} {a b c : KernelData} (ab : OwnerSub owner a b) (bc : OwnerSub owner b c) :
    OwnerSub owner a c := by
  intro t found
  obtain ⟨mid, was, pm, mm⟩ := bc t found
  obtain ⟨old, wo, po, mo⟩ := ab mid was
  exact ⟨old, wo, fun i m => po i (pm i m), mm.trans mo⟩

theorem OwnerSub.keeps {owner : Tid} {k u : KernelData} (o : OwnerSub owner k u) : OwnerKeeps owner k u := by
  intro t found _
  obtain ⟨old, was, pend, mask⟩ := o t found
  exact ⟨fun i m => .inl ⟨old, was, pend i m⟩, fun old' was' => by rw [was] at was'; cases was'; exact mask⟩

theorem zombies_quiet {k u : KernelData} (q : Quiet k u) (z : ZombiesGone k) : ZombiesGone u := by
  intro pid p found zombie x t got
  exact z pid p (by simpa only [KernelData.process?, q.processes] using found) zombie x t
    (by simpa only [KernelData.task?, q.tasks] using got)

theorem zombies_started {k : KernelData} {tid : Tid} {t : Task} (e : SyscallEntry) (row : k.task? tid = some t)
    (z : ZombiesGone k) : ZombiesGone (Resume.started k tid t e) := by
  intro pid p found zombie q t' got same
  have found' : k.process? pid = some p := found
  unfold Resume.started at got
  rw [task?_setTask] at got
  split at got
  · rename_i eq
    subst eq
    cases got
    exact z pid p found' zombie _ t row same
  · exact z pid p found' zombie q t' got same

/-! ## The retried bodies as transfer walks -/

theorem getPipe_io {owner : Tid} {origin : KernelData} (file : OpenFileId) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  apply IoKeeps.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

theorem resumeWrite_io {owner : Tid} {origin : KernelData} (file : OpenFileId) (buffers : List UserBuffer)
    (count written : Nat) : IoKeeps owner origin (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply IoWalk.writePass | with_reducible apply getPipe_io | io_walk

theorem resumeTransfer_io {owner : Tid} {origin : KernelData} (it : SocketTransfer) (send intr : Bool) :
    IoKeeps owner origin (Vsock.resumeTransfer it send intr) := by
  unfold Vsock.resumeTransfer
  repeat' first
    | with_reducible apply IoWalk.send
    | with_reducible apply IoWalk.receive
    | with_reducible apply IoWalk.socketHeld
    | io_walk

/-! ## One chosen body -/

theorem body_q {tid : Tid} {t : Task} {e : SyscallEntry} {wait : Wait} {body : SysM Outcome}
    {c mid : Context} {out : Outcome}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid t e wait body)
    (selected : c.kernel.current = some tid) (ready : Files.DeliveryReady c.kernel)
    (zombies : ZombiesGone c.kernel) (ran : body.run c = .ok (out, mid)) :
    QStep tid c.kernel mid.kernel := by
  have io {op : SysM Outcome} (walk : IoKeeps tid c.kernel op) (r : op.run c = .ok (out, mid)) :
      QStep tid c.kernel mid.kernel :=
    QStep.ofSig (walk (IOBase.start selected ready) r).step
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect => cases pick <;> rename_i eq <;> cases eq <;>
        exact QStep.of_setter (SetterFrame.VsockCall.resume _ _ ran)
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact io (resumeTransfer_io _ _ _) ran
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact io (resumeTransfer_io _ _ _) ran
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact QStep.of_setter (SetterFrame.PipeIO.interrupt_read _ ran)
    | retry eq => cases eq; exact QStep.of_setter (SetterFrame.PipeIO.resume_read _ _ _ ran)
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact QStep.of_setter (SetterFrame.PipeIO.interrupt_write _ _ ran)
    | retry eq => cases eq; exact io (resumeWrite_io _ _ _ _) ran
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact QStep.refl _
    | retry eq => cases eq; exact QStep.ofSig (doWait_sig selected zombies ran)
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact QStep.refl _
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact QStep.of_setter (SetterFrame.ClockRead.sleep_interrupt _ ran)
    | retry eq => cases eq; exact QStep.of_setter (SetterFrame.ClockRead.sleep_resume _ ran)

/-- A pre-exec task's retried pipe write keeps its own queue and mask. With no reader the
write sends the caller SIGPIPE; its mask lets it through, so `SendSignal.prepare` answers `.fatal`
and the group exit only drops queue entries (proved in `ChildQueuesWrite`). -/
def ResumeWriteOwner : Prop :=
  ∀ {h s w} {k : KernelData} {tid : Tid} {t : Task} {e : SyscallEntry}
    {file : OpenFileId} {buffers : List UserBuffer} {count written : Nat}
    {c mid : Context} {out : Outcome} (_ : Invariant installed h s w) (_ : SourceFacts h s)
    (_ : Extra.ChildQueues s),
    PreExec s tid → Quiet s.external k → Files.DeliveryReady k → k.task? tid = some t →
    c.kernel = Resume.started k tid t e →
    (Pipe.resumeWrite file buffers count written).run c = .ok (out, mid) →
    OwnerSub tid c.kernel mid.kernel

/-- A pre-exec task's chosen body keeps its own queue, but for the open pipe write retry. -/
theorem body_owner (write : ResumeWriteOwner) {h s w} {k : KernelData} {tid : Tid} {t : Task}
    {e : SyscallEntry} {wait : Wait} {body : SysM Outcome} {c mid : Context} {out : Outcome}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : Extra.ChildQueues s) (pre : PreExec s tid)
    (quiet : Quiet s.external k) (ready : Files.DeliveryReady k) (row : k.task? tid = some t)
    (child : Extra.KernelStop.childWait e wait) (start : c.kernel = Resume.started k tid t e)
    (pick : Resume.ChosenBody tid t e wait body) (ran : body.run c = .ok (out, mid)) :
    OwnerSub tid c.kernel mid.kernel := by
  rcases child with ⟨_, rfl⟩ | ⟨_, f, b, n, done, rfl⟩
  · cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact OwnerSub.of_sub (QueueSub.refl _)
  · cases pick with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      exact OwnerSub.of_sub (QueueSub.of_setter (SetterFrame.PipeIO.interrupt_write _ _ ran))
    | retry eq => cases eq; exact write inv src old pre quiet ready row start ran

/-! ## One retry -/

theorem traced_q (write : ResumeWriteOwner) {h s w} {k u : KernelData} {tid : Tid} {t : Task}
    {e : SyscallEntry} {wait : Wait}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : Extra.ChildQueues s)
    (quiet : Quiet s.external k)
    (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k) (zombies : ZombiesGone k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u tid t e wait) :
    QStep tid k u ∧ (PreExec s tid → OwnerSub tid k u) := by
  cases trace with
  | @intro body c mid out committed es pick start ran rec release =>
    have startQ : QStep tid k (Resume.started k tid t e) := by
      unfold Resume.started
      exact (QStep.of_eqs (k := k) (u := {k with current := some tid}) rfl rfl).trans
        (QStep.setTask (k := {k with current := some tid}) row _ rfl rfl)
    have startSub : QueueSub k (Resume.started k tid t e) := by
      unfold Resume.started
      exact (QueueSub.of_eqs (k := k) (u := {k with current := some tid}) rfl rfl).trans
        (QueueSub.setTask (k := {k with current := some tid}) row _ (fun _ m => m))
    have selected : c.kernel.current = some tid := by
      rw [start]; rfl
    have prepared : Files.DeliveryReady c.kernel := start ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have sock : OnlyVsockSockets c.kernel := start ▸ socks
    have gone : ZombiesGone c.kernel := start ▸ zombies_started e row zombies
    have bodyQ := body_q gate pick selected prepared gone ran
    have recorded : QStep tid mid.kernel committed ∧ QueueSub mid.kernel committed := by
      cases rec with
      | returns q task value current hit =>
        exact ⟨QStep.setTask hit _ rfl rfl, QueueSub.setTask hit _ (fun _ m => m)⟩
      | blocked | exits => exact ⟨QStep.refl _, QueueSub.refl _⟩
    have ok := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume ProvableZdr.Gate.Proof.MaskSteps.release_ok)
      gate pick prepared sock ran
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) ok
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have license : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quietEnd := Resume.releaseMany license release
    have tailQ : QStep tid committed u :=
      (QStep.of_eqs (k := committed) (u := final) rfl rfl).trans (QStep.of_eqs quietEnd.tasks quietEnd.processes)
    have tailSub : QueueSub committed u :=
      (QueueSub.of_eqs (k := committed) (u := final) rfl rfl).trans (QueueSub.of_eqs quietEnd.tasks quietEnd.processes)
    rw [start] at bodyQ
    refine ⟨startQ.trans (bodyQ.trans (recorded.1.trans tailQ)), fun pre => ?_⟩
    have foundS : s.external.task? tid = some t := by
      simpa only [KernelData.task?, quiet.tasks] using row
    have child := (src.extra.stop.blocked tid t e wait foundS phase (.inr pre.2.1)).2.2.1 pre.1
    have bodyO := body_owner write inv src old pre quiet ready row child start pick ran
    rw [start] at bodyO
    exact (OwnerSub.of_sub startSub).trans (bodyO.trans (OwnerSub.of_sub (recorded.2.trans tailSub)))

/-! ## The resume decision -/

/-- `ResumeQueues` from the open pipe write retry of a pre-exec task. -/
theorem resumeQueues_of (write : ResumeWriteOwner) : ResumeQueues := by
  intro h s w u es tid answers inv src old step
  have mi := src.machine
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have zombies0 : ZombiesGone s.external := zombiesGone_of_facts facts
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  suffices both : QStep tid s.external last.kernel ∧ (PreExec s tid → OwnerSub tid s.external last.kernel) by
    change QStep tid s.external r.kernel ∧ (PreExec s tid → OwnerKeeps tid s.external r.kernel)
    rw [kernel]
    exact ⟨both.1, fun pre => (both.2 pre).keeps⟩
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := fun g => QStep tid s.external g ∧ (PreExec s tid → OwnerSub tid s.external g))
    (fun g id start count perm kind held => ?_) (fun held run => ?_) ⟨.refl _, mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    have zombies := zombies_quiet held.1 zombies0
    obtain ⟨t, e, w, found, phase, _, _, trace⟩ := Resume.resumeStep_trace safe held.2 (waits tid) act
    obtain ⟨q, own⟩ := traced_q write inv src old held.1 safe held.2 zombies found phase
      (waits tid _ _ _ found phase) trace
    have pre0 := QStep.of_eqs (owner := tid) held.1.tasks held.1.processes
    have sub0 := QueueSub.of_eqs held.1.tasks held.1.processes
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have f := Resume.Quiets.driver _ sweep
      exact ⟨pre0.trans (q.trans (QStep.of_eqs f.tasks f.processes)), fun pre =>
        (OwnerSub.of_sub sub0).trans ((own pre).trans (OwnerSub.of_sub (QueueSub.of_eqs f.tasks f.processes)))⟩
    · cases tail
      exact ⟨pre0.trans q, fun pre => (OwnerSub.of_sub sub0).trans (own pre)⟩

end ChildQueues

end ProvableZdr.Gate.Proof.KfSigkill
