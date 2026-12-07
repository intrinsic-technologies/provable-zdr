import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Packet
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ProcessLimits
import ProvableZdr.Gate.Proof.Machine.Extra.CloseReplies

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem dup2Stopped_of_handler
    (safe : HandlerAt 33 (Handler.returning fun raw => Files.Dup2.execute (.decode raw))) :
    Stopped 33 :=
  stopped_of_handler rfl safe

open LinuxUser.Syscalls.Files

private theorem okBind {α β ε : Type} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

private def SafeValue (result : Except Stop (BitVec 64 × Context)) : Prop :=
  match result with
  | .error why => Boot.QuietStop why
  | .ok (_, last) => ∃ t, last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel

private theorem choicePacket {H : KernelData → Prop} (tab ceil fd shared) :
    SafeAction H (DescriptorReplacement.Choice.read tab ceil fd shared) := by
  unfold DescriptorReplacement.Choice.read
  split
  · apply SafeAction.bindOp SafeAction.answer
    intro a
    cases a <;> try dsimp only
    all_goals repeat' first | apply SafeAction.invalid | apply SafeAction.ret | split
  · exact SafeAction.ret _

private theorem descriptorValue (k : KernelData) (tab : FileTable) (fd) :
    ∃ v, descriptorContext? k tab fd = (pure v : SysM _) := by
  unfold descriptorContext?
  split
  · exact ⟨none,rfl⟩
  · split <;> exact ⟨_,rfl⟩

private theorem installResult {k : KernelData} {tab : FileTable} {t : Task} (caller : k.currentTask? = some t)
    (free : VM.NoKvm k) (files : usableFiles k) (net : OnlyVsockSockets k)
    (old : DescriptorContext k tab) (replaced : Option (DescriptorContext k tab)) (fd : Nat) :
    (∀ target, replaced = some target →
      (k.modifyFileTable t.fileTable (·.insert fd ⟨old.entry.openFileId,false⟩)).pipeReleaseGap?
        target.entry.openFileId = none) ∧
    ∃ u es, DescriptorReplacement.installE k t old replaced fd false = .ok (u,es) ∧
      u.currentTask? = some t ∧ VM.NoKvm u := by
  let installed := k.modifyFileTable t.fileTable (·.insert fd ⟨old.entry.openFileId,false⟩)
  cases replaced with
  | none => exact ⟨(fun _ h => nomatch h), installed, [], rfl, caller, ⟨free.files,free.vms⟩⟩
  | some repl =>
    obtain ⟨u, es, rel, cur, tasks, clean⟩ := close_release (k := installed)
      ⟨free.files,free.vms⟩ (show usableFiles installed from files)
      (fun id sock h => net id sock h) repl.openFilePresent
    constructor
    · rintro _ h
      cases h
      exact (KernelData.releaseOpenFileCheckedE_ok rel).1
    · exact ⟨u,es,rel,by
        have same : u.currentTask? = installed.currentTask? := by
          unfold KernelData.currentTask? KernelData.task?; rw [cur,tasks]
        rw [same]; exact caller,clean⟩

private theorem dupValue {c : Context} {t tab p lim tid}
    (caller : c.kernel.currentTask? = some t) (sel : c.kernel.current = some tid)
    (table : c.kernel.currentFileTable? = some tab) (proc : c.kernel.currentProcess? = some p)
    (limit : p.limits.limit RLIMIT_NOFILE = .known lim)
    (free : VM.NoKvm c.kernel) (files : usableFiles c.kernel) (net : OnlyVsockSockets c.kernel)
    (args : Dup2.Arguments) : SafeValue ((Dup2.execute args).run c) := by
  have ret (v : BitVec 64) : SafeValue (.ok (v,c)) := ⟨t,caller,free⟩
  have gotTable : getFileTable.run c = .ok (tab,c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind,table]; rfl
  obtain ⟨first,lookup⟩ := descriptorValue c.kernel tab args.oldDescriptor.toNat
  unfold Dup2.execute
  split
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, gotTable,
      lookup, StateT.run_pure, okBind]
    cases first <;> exact ret _
  · have gt : getCurrentTask.run c = .ok (t,c) := by
      simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,caller]; rfl
    have gid : getCurrent.run c = .ok (tid,c) := by
      simp only [getCurrent,StateT.run_bind,StateT.run_get,pure_bind,sel]; rfl
    have gp : getProcess.run c = .ok (p,c) := by
      simp only [getProcess,StateT.run_bind,StateT.run_get,pure_bind,proc]; rfl
    have gl : (resourceLimit RLIMIT_NOFILE).run c = .ok (lim,c) := by
      unfold resourceLimit
      rw [StateT.run_bind,gp]; dsimp only [Bind.bind,Except.bind]; rw [limit]; rfl
    obtain ⟨repl,lookup2⟩ := descriptorValue c.kernel tab args.newDescriptor.toNat
    rw [DescriptorReplacement.execute_eq]
    unfold DescriptorReplacement.executeE
    simp only [StateT.run_bind, StateT.run_get, pure_bind, gotTable, gl, okBind]
    split
    · exact ret _
    simp only [lookup, pure_bind]
    cases first with
    | none => exact ret _
    | some old =>
      try dsimp only
      simp only [lookup2, pure_bind]
      split
      · exact ret _
      simp only [gid,gt, StateT.run_bind, okBind]
      let op := DescriptorReplacement.Choice.read tab c.kernel.descriptorCeilingNat args.newDescriptor.toNat
        (c.kernel.fileTableShared tid t.fileTable)
      have safe := choicePacket (H := fun g => g = c.kernel) tab c.kernel.descriptorCeilingNat args.newDescriptor.toNat
        (c.kernel.fileTableShared tid t.fileTable) c rfl
      obtain ⟨watch, u, events, installed, alive, clean⟩ := installResult caller free files net old repl args.newDescriptor.toNat
      cases packet : op.run c with
      | error why =>
        dsimp only [op] at packet
        rw [packet] at safe
        exact safe
      | ok pair =>
        obtain ⟨choice, last⟩ := pair
        dsimp only [op] at packet
        rw [packet] at safe
        have original : last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel := by
          change last.kernel = c.kernel at safe
          rw [safe]; exact ⟨caller,free⟩
        simp only [okBind]
        cases choice <;> cases repl <;>
          simp only [DescriptorReplacement.effectE, ite_true, Bool.false_eq_true, ite_false,
            bind, Pure.pure, Except.pure, Except.bind, liftM, monadLift, MonadLift.monadLift,
            modify, modifyGet, MonadStateOf.modifyGet, applyEffect, setKernel, installed, watch] <;>
          first | exact ⟨_,alive,clean⟩ | exact ⟨_,caller,free⟩ | exact ⟨_,original⟩

theorem dup2Stopped : Stopped 33 := by
  apply dup2Stopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain ⟨cur,row,ph⟩ := pendingSyscall_lookup call
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨⟨p,group⟩, _, ⟨tab,atTable⟩, _⟩ := KernelFrame.task_resources facts.tasks row
    (by simp [Task.holdsResources,Task.exitWork,ph])
  have complete := ProcessLimits.of_source inv src _ _ group
  have has := List.all_eq_true.mp complete RLIMIT_NOFILE (by decide)
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at has
  obtain ⟨lim, present⟩ := Option.isSome_iff_exists.mp has
  have known : p.limits.limit RLIMIT_NOFILE = .known lim := by
    simp [ResourceLimits.limit, Std.TreeMap.get?_eq_getElem?, present, Recorded.ofOption, Recorded.known]
  let c : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
  let args := Dup2.Arguments.decode (Engine.syscallArguments call.entry.context)
  have safe := dupValue (c := c) caller cur (by simpa [c,KernelData.currentFileTable?,caller] using atTable)
    (by simpa [c,KernelData.currentProcess?,caller] using group) known src.machine.pid1.noKvm
    src.extra.stop.files src.machine.sockets args
  change SafeHandlerResult ((Outcome.returns <$> Dup2.execute args).run c)
  rw [StateT.run_map]
  cases got : (Dup2.execute args).run c with
  | error why => rwa [got] at safe
  | ok pair => obtain ⟨v,last⟩ := pair; rwa [got] at safe

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
