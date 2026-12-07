import ProvableZdr.Gate.TraceProofs.StartupReply
import LinuxUserProofs.Process.CloseFrame
import LinuxUserProofs.VM.Close

/-! Close replies during the parent’s post-fork collection. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.TwoProcessFrame

/-- Invert an admitted close on the pending parent's actual entry. The common VM
theorem supplies the enabled packets. Neither a bad descriptor nor the last
quiet pipe close can modify another task's memory, process or saved registers. -/
theorem parent_close_reply {s u : KernelState} {tid : Tid} {t : Task} {e : SyscallEntry} {ans log}
    (site : StartupCall.Pending s tid t e) (number : e.context.get .rax &&& 0xffffffff = Close.number)
    (valid : CloseReady s.external (Engine.syscallArguments e.context))
    (step : Engine.step P s (.reply ans) = .next u log) :
    ∃ value k, CloseOutcome s.external (Engine.syscallArguments e.context) value k ∧
      u = returned s e value (k.setTask tid {t with phase := .user}) ∧ log = [] ∧
      k.tasks = s.external.tasks ∧ k.spaces = s.external.spaces ∧ k.backing = s.external.backing ∧
      k.processes = s.external.processes := by
  have packets := close_every_of_ready (cpu := profileCpu) s.external _ ans valid
  rcases packets with ⟨err, invalid⟩ | ⟨value, k, result, takes⟩
  · obtain ⟨ref, pending, task, entry⟩ := pendingSyscall?_of site.current site.found site.phase
    simp only [Engine.step, site.current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false, pending, Engine.replySyscall, Engine.seccompVerdict, task, site.filters, entry,
      syscallNumber_eq, number, invalid] at step
    contradiction
  · have resources := result.kept site.kvm
    have present : k.task? tid = some t := by
      simpa only [KernelData.task?, resources.2.1] using site.found
    have returnedStep := engine_reply_returns s tid t t e e ans ⟨.returns value, k, []⟩ value
      site.current site.found site.phase site.filters (number ▸ takes) rfl result.restart
      (resources.1.trans site.current) present site.phase site.quiet site.refresh
      (areasKept_of_memory resources.2.2.1 resources.2.2.2)
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans returnedStep)
    exact ⟨value, k, result, rfl, rfl, resources.2.1, resources.2.2.1, resources.2.2.2,
      result.processes site.kvm⟩

private theorem ordinary_after_epoll (table : OpenFileTable) (wake : Epoll.State → Epoll.State)
    {id : OpenFileId} {f : OpenFile} (found : table.openFiles.get? id = some f)
    (ordinary : ∀ ep, f.target.testEpoll ≠ .is ep) :
    (table.mapEpolls wake).openFiles.get? id = some f := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  change Option.map _ (table.openFiles.get? id) = _
  rw [found, Option.map_some]
  cases check : f.target.testEpoll with
  | is ep => exact False.elim (ordinary ep check)
  | isNot | unknown => rfl

private theorem retained_pipe (k : KernelData) {id : OpenFileId} {f : OpenFile} {pipe : PipeId}
    (found : k.openFiles.openFiles.get? id = some f) (target : f.target = .pipe pipe) :
    k.dropUnopenedPipes.pipe? pipe = k.pipe? pipe := by
  have used : k.openFiles.openFiles.toList.any (fun (_, file) => match file.target.testPipe with
      | .is p => p == pipe | .isNot | .unknown => false) = true :=
    List.any_eq_true.mpr ⟨(id, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, by simp [target, OpenTarget.testPipe]⟩
  simp only [KernelData.pipe?, KernelData.dropUnopenedPipes, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
  cases k.pipes[pipe]? with
  | none => rfl
  | some p => exact Option.filter_some_pos (Bool.or_eq_true_iff.mpr (.inr used))

/-- Closing one description preserves every other ordinary description. If the
retained description names a pipe, collection also keeps that whole pipe. -/
theorem closeKernel_keeps_open {k : KernelData} (noKvm : NoKvm k) (owner : Task) (fd : Nat)
    {closing keep : OpenFileId} (different : closing ≠ keep) {file : OpenFile}
    (found : k.openFiles.openFiles.get? keep = some file) (ordinary : ∀ ep, file.target.testEpoll ≠ .is ep) :
    let out := closeKernel k owner fd closing
    out.openFiles.openFiles.get? keep = some file ∧
      ∀ pipe, file.target = .pipe pipe → out.pipe? pipe = k.pipe? pipe := by
  let closed := k.modifyFileTable owner.fileTable (·.erase fd)
  dsimp only
  by_cases held : closed.openFileHeld closing = true
  · have out : closeKernel k owner fd closing = closed := ite_eq_left held
    rw [out]
    exact ⟨found, fun _ _ => rfl⟩
  let erased := {closed with openFiles := closed.openFiles.erase closing}
  have kept : erased.openFiles.openFiles.get? keep = some file := by
    unfold erased OpenFileTable.erase
    apply ordinary_after_epoll _ _ _ ordinary
    simpa [Std.TreeMap.getElem?_erase, different, Ne.symm different, closed, KernelData.modifyFileTable] using found
  have raw : ∀ (state : KernelData), state.openFiles.openFiles.get? keep = some file → state.pipes = k.pipes →
      state.dropUnopenedPipes.openFiles.openFiles.get? keep = some file ∧
        ∀ pipe, file.target = .pipe pipe → state.dropUnopenedPipes.pipe? pipe = k.pipe? pipe := by
    intro state kept pipes
    exact ⟨kept, fun pipe target => (retained_pipe state kept target).trans (congrArg (·.get? pipe) pipes)⟩
  change (if closed.openFileHeld closing then closed else releasedFileResources closed closing).openFiles.openFiles.get? keep = some file ∧
    ∀ pipe, file.target = .pipe pipe →
      (if closed.openFileHeld closing then closed else releasedFileResources closed closing).pipe? pipe = _
  simp only [ite_eq_right held, releasedFileResources, releaseDriver_noKvm (k := closed) ⟨noKvm.files, noKvm.vms⟩ closing]
  apply raw
  · repeat' split
    all_goals first | exact kept | exact ordinary_after_epoll _ _ (ordinary_after_epoll _ _ kept ordinary) ordinary
  · repeat' split
    all_goals rfl

-- Preserve the argument names of the pipe-specific interface.

/-- The complete engine edge when the gate drops its copy of a pipe description
still held by an engine descriptor. File table, open-description and pipe IDs may
differ from the solo system. The accepted answer determines the entire post-state. -/
theorem parent_duplicate_close {s u : KernelState} {tid : Tid} {t : Task} {e : SyscallEntry}
    {table child : FileTable} {peer : FileTableId} {fd : DescriptorNumber} {entry held : DescriptorEntry}
    {ans log} (site : StartupCall.Pending s tid t e)
    (number : e.context.get .rax &&& 0xffffffff = Close.number)
    (lookup : s.external.currentFileTable? = some table)
    (gateFd : table.descriptors.get? ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some entry)
    (opened : (s.external.openFiles.openFiles.get? entry.openFileId).isSome = true)
    (different : t.fileTable ≠ peer) (tableAt : s.external.fileTable? peer = some child)
    (childFd : child.descriptors.get? fd = some held) (same : held.openFileId = entry.openFileId)
    (step : Engine.step P s (.reply ans) = .next u log) :
    let n := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
    let closed := s.external.modifyFileTable t.fileTable (·.erase n)
    u = returned s e 0 (closed.setTask tid {t with phase := .user}) ∧ log = [] ∧
      closed.fileTable? peer = some child := by
  intro n closed
  have childTable : closed.fileTable? peer = some child := (erase_other_table _ _ _ _ different).trans tableAt
  have keep : closed.openFileHeldByDescriptorOrWait entry.openFileId = true := same ▸ heldByDescriptor _ childTable childFd
  have heldAfter : closed.openFileHeld entry.openFileId = true := same ▸ held_of_descriptor _ childTable childFd
  have quiet : QuietCloseFile closed entry.openFileId :=
    ⟨fun _ _ _ _ _ => Or.inl (by simp [keep]), fun _ _ _ _ => by simp [keep]⟩
  have caller : s.external.currentTask? = some t := by simp [KernelData.currentTask?, site.current, site.found]
  have valid : CloseReady s.external (Engine.syscallArguments e.context) := by
    refine ⟨⟨t, table, caller, lookup, ?_⟩, site.kvm⟩
    dsimp only
    intro other atFd
    have eq := Option.some.inj (atFd.symm.trans gateFd)
    exact eq ▸ ⟨opened, quiet⟩
  obtain ⟨value,k,out,state,events,_⟩ := parent_close_reply site number valid step
  cases out with
  | badf ht missing =>
    obtain rfl := Option.some.inj (ht.symm.trans lookup)
    rw [missing entry gateFd] at opened
    contradiction
  | @closed owner tab ent ht htab hfd file gap =>
    obtain rfl := Option.some.inj (ht.symm.trans caller)
    obtain rfl := Option.some.inj (htab.symm.trans lookup)
    obtain rfl := Option.some.inj (hfd.symm.trans gateFd)
    change _ = returned s e 0 ((if closed.openFileHeld _ then closed else _).setTask tid _) at state
    simpa [heldAfter] using And.intro state (And.intro events childTable)

end ProvableZdr.Gate.FrameProofs
