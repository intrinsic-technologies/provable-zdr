import ProvableZdr.Gate.Proof.EngineProjection.MemoryStops
import ProvableZdr.Gate.TraceProofs.MissingDescriptor
import ProvableZdr.Gate.TraceProofs.RegularClose

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay LinuxUserProofs.VM

/-- The occupied stdin resolves through the pending engine task's own table. -/
theorem pendingTable {h s tid} (src : SourceFacts h s) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) :
    ∃ table, s.external.fileTable? call.task.fileTable = some table := by
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨f,atFd⟩ := src.extra.engineOccupied tid call.task image.1 row
    (fun _ bad => by rw [phase] at bad; contradiction) image.2 0 (by simp)
  cases tables : s.external.fileTable? call.task.fileTable with
  | some table => exact ⟨_,rfl⟩
  | none => simp [descriptorFile?,row,tables] at atFd

/-- A slot whose open description has disappeared is handled as EBADF too. -/
private theorem danglingPacket {k raw table entry space} (kind : FileDescriptorCall)
    (files : k.currentFileTable? = some table) (vm : k.currentSpace? = some space)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry)
    (gone : k.openFiles.openFiles.get? entry.openFileId = none) (no : NoKvm k) (answers : List Answer) :
    Syscalls.execute k kind.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,k,[]⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k,answers,[],none,profileCpu⟩
  let body : FileDescriptorCall → SysM Outcome
    | .close => Outcome.returns <$> Close.execute (Close.Arguments.decode raw)
    | .seek => Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
    | .read => growingStacks (Read.execute (Read.Arguments.decode raw))
    | .readv => growingStacks (Readv.execute (Readv.Arguments.decode raw))
  have ran : (body kind).run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    cases kind with
    | close | seek =>
      simp only [body,ctx,Close.execute,Close.Arguments.decode,Lseek.execute,Lseek.Arguments.decode,
        getFileTable,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,files,StateT.run_pure,
        descriptorContext_run_dangling k table _ entry _ slot gone] <;> rfl
    | read =>
      apply growingStacks_run_ok (Read.execute (Read.Arguments.decode raw)) ctx {ctx with failedGrowths := some []} (Outcome.returns Errno.EBADF.result)
      simp only [ctx,Read.execute,Read.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,
        pure_bind,files,vm,StateT.run_pure,descriptorContext_run_dangling k table _ entry _ slot gone]
      rfl
    | readv =>
      apply growingStacks_run_ok (Readv.execute (Readv.Arguments.decode raw)) ctx {ctx with failedGrowths := some []} (Outcome.returns Errno.EBADF.result)
      simp only [ctx,Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,
        pure_bind,files,vm,StateT.run_pure,descriptorContext_run_dangling k table _ entry _ slot gone]
      rfl
  have present : k.currentTask?.isSome = true := by
    cases curr : k.currentTask? with
    | none => simp [KernelData.currentFileTable?,curr] at files
    | some _ => rfl
  have wraps : Syscalls.execute k kind.number raw answers profileCpu =
      runOutcome k answers (withDriverReleaseOnReturn (body kind)) profileCpu := by cases kind <;> rfl
  exact wraps.trans (runOutcome_release_rest k k answers answers _ _ ran no.allKvmReferenced present)

/-- Read, readv, seek and close all return EBADF before consuming a reply when
the saved descriptor has no open description. -/
theorem missingFileSafe {h s w tid answers} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (kind : FileDescriptorCall) (number : Engine.syscallNumber call.entry.context = kind.number)
    (absent : descriptorFile? s tid ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = none) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  have site := pendingSite inv image call
  obtain ⟨table,tbl⟩ := pendingTable inv.sourceFacts image call
  have files : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,site.current,site.found,tbl]
  have vm := pendingSpace image call
  have ran : Syscalls.execute s.external kind.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,s.external,[]⟩ else .error (.input .extra) := by
    cases slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat with
    | none => exact missing_descriptor_execute kind ⟨⟨table,files,slot⟩,fun _ => Option.isSome_of_eq_some vm⟩ site.kvm _ _
    | some entry =>
      apply danglingPacket kind files vm slot _ site.kvm
      simpa only [raw,descriptorFile?,site.found,tbl,Option.bind_eq_bind,Option.bind_some,slot] using absent
  rw [pendingResult inv call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external kind.number raw answers profileCpu with
    | .error err => .ofStop (.syscall kind.number.toNat) err
    | .ok r => Engine.completeSyscall P s tid r)
  by_cases empty : answers = []
  · rw [ran,ite_eq_left empty]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
      inv.sourceFacts.machine.childCalls.rseq
    exact ⟨rfl,call,pending,site.quiet,site.refresh⟩
  · rw [ran,ite_eq_right empty]; trivial

/-- Engine close targets fd 3 or 4. An occupied slot therefore names a regular
file, so even final release is quiet for every answer packet. -/
theorem closeSafe {h s w tid answers} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Close.number) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let fd := (raw.arg1.setWidth 32).toNat
  cases visible : descriptorFile? s tid fd with
  | none => exact missingFileSafe inv image call pending .close number visible
  | some opened =>
    have site := pendingSite inv image call
    have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,site.current,site.found]
    have valid := (inv.sourceFacts.machine.childCalls.engine.pending tid image.1 call image.2).1.args
    rw [number] at valid
    change Llama2c.fdIn raw.arg1 [3,4] = true at valid
    have high : 3 ≤ fd := by
      simp [Llama2c.fdIn] at valid
      rcases valid with h | h <;> simp [fd,h]
    obtain ⟨inode,target⟩ : ∃ inode, opened.target = .file inode := by
      rcases inv.sourceFacts.machine.childFds.engine tid fd opened image.1 image.2 visible with stdio | ⟨_,p | p,_⟩
      · rcases stdio with ⟨z,_⟩ | ⟨o | o,_⟩ <;> simp_all
      all_goals exact ⟨_,p⟩
    obtain ⟨table,tbl⟩ := pendingTable inv.sourceFacts image call
    have files : s.external.currentFileTable? = some table := by simp [KernelData.currentFileTable?,caller,tbl]
    have ready : CloseReady s.external raw := by
      refine ⟨⟨call.task,table,caller,files,?_⟩,site.kvm⟩
      dsimp only
      intro slot atFd
      change table.descriptors.get? fd = some slot at atFd
      have openedAt : s.external.openFiles.openFiles.get? slot.openFileId = some opened := by
        simpa only [descriptorFile?,site.found,tbl,Option.bind_eq_bind,Option.bind_some,atFd] using visible
      refine ⟨Option.isSome_of_eq_some openedAt,?_⟩
      constructor <;> intro f lookup id kind <;>
        change s.external.openFiles.openFiles.get? slot.openFileId = some f at lookup <;>
        cases Option.some.inj (openedAt.symm.trans lookup) <;> rw [target] at kind <;> contradiction
    rw [pendingResult inv call pending,number]
    change Quiet.SafeResult (match Syscalls.execute s.external Close.number raw answers profileCpu with
      | .error err => .ofStop (.syscall Close.number.toNat) err
      | .ok r => Engine.completeSyscall P s tid r)
    rcases close_every_of_ready (cpu := profileCpu) s.external raw answers ready with ⟨err,bad⟩ | ⟨v,k,out,ran⟩
    · rw [bad]; trivial
    · rw [ran]
      obtain ⟨cur,tasks,_,_⟩ := out.kept site.kvm
      have found : k.task? tid = some call.task := by simpa only [KernelData.task?,tasks] using site.found
      obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of (cur.trans site.current) found site.phase
      apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
        inv.sourceFacts.machine.childCalls.rseq
      exact ⟨out.restart,ref,atRef,(congrArg Task.signalPending task).trans site.quiet,
        (congrArg Task.rseqNotify task).trans site.refresh⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases
