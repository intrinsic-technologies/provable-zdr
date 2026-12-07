import ProvableZdr.Gate.Contracts.CallSetup.ForkHandler
import ProvableZdr.Gate.Contracts.CallSetup.SyscallResume
import ProvableZdr.Gate.Contracts.Launch.ForkReply
import LinuxUserProofs.VM.KvmRelease
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls X86 X86Proofs

/-- The common driver release preserves this raw fork result, including
the parent's actual memory and pending entry. Dispatch also checks that
the handler consumed its supplied answers. -/
theorem fork_dispatch_kernel {k args answers cpu r value last}
    (raw : Fork.execute.run {kernel := k,answers,cpu} = .ok (value,last))
    (clean : VM.NoKvm last.kernel) (present : last.kernel.currentTask?.isSome = true)
    (dispatch : Syscalls.execute k 57 args answers cpu = .ok r) :
    r.outcome = .returns value ∧ r.kernel = last.kernel := by
  let ctx : Context := {kernel := k,answers,cpu}
  have body : (Outcome.returns <$> Fork.execute).run ctx = .ok (.returns value,last) := by
    change (Fork.execute ctx).map (fun x => (Outcome.returns x.1,x.2)) = _
    change Fork.execute ctx = _ at raw
    simp [raw,Except.map]
  have actual := VM.withDriverReleaseOnReturn_run_returns _ _ _ _ body clean.allKvmReferenced present
  have entry : catalog.lookup (57 : BitVec 64) = some (Handler.returning fun _ => Fork.execute) := rfl
  unfold Syscalls.execute at dispatch
  rw [entry] at dispatch
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)) cpu = _ at dispatch
  cases left : last.answers.isEmpty <;>
    simp [runOutcome,ctx,actual,left,bind,Except.bind,pure,Except.pure,throw] at dispatch
  subst r
  exact ⟨rfl,rfl⟩

/-- A successful fork reply resumes the same PID-1 entry and keeps every
saved slot after the private-page copy and driver release. -/
theorem fork_created_resume {h s w u es} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (process : s.external.currentProcess? = some proc) (vm : s.external.currentSpace? = some space)
    (table : s.external.currentFileTable? = some files) (context : s.external.currentFsContext? = some fs)
    (spec : s.external.driverLeavesUnspecified .fork = false) (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit)
    (fresh : s.external.pidInUse ⟨id⟩ = false) (rest : List Answer) {last : Context}
    (raw : Fork.execute.run {kernel := s.external,answers := .value id :: rest,cpu := Engine.cpuInfo P} =
      .ok (BitVec.ofNat 64 id,last))
    (notify : call.task.rseqNotify = false) (step : Engine.step P s (.reply (.value id :: rest)) = .next u es) :
    Control.selected u ∧ u.RIP = call.entry.returnPoint.rip ∧ stackPtr u = call.entry.context.get .rsp ∧
      ∀ f, SlotSaved s f → SlotSaved u f := by
  let m := inv.endpoint.refined.machine
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have task : s.external.currentTask? = some call.task := by simpa [KernelData.currentTask?,call.selected] using found
  have phase : call.task.phase = .syscall call.entry := by
    have seen : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
  obtain ⟨cur,keep,_,_,filesKept,kvmKept⟩ := fork_handler_kernel call.selected task phase process vm table context spec
    (m.images.taskSpace call.task found) id lo hi fresh rest (Engine.cpuInfo P) raw
  have clean : VM.NoKvm last.kernel := ⟨by rw [filesKept]; exact inv.endpoint.noKvm.files,
    by rw [kvmKept]; exact inv.endpoint.noKvm.vms⟩
  have present : last.kernel.currentTask?.isSome = true := by simp [KernelData.currentTask?,cur,keep]
  obtain ⟨r,_,dispatch,_,_,done⟩ := fork_reply_dispatch inv pending nr step
  obtain ⟨out,kernel⟩ := fork_dispatch_kernel raw clean present dispatch
  have lookup : r.kernel.task? pid1 = some (forkSettled call.task) := kernel ▸ keep
  cases next : r.kernel.pendingSyscall? pid1 with
  | none =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done
    split at done
    · split at done
      · exact absurd done ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
      · simp [next] at done
    · contradiction
  | some caller =>
    have taskEq : caller.task = forkSettled call.task :=
      Option.some.inj ((Option.get_mem caller.present).symm.trans lookup)
    have observed : caller.task.phase.syscallEntry? = some caller.entry := Option.get_mem caller.pending
    have old : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    rw [taskEq,show (forkSettled call.task).phase = call.task.phase from rfl,old] at observed
    have entryEq : caller.entry = call.entry := (Option.some.inj observed).symm
    have quiet := inv.endpoint.pid1Quiet.not_pending found
    -- lean-x86: the parent's row differs from `call.task` only in its cleared process-limit flag.
    obtain ⟨selected,ip,sp,«slots»⟩ := syscall_resume_frame next out (by rw [taskEq]; exact quiet)
      (by rw [taskEq]; exact notify) done
    refine ⟨selected,ip.trans (congrArg (fun e : SyscallEntry => e.returnPoint.rip) entryEq),
      sp.trans (congrArg (fun e : SyscallEntry => e.context.get .rsp) entryEq),?_⟩
    intro f saved
    apply «slots»
    rw [kernel]
    exact fork_handler_slot m saved call.selected task phase process vm table context spec id lo hi fresh rest _ raw

end ProvableZdr.Gate.Proof.CallSetup
