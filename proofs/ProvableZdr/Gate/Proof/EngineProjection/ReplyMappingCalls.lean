import ProvableZdr.Gate.Proof.EngineProjection.ReplyMappingIO
import ProvableZdr.Gate.Proof.EngineProjection.ReplyMappingExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Observer
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsOpen
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerIoctl

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Sub.PhaseWindows Extra.EngineReplay

private theorem openMappingSteps {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (peer : tid ≠ pid1) (nr : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentVmSteps s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have flags : raw.arg2 = Llama2c.openFlagsRO := ((mi.childCalls.noWriteOpen tid peer call).2.2.2.2.2 nr).2.1
  have noTrunc (device : Bool) : (Syscalls.Files.Open.Arguments.decode raw).toRequest.truncates device = false := by
    simp only [Syscalls.Files.Open.Arguments.decode, Syscalls.Files.Open.Arguments.toRequest, Syscalls.Files.Open.Request.truncates]
    rw [flags]
    simp only [Syscalls.Files.Open.Request.build]
    cases device <;> decide
  rw [nr] at ran
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Syscalls.Files.Open.execute (.decode a))) := rfl
  obtain ⟨_,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  apply stack_retries_with (S := fun k => PrefixData k ∧ ParentVmSteps s.external k)
    (Q := fun _ k => ParentVmSteps s.external k) ⟨pk,.refl⟩ _ _ body
  · rintro c id first count rem stack ⟨pre,chain⟩ failed upper
    have valid := PrefixSyscalls.openBody_grew (P := fun _ => True) pre failed
    exact ⟨prefix_at_growth pre valid upper,chain.grow valid upper⟩
  · rintro c next val ⟨_,chain⟩ ok
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect (request := (Syscalls.Files.Open.Arguments.decode raw).toRequest) ok
    rw [actual]
    exact chain.space (by simp only [KernelData.space?,Sub.CatalogFrames.PageRows.open_spaces choice noTrunc])

private def SameVm (base k : KernelData) := k.space? ⟨0⟩ = base.space? ⟨0⟩ ∧ VM.NoKvm k

private theorem simpleMappingSteps {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (peer : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,16,158,218])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentVmSteps s.external r.kernel := by
  have old : SameVm s.external s.external := ⟨rfl,mi.pid1.noKvm⟩
  suffices frame : SameVm s.external r.kernel from ParentVmSteps.space .refl frame.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : SameVm s.external _ => v.2)
      (handler := Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_,inner,_⟩ := Walk.returning_run body
    rcases Files.close_run_selected _ inner with eq | ⟨caller,f,es,_,closed⟩
    · exact eq ▸ old
    · have release {k u : KernelData} {f es} (released : k.releaseOpenFileCheckedE f = .ok (u,es))
          (before : SameVm s.external k) (sockets : OnlyVsockSockets k) : SameVm s.external u := by
        have kept := release_checked_storage before.2 sockets released
        exact ⟨(show u.space? ⟨0⟩ = k.space? ⟨0⟩ by simp only [KernelData.space?,kept.spaces]).trans before.1,kept.free⟩
      exact release closed ⟨rfl,⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩⟩ mi.sockets
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.returning_noKvm old (fun v => v.2) (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl _ ran
    exact Procs.Seek.body_preserves (fun h found n =>
      ⟨h.1,VM.noKvm_setOpenFileOffset h.2 _ _ n (h.2.files _ _ found)⟩) _
  · rw [peer_ioctl_kernel mi call peer (BitVec.eq_of_toNat_eq n) ran]
    exact old
  · obtain ⟨_,rfl | rfl⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · exact old
    · exact ⟨rfl,⟨old.2.files,old.2.vms⟩⟩
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.returning_noKvm old (fun v => v.2) (f := fun a => SetTidAddress.execute a.arg1) rfl _ ran
    apply Procs.tid_address_preserves
    intro c last val held inner
    obtain ⟨tid,t,_,_,kernel⟩ := run_modifyCurrentTask inner
    rw [kernel]
    exact ⟨held.1,⟨held.2.files,held.2.vms⟩⟩

/-- The engine syscall census covers I/O, file and task operations, VM changes in
the child's own space and exit-group processing. -/
theorem syscallMappingSteps {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (image : EngineAt s tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentVmSteps s.external r.kernel := by
  let n := (Engine.syscallNumber call.entry.context).toNat
  have allowed := allowed_of_args (mi.childCalls.engine.pending tid image.1 call image.2).1.args
  change n ∈ [0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] at allowed
  by_cases io : n ∈ [0,1,19,20]
  · exact ioMappingSteps mi pk call image.1 io ran
  by_cases simple : n ∈ [3,8,16,158,218]
  · exact simpleMappingSteps mi call image.1 simple ran
  by_cases mem : n ∈ [10,11,12]
  · exact ParentVmSteps.space .refl (peer_mapping_space mi call image.1 mem ran)
  by_cases op : n = 2
  · exact openMappingSteps mi pk call image.1 (BitVec.eq_of_toNat_eq op) ran
  by_cases mmap : n = 9
  · exact ParentVmSteps.space .refl (ChildMmapRead.MapCall.keep mi pk call image.1 (BitVec.eq_of_toNat_eq mmap) ran).parent
  have group : n = 231 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed io simple mem
    omega
  exact exitGroupMappingSteps mi pk call image.1 (BitVec.eq_of_toNat_eq group) ran

end ProvableZdr.Gate.Proof.EngineProjectionCases
