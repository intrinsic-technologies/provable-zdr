import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildReturnRows
import ProvableZdr.Gate.Proof.Files.ChildLimit
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitStores
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- The sixteen bytes used by each limit setter are in the child's copied
writable BSS. The kernel can check that range while the caller is pending. -/
theorem limit_pair_readable {s : KernelState} {tid} (mem : ForkMemory s tid)
    (call : KernelData.PendingSyscall s.external tid) :
    VM.AccessOk s.external .read 0x447bb0 16 := by
  apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
    (p := (0x447bb0 : BitVec 64))
  refine ⟨by decide,?_⟩
  intro i hi
  have hit := TaskAt.lookup call.toTaskAt
  obtain ⟨sp,m,pb,atSpace,mapped,backed,kind,writable,_⟩ :=
    (mem call.task hit).2 (0x447bb0+i) (by unfold Pid1BssAddress; omega)
  have here : LinuxUserProofs.Memory.space s.external = sp := by
    simp only [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,call.selected,Option.bind_some,hit]
    exact congrArg (fun v => v.getD {}) atSpace
  exact ⟨m,here ▸ mapped,by simp [AddressSpace.Mapping.pagePermissions,backed,kind,
    LinuxUser.Machine.Platform.access,AddressSpace.Permissions.allows,writable]⟩

/-- All five setters preserve the child's saved syscall and private memory,
including when the handler returns an errno. -/
theorem PathState.child_limit_frame {s u tid p j answers r es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelPath s u tid := by
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [number] at allowed; exact absurd allowed (by decide)
  obtain ⟨pc,ret,listed⟩ := (mi.childCalls.gate.pending tid other call gate).row
  rw [number] at listed
  have ip : pc.toNat = 0x400136 :=
    (by decide +kernel : ∀ a ∈ Coverage.syscallRows, a.2 = 302 → a.1 = 0x400136) _ listed rfl
  have afterIp : call.entry.returnPoint.rip.toNat = 0x400138 := by
    rw [ret,BitVec.toNat_inj.mp (show pc.toNat = (0x400136 : BitVec 64).toNat from ip)]
    rfl
  let saved : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have shown : taskResume? s tid = some saved :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  let args := Syscalls.Prlimit64.Arguments.decode (Engine.syscallArguments call.entry.context)
  have pair : args.newLimit = 0x447bb0 := (old.limits saved shown).pair (.inr ⟨rfl,afterIp⟩)
  have zero : args.oldLimit = 0 := (old.limits saved shown).output (.inr ⟨rfl,afterIp⟩)
  have readable := limit_pair_readable old.storage.memory call
  have setter := number ▸ ran
  obtain ⟨v,returned,frame,_,_⟩ := limit_dispatch mi zero (fun _ => by rw [pair]; exact readable) setter
  have origins : TaskSpaceOrigins s.external r.kernel := by
    intro id t found
    obtain ⟨prior,was,same⟩ := Option.map_eq_some_iff.mp ((frame.rows id).symm.trans (by rw [found]; rfl))
    exact ⟨prior,was,congrArg ReturnTask.space same⟩
  let mem : ParentFileMemory s.external r.kernel := .of_parent
    (.of_tables origins frame.spaces (Files.prlimit_dispatch setter).1.filesystem frame.backing)
  apply old.child_return_frame mi other held call pending ran returned _ mem done_
  intro caller
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildReturnRows ProvableZdr.Gate.Proof.Sub.ChildExecPath.same_entry)
  simpa only [Option.map_map,Function.comp_def,returnTask] using congrArg (Option.map ReturnTask.phase) (frame.rows tid)

theorem PathState.child_limit {s u tid p j answers r es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : PathState u tid :=
  (old.child_limit_frame mi other held call pending number ran done_).toPathState

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
