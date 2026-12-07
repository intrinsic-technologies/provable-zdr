import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupSpace
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitBodyGrowth
import ProvableZdr.Gate.Proof.Sub.ChildExec.LaunchReadSites

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs

/-- A completed child group exit leaves the parent's address space unchanged.
Every stack retry uses a child space, and the accepted raw attempt keeps space zero. -/
theorem exitGroup_parentSpace {h s w tid answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  rw [nr] at ran
  let raw := Engine.syscallArguments call.entry.context
  let op := ExitGroup.execute (raw.arg1.setWidth 32)
  have which : catalog.lookup 231 = some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,accepted,kernel⟩ := Walk.runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out,mid,act,tail⟩ := run_bind_ok accepted
  have result : out = .exits ∧ mid.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
    refine stack_retries_with (body := op)
      (S := fun k => ExitGroupCall.Active child k ∧ PrefixData k ∧ k.current = some tid ∧
        k.task? tid = some call.task ∧ k.space? ⟨0⟩ = s.external.space? ⟨0⟩)
      (Q := fun o k => o = .exits ∧ k.space? ⟨0⟩ = s.external.space? ⟨0⟩)
      ⟨.of_machine mi facts,inv.sourceFacts.extra.prefixData mi,cur,row,rfl⟩ ?_ ?_ act
    · rintro c id start count rem stack ⟨active,pk,cur,row,same⟩ failed boundary
      have peer : (⟨id⟩ : AddressSpaceId) ≠ ⟨0⟩ := by
        intro eq
        obtain rfl : id = 0 := congrArg AddressSpaceId.val eq
        exact ExitGrowth.body active pk cur row off failed
      have grown := Quiet.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind
      refine ⟨active.grow ..,prefix_at_growth pk (.inl peer) boundary,grown.current.trans cur,
        by simpa only [KernelData.task?,grown.tasks] using row,?_⟩
      unfold StackGrowth.grow
      split
      · exact same
      · rw [TwoProcessFrame.modifySpace_peer _ peer _]
        exact (TwoProcessFrame.modifySpace_peer _ peer _).trans same
    · rintro c u o ⟨active,pk,cur,row,same⟩ run
      obtain ⟨exits,vm⟩ := exitGroup_rawSpace active pk cur row off run
      exact ⟨exits,vm.trans same⟩
  obtain ⟨rfl,space⟩ := result
  obtain ⟨_,midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  exact kernel ▸ midEq ▸ space

theorem publishedExitGroupSpace : PublishedExitGroupSpace :=
  fun call inv mi off _ nr ran _ _ => exitGroup_parentSpace inv mi call off (BitVec.eq_of_toNat_eq nr) ran

/-- The saved status, fd references and network peer of PID 1 survive every
inline child exit publication. -/
theorem publishedExitGroupKeepsParent (site : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork) :
    PublishedExitGroupKeepsParent := publishedExitGroupKeepsParent_of_space site publishedExitGroupSpace

theorem childEmitKeepsPid1 (site : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork) :
    Sub.PhaseWindows.ChildEmitKeepsPid1 :=
  childEmitKeepsPid1_of reporterStdoutBound (publishedExitGroupKeepsParent site)

end ProvableZdr.Gate.Proof.Sub.ChildExec
