import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitFallthrough

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

/-- The return of a selected child wrapper pops the measured caller word.
The returned RAX survives the RET, including a negative errno. -/
theorem setup_return {s u tid i es} (svc : ChildService) (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = svc.wrapper.sys + 2)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ ret ∈ setupReturns, taskBytes s tid 0x4479c8 (leBytes 8 ret) ∧ u.RIP.toNat = ret ∧
      u.external = s.external ∧ u.regValue .rax = s.regValue .rax := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  have eq : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  have inner : s.RIP.toNat < 0x401000 := by rw [pc]; cases svc <;> decide
  obtain ⟨ret,member,word⟩ := (path.stack _ (resume_live ref)).2 inner
  have sp : stackPtr s = 0x4479c8 := by rw [path.stack_at ref,setupSp,ite_eq_left inner]
  let target := BitVec.ofNat 64 ret
  have small := (by decide +kernel : ∀ a ∈ setupReturns, a < LinuxUserProofs.Memory.userLimit) _ member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at small; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [sp,repr]; exact word)
  have text := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
  have image := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  obtain ⟨_,ran,ip,same,_,_,keep⟩ := gate_ret_frame ref i (user_execution_lookup ref) (path.cpu.ready ref i) eq
    (fun a h => image a (text a h)) (by cases svc <;> decide) read saved (repr ▸ small)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact ⟨ret,member,word,(congrArg BitVec.toNat ip).trans repr,same,keep 0 (by decide)⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
