import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census Extra Extra.ChildTrack

/-- Any RET in a setup wrapper, including the first fork return, reads the
child's own pushed continuation and restores the caller's stack pointer. -/
theorem wrapper_ret {s u : KernelState} {tid i es addr} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr) (inside : addr.toNat < 0x401000)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) (step : Engine.step P s (.run i) = .next u es) :
    PathState u tid := by
  have inner : s.RIP.toNat < 0x401000 := pc ▸ inside
  have row := old.stack _ (resume_live ref)
  obtain ⟨ret,member,word⟩ := row.2 inner
  have source : stackPtr s = 0x4479c8 := by
    rw [old.stack_at ref,setupSp,ite_eq_left inner]
  let target := BitVec.ofNat 64 ret
  have bounds := (by decide +kernel : ∀ a ∈ setupReturns, 0x401000 ≤ a ∧ a < 0x407000 ∧ a ∉ configUses ∧ a ∉ pathUses) _ member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by have := bounds.2.1; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [source,repr]; exact word)
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  have code := VM.codeIn_of_space ref.selected hit rfl image
  have ready := old.cpu.ready ref i
  have low : target.toNat < LinuxUserProofs.Memory.userLimit := by
    rw [repr]; unfold LinuxUserProofs.Memory.userLimit; have := bounds.2.1; omega
  obtain ⟨v,run,ip,same,next,sp,_⟩ := gate_ret_frame ref i (user_execution_lookup ref) ready pc
    (fun x h => code x (text x h)) (by unfold LinuxUserProofs.Memory.userLimit; omega) read saved low
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have atRet := (congrArg BitVec.toNat ip).trans repr
  have control := setup_ret ref code ready (old.cpu.cpu _ hit).2 step pc text read saved low
  have nextRef : KernelData.UserExecution u.external tid := same ▸ ref
  refine ⟨old.storage.same same,ChildProcessor.ordinary ref (back := s.external.backing) same (i := i) next control.1,
    ?_,ResumeRegs.of_live ?_ nextRef,LimitRegs.of_live (.inactive rfl (by
      change limitInactive u.RIP.toNat
      rw [atRet]; exact (by decide +kernel : ∀ a ∈ setupReturns, limitInactive a) _ member)) nextRef,
    ArgRows.of_live (.inactive (by
      change argsInactive u.RIP.toNat
      rw [atRet]
      exact (by decide +kernel : ∀ a ∈ setupReturns, argsInactive a) _ member)) nextRef⟩
  · intro r shown
    cases Option.some.inj ((resume_live nextRef).symm.trans shown)
    change stackPtr u = setupSp u.RIP.toNat ∧ _
    refine ⟨?_,?_⟩
    · rw [sp,source,atRet,setupSp,ite_eq_right (Nat.not_lt.mpr bounds.1)]; rfl
    · exact fun h => (Nat.not_lt.mpr bounds.1 (atRet ▸ h)).elim
  · exact ⟨fun h => (bounds.2.2.1 (atRet ▸ h)).elim,fun h => (bounds.2.2.2 (atRet ▸ h)).elim⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
