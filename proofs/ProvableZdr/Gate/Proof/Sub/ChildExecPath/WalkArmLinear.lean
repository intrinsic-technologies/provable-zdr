import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupDispatch
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census Extra Extra.ChildTrack

/-- When the successor needs neither the CONFIG pointer nor the pathname register,
a register-only instruction carries the stack pointer and the saved wrapper return word. -/
theorem ordinary {s u : KernelState} {tid} {i : StepInputs} (old : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (same : u.external = s.external) (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) (setup : VM.SyscallSetup u)
    (rsp : stackPtr u = stackPtr s) (slot : setupSp s.RIP.toNat = setupSp u.RIP.toNat)
    (inner : u.RIP.toNat < 0x401000 → s.RIP.toNat < 0x401000)
    (off : u.RIP.toNat ∉ configUses ∧ u.RIP.toNat ∉ pathUses ∧ limitInactive u.RIP.toNat ∧ argsInactive u.RIP.toNat) : PathState u tid := by
  have next : KernelData.UserExecution u.external tid := same ▸ ref
  refine ⟨old.storage.same same,ChildProcessor.ordinary ref (back := s.external.backing) same (i := i) ready setup,?_,
    ResumeRegs.of_live ⟨fun h => (off.1 h).elim,fun h => (off.2.1 h).elim⟩ next,
    LimitRegs.of_live (.inactive rfl off.2.2.1) next,ArgRows.of_live (.inactive off.2.2.2) next⟩
  intro r shown
  cases Option.some.inj ((resume_live next).symm.trans shown)
  refine ⟨rsp.trans ((old.stack_at ref).trans slot),?_⟩
  intro wrap
  obtain ⟨ret,member,word⟩ := (old.stack _ (resume_live ref)).2 (inner wrap)
  exact ⟨ret,member,by simpa only [taskBytes,taskByte,same] using word⟩

noncomputable def armLinearRow : Option DupLinear → FastEffectSite
  | none => F4011a0P09.row4037aa
  | some op => op.row

private noncomputable def linearNext : Option DupLinear → BitVec 64
  | none => 0x4037ad
  | some op => op.next

local macro "linear_cases" op:Lean.Parser.Tactic.elimTarget "using" t:tacticSeq : tactic =>
  `(tactic| (cases $op with
    | none => $t
    | some op =>
      cases op with
      | mark k | compare k | target k | testResult k => cases k <;> ($t)
      | wrapper kind => cases kind <;> ($t)
      | stdoutSource | stderrSource => $t))

theorem arm_linear {s u : KernelState} {tid i es} (op : Option DupLinear)
    (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = (armLinearRow op).pc)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  have ready := old.cpu.ready ref i
  have guard : (armLinearRow op).pre (attemptState s i.bits) := by linear_cases op using exact pc
  obtain ⟨v,run,next,hold,ext⟩ := census_run _ ref (user_execution_lookup ref) image i ready pc guard
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ip : u.RIP = linearNext op := by linear_cases op using exact hold.rip
  have same : u.external = s.external := by linear_cases op using exact ext
  have keep : stackPtr u = stackPtr s := by
    apply hold.agrees.agree (.reg 4) _ rfl
    linear_cases op using exact of_decide_eq_true rfl
  have setup := setup_census ref (VM.codeIn_of_space ref.selected hit rfl image) ready (old.cpu.cpu _ hit).2 step _ pc guard
  apply ordinary old ref same (i := i) next setup.1 keep
  · rw [pc,ip]; linear_cases op using rfl
  · rw [pc,ip]; linear_cases op using decide +kernel
  · rw [ip]; linear_cases op using decide +kernel

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
