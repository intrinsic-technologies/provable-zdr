import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census Extra Extra.ChildTrack

private theorem wrapper_class {addr site} (found : wrapperLine? addr = some site) :
    addr < 0x401000 ∧ site.next.toNat < 0x401000 ∧ site.next.toNat ∉ configUses ∧
    (site.next.toNat ∈ pathUses → addr ∈ pathUses ∧ Component.reg 7 ∉ (site.row.effect default).components) := by
  unfold wrapperLine? at found
  split at found <;> cases found <;> decide +kernel

/-- The measured wrapper instructions retain the real caller slot, RSP
and all pathname registers that are live at their successor. -/
theorem wrapper_line {s u : KernelState} {tid i es addr site} (found : wrapperLine? addr = some site)
    (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  obtain ⟨before,after_,noConfig,keepPath⟩ := wrapper_class found
  have hit := TaskAt.lookup ref.toTaskAt
  have ready := old.cpu.ready ref i
  have image := (old.storage.memory _ hit).1
  have loc := BitVec.toNat_inj.mp (pc.trans site.pc.symm)
  obtain ⟨v,run,next,fx,written⟩ := census_run site.row ref (user_execution_lookup ref) image i ready loc (site.guard _ loc)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ip := fx.rip.trans (site.fall _)
  have same := written.trans (site.external _ _)
  have code := VM.codeIn_of_space ref.selected hit rfl image
  have control := setup_census ref code ready (old.cpu.cpu _ hit).2 step site.row loc (site.guard _ loc)
  have nextRef : KernelData.UserExecution u.external tid := same ▸ ref
  have sp : u.regValue .rsp = s.regValue .rsp := fx.agrees.agree (.reg 4) (by rw [site.fixed]; exact site.stack) rfl
  have orig := old.stack _ (resume_live ref)
  obtain ⟨ret,member,word⟩ := orig.2 (show s.RIP.toNat < 0x401000 from pc ▸ before)
  refine ⟨old.storage.same same,ChildProcessor.ordinary ref (back := s.external.backing) same (i := i) next control.1,
    ?_,ResumeRegs.of_live ?_ nextRef,LimitRegs.of_live (LimitRegRow.line found old.limits ref pc same ip i fx) nextRef,
    ArgRows.of_live (ArgRow.line found (old.args _ (resume_live ref)) pc same ip i fx) nextRef⟩
  · intro r shown
    cases Option.some.inj ((resume_live nextRef).symm.trans shown)
    change u.regValue .rsp = setupSp u.RIP.toNat ∧ _
    refine ⟨?_,fun _ => ⟨_,member,by simpa only [taskBytes,taskByte,same] using word⟩⟩
    have start := old.stack_at ref
    rw [pc,setupSp,ite_eq_left before] at start
    rw [ip,setupSp,ite_eq_left after_,sp]
    exact start
  · constructor <;> intro use <;> rw [ip] at use
    · exact (noConfig use).elim
    · obtain ⟨was,kept⟩ := keepPath use
      have sameRdi : u.regValue .rdi = s.regValue .rdi := fx.agrees.agree (.reg 7) (by rw [site.fixed]; exact kept) rfl
      exact sameRdi.trans ((old.regs.live ref).2 (pc ▸ was))

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
