import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.RetGuard
import LinuxUserProofs.Step.Models

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup CryptoBridge

/-- The measured RET pops the saved word without changing either the draw
count in RAX or the caller's seed-slot register. -/
theorem attest_draw_ret {h s u i es} (m : Control.MachineControl h s) (live : Control.selected s)
    (pc : s.RIP = 0x400157) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rax = s.regValue .rax ∧ u.regValue .rbp = s.regValue .rbp := by
  have gate := m.gateAt live (by rw [pc]; decide) (by rw [pc]; decide)
  let row : RetGuardRow := retGuardRows[6]'(by decide +kernel)
  have pre := row.pre gate (show s.RIP = row.pc from pc) i
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [pc]
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x157 1 <;> decide +kernel
  have fetch := m.fetch live text
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨ref,user,_⟩ := m.user live
  obtain ⟨_,actual,_,holds,ext⟩ := engineStep_of_stepExact s pid1 ref i user (gate.ready (by rw [pc]; decide) i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s _ (by decide) bytes low)
  cases (Step.Result.next.inj (actual.symm.trans run)).1
  exact ⟨ext,holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl⟩

/-- Enumerating idle parent decisions from a singleton returns a process
view for each edge, which also covers the task and backing reads. -/
theorem attest_draw_idle {a z edges} (path : DispatcherPath a edges z) (solo : Solo pid1 a)
    (idle : ∀ e ∈ edges, parentInstruction e = none) :
    SameProcessView a z ∧ ∀ e ∈ edges, SameProcessView e.before e.after := by
  induction path with
  | nil => exact ⟨.refl _,by simp⟩
  | @cons a d b es tail z step _ _ ih =>
    obtain ⟨task,found,user⟩ := solo.user
    have selected : Control.selected a := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
    have off (j : StepInputs) (eq : d = .run j) : False := by
      have none := idle _ List.mem_cons_self
      simp [parentInstruction,eq,selected.1,selected.2] at none
    obtain same | impossible := solo.interleaving (fun _ _ => False) (fun j eq _ => off j eq) step
    · obtain ⟨last,each⟩ := ih (same.solo solo) (fun f mf => idle f (List.mem_cons_of_mem _ mf))
      refine ⟨⟨?_,last.current.trans same.current,last.tasks.trans same.tasks,last.processes.trans same.processes,
        last.spaces.trans same.spaces,last.backing.trans same.backing⟩,?_⟩
      · calc z = {b with external := z.external} := last.cpu
             _ = {a with external := z.external} :=
               congrArg (fun t : KernelState => {t with external := z.external}) same.cpu
      · intro e mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact same
        · exact each _ later
    · contradiction

/-- On a completed reply the transcript reads the live RAX of PID 1. -/
theorem attest_draw_reply_value {r answers z es} (p : KernelData.PendingSyscall r.external pid1)
    (pending : r.external.pendingSyscall? pid1 = some p) (solo : Solo pid1 z) :
    (Edge.mk r (.reply answers) z es).call =
      some ⟨pid1,(Engine.syscallNumber p.entry.context).toNat,Engine.syscallArguments p.entry.context,
        some (z.regValue .rax).toInt⟩ := by
  obtain ⟨t,found,phase⟩ := solo.user
  simp [Edge.call,p.selected,pending,found,phase]
  rfl

end ProvableZdr.Gate.Proof.Receive
