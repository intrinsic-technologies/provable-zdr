import ProvableZdr.Gate.Contracts.Wire.MainStoreNext
import ProvableZdr.Gate.Contracts.Wire.MainStoreConfig
import ProvableZdr.Gate.Contracts.Wire.MainImmediate
import ProvableZdr.Gate.Contracts.Wire.Store
import ProvableZdr.Gate.Contracts.Wire.Nonrun
import ProvableZdr.Gate.Contracts.Wire.Number
import ProvableZdr.Gate.Contracts.Wire.TerminalJump

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 UserProcess X86Proofs
open ProvableZdr.Gate.Contracts.Wire

/-- Source tests discharged directly in the five wire cases. The two number
loads derive EAX from their encoding. The SYSCALL tests use the saved value. -/
inductive WireRun (s : KernelState) : Prop where
  | immediate (row : MainLoad) (pc : s.RIP = row.pc) : WireRun s
  | limitLoad (pc : s.RIP = 0x400c54) : WireRun s
  | number (write : Bool) (pc : s.RIP = numberLoadPC write) : WireRun s
  | entry (atReadOrWrite : (s.RIP = 0x4000ce ∧ s.regValue .rax = 0) ∨
      (s.RIP = 0x40016e ∧ s.regValue .rax = 1)) : WireRun s
  | terminal (index : Fin 3) (pc : s.RIP = cleanupJump index) : WireRun s

private theorem wireRun_nonempty {h s w} (inv : Invariant installed h s w) (whereAt : WireRun s) : h ≠ [] := by
  intro empty
  cases inv.reached with
  | snoc => simp at empty
  | boot _ loaded =>
    have pc := (boot_machine (img := Img.image) rfl loaded).entry
    cases whereAt with
    | immediate row eq => rw [pc] at eq; cases row <;> contradiction
    | limitLoad eq => rw [pc] at eq; contradiction
    | number b eq => cases b <;> rw [pc] at eq <;> contradiction
    | entry eq => rcases eq with ⟨eq,_⟩ | ⟨eq,_⟩ <;> rw [pc] at eq <;> contradiction
    | terminal k eq =>
      have off : ∀ k : Fin 3, (0x400000 : BitVec 64) ≠ cleanupJump k := by decide +kernel
      exact off _ (pc.symm.trans eq)

/-- Each measured wrapper entry and terminal jump discharges the actual
run decision, including the successor endpoint. -/
theorem wire_run {h s w} (inv : Invariant installed h s w) (active : gateUser s) (i : StepInputs)
    (target : WireRun s) : Quiet h s w (.run i) := by
  have hist := wireRun_nonempty inv target
  unfold Quiet
  cases target with
  | immediate row pc => exact main_load_run row inv hist active pc i
  | limitLoad pc => exact limit_load_run inv hist active pc i
  | number b pc =>
    obtain ⟨u,v,first,_,_,_,effect,_,_,silent,_⟩ := wrapper_number_entry inv hist active b pc i i
    rw [first]
    exact ⟨effect,by simp [planned,framesAt,sessionFrames,vsockOut],silent⟩
  | entry whereAt =>
    obtain ⟨u,step,post⟩ := wire_entry_effect inv hist active whereAt i
    rw [step]
    exact post
  | terminal k pc =>
    obtain ⟨u,step,_,post⟩ := cleanup_jump_effect inv hist active k pc i
    rw [step]
    exact post

inductive Covered (h : List Edge) (s : KernelState) : Decision → Prop where
  | ordinary {uInput : StepInputs} (hist : h ≠ [])
    (active : gateUser s) {code : CodeMap} {pre : KernelState → Prop}
    {eff : KernelState → X86Proofs.Effect} (ready : ReadyToStepAt uInput.tsc uInput.pageFaultPresent s)
    (cert : StepEffectAt uInput.tsc uInput.pageFaultPresent pre code eff)
    (exactWrites : StepExactAt uInput.tsc uInput.pageFaultPresent pre code eff)
    (textIn : ∀ x ∈ code, x ∈ Img.code) (guard : pre (attemptState s uInput.bits))
    (allowed : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (target : ∀ u, ReadyToStepAt uInput.tsc uInput.pageFaultPresent u →
      (eff (attemptState s uInput.bits)).Holds s u →
      u.external = (applyWrites s (eff (attemptState s uInput.bits)).writes).external →
      Control.GateInstruction u ∧ OutsideCuts u.RIP.toNat ∧ OrdinaryTarget h s u (eff (attemptState s uInput.bits)).writes) : Covered h s (.run uInput)
  | storePair {i} (pair : MainStorePair) (active : gateUser s) (pc : s.RIP = pair.source.pc)
      (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) : Covered h s (.run i)
  | storeNext {i} (c : StoreContinuation) (interior : c ≠ .committed)
      (active : gateUser s) (pc : s.RIP = c.source.pc)
      (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) : Covered h s (.run i)
  | failConfig {i} (second : Bool) (active : gateUser s) (pc : s.RIP = (failConfigSource second).pc)
      (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) : Covered h s (.run i)
  | nonrun {d} (decision : NonrunCase h s d) : Covered h s d
  | wire {i} (active : gateUser s) (target : WireRun s) : Covered h s (.run i)

theorem quiet_of_covered {h s w d} (inv : Invariant installed h s w) (covered : Covered h s d) : Quiet h s w d := by
  cases covered with
  | ordinary hist active ready cert exactWrites textIn guard allowed target =>
    exact ordinary_run inv hist active _ ready cert exactWrites textIn guard allowed target
  | storePair pair active pc beforePause => exact pair.quiet inv active pc _ beforePause
  | storeNext c interior active pc beforePause => exact c.quiet interior inv active pc _ beforePause
  | failConfig second active pc beforePause => exact failConfig_quiet second inv active pc _ beforePause
  | nonrun branch => exact nonrun_decisions inv branch
  | wire active target => exact wire_run inv active _ target

end ProvableZdr.Gate.Proof.GateCase
