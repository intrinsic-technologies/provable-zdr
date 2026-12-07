import ProvableZdr.Gate.Contracts.Wire.MainLoadsData

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Contracts.Wire

theorem main_load_run (row : MainLoad) {h s w} (inv : Invariant installed h s w) (history : h ≠ [])
    (active : gateUser s) (pc : s.RIP = row.pc) (i : StepInputs) : Quiet h s w (.run i) := by
  let bytes := (row.opcode : UInt8) :: immBytes 32 (row.immediate : BitVec 32)
  have textIn : ∀ x ∈ codeRange row.pc bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) (row.pc.toNat - 0x400000) 5
    all_goals cases row <;> decide +kernel
  have machine := inv.endpoint.refined.machine
  obtain ⟨task,execution,_⟩ := machine.user active
  have fetch := machine.fetch active textIn
  have code : CodeIn (codeRange s.RIP bytes) s := pc ▸ fetch
  obtain ⟨atPC,low⟩ := codeAt_of_codeIn code (by cases row <;> decide) (by cases row <;> decide)
  have allow := refusal_of_codeAt s _ (by cases row <;> decide : refusalFree bytes = true) atPC low
  have ready := (machine.gateAt active (pc ▸ (by cases row <;> decide)) (pc ▸ (by cases row <;> decide))).ready (pc ▸ (by cases row <;> decide)) i
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  obtain ⟨u,step,next,held,frame⟩ := engineStep_of_stepExact s pid1 task i execution ready
    (StepEffectAt.of_model (mov_r32_imm32_effect_step row.pc row.opcode (by cases row <;> decide) row.immediate) i.tsc i.pageFaultPresent)
    (StepExactAt.of_model (mov_r32_imm32_effect_exact row.pc row.opcode (by cases row <;> decide) row.immediate) i.tsc i.pageFaultPresent)
    fetch pc allow
  have ip : u.RIP = (row.nextPC) := held.rip
  have ext : u.external = s.external := frame
  have user : gateUser u := by simpa only [gateUser,ext] using active
  have gate : Control.GateInstruction u := by
    letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
    letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel i.tsc i.pageFaultPresent
    have mid : ReadyMidRepAt i.tsc i.pageFaultPresent u := next.midRep
    refine ⟨⟨row.location,ip ▸ row.located,?_⟩,fun _ => mid.of_inputs,?_⟩
    · intro t view
      exact row.guard_at (view.rip.trans ip)
    · intro repeatFlag
      rw [next.ready.repeatClear] at repeatFlag
      contradiction
  apply register_post inv history active step held frame _ gate (.main (ip ▸ (by cases row <;> decide)) ?_) (ip ▸ (by cases row <;> decide))
  · intro x hx
    simp [movR32Imm32Effect] at hx
    rcases hx with rfl | rfl <;> rfl
  · simp only [enterSite,user.1,user.2,ip]; cases row <;> rfl


end ProvableZdr.Gate.Proof.GateCase
