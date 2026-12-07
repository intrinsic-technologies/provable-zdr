import ProvableZdr.Gate.Contracts.Wire.EntryEffect
import X86Proofs.Lift.Generated.Footprints.Mov

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

abbrev numberLoadPC (write : Bool) : BitVec 64 := if write then 0x400169 else 0x4000c9
abbrev transferNumber (write : Bool) : BitVec 32 := if write then 1 else 0
abbrev transferSyscallPC (write : Bool) : BitVec 64 := if write then 0x40016e else 0x4000ce
private abbrev numberBytes (write : Bool) := (0xb8 : UInt8) :: immBytes 32 (transferNumber write)

private theorem number_bytes (write : Bool) : ∀ x ∈ codeRange (numberLoadPC write) (numberBytes write), x ∈ Img.code := by
  apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
    (by simp [Img.sections]) ((numberLoadPC write).toNat - 0x400000) 5
  all_goals cases write <;> decide +kernel

/-- Executing the measured MOV sets EAX to read or write. Its only other
register change is the instruction pointer. -/
theorem wrapper_number_run {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (write : Bool) (pc : s.RIP = numberLoadPC write) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧
      u.RIP = transferSyscallPC write ∧ u.regValue .rax = (transferNumber write).setWidth 64 ∧
      (∀ r ∈ [Syntax.Reg.rdi,.rsi,.rdx], u.regValue r = s.regValue r) ∧
      fixedPart u = fixedPart s ∧ ReadyToStepAt i.tsc i.pageFaultPresent u := by
  have machine := inv.endpoint.refined.machine
  obtain ⟨task,execution,_⟩ := machine.user active
  have fetch := machine.fetch active (number_bytes write)
  have code : CodeIn (codeRange s.RIP (numberBytes write)) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn code (by cases write <;> decide) (by cases write <;> decide)
  have allow := refusal_of_codeAt s _ (by cases write <;> decide : refusalFree (numberBytes write) = true) bytes low
  have ready := (machine.gateAt active (pc ▸ (by cases write <;> decide)) (pc ▸ (by cases write <;> decide))).ready
    (pc ▸ (by cases write <;> decide)) i
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  obtain ⟨u,step,ready',holds,ext⟩ := engineStep_of_stepExact s pid1 task i execution ready
    (StepEffectAt.of_model (mov_r32_imm32_effect_step (numberLoadPC write) 0xb8 (by decide) (transferNumber write)) i.tsc i.pageFaultPresent)
    (StepExactAt.of_model (mov_r32_imm32_effect_exact (numberLoadPC write) 0xb8 (by decide) (transferNumber write)) i.tsc i.pageFaultPresent)
    fetch pc allow
  refine ⟨u,step,ext,?_,holds.writes,?_,holds.agrees.rest,ready'⟩
  · exact holds.rip.trans (by cases write <;> rfl)
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact holds.agrees.read (n := 64) (r := 7) (by change Component.reg 7 ∉ [Component.reg 0,Component.rip]; decide)
    · exact holds.agrees.read (n := 64) (r := 6) (by change Component.reg 6 ∉ [Component.reg 0,Component.rip]; decide)
    · exact holds.agrees.read (n := 64) (r := 2) (by change Component.reg 2 ∉ [Component.reg 0,Component.rip]; decide)

private noncomputable def sysLocation (write : Bool) : Control.Location :=
  if write then ⟨⟨Img.Fn.f_400160.fn,Img.place_f_400160⟩,1,4,Img.Fn.f_400160.b1 Img.place_f_400160⟩
  else ⟨⟨Img.Fn.f_4000c0.fn,Img.place_f_4000c0⟩,1,4,Img.Fn.f_4000c0.b1 Img.place_f_4000c0⟩

private theorem syscall_location (write : Bool) : Control.locate (transferSyscallPC write) = some (sysLocation write) := by
  cases write <;> kernel_rfl

private theorem number_gate {u : KernelState} {i : StepInputs} {write : Bool}
    (pc : u.RIP = transferSyscallPC write) (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) :
    Control.GateInstruction u := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  have mid : ReadyMidRepAt i.tsc i.pageFaultPresent u := ready.midRep
  refine ⟨⟨sysLocation write,pc ▸ syscall_location write,?_⟩,fun _ => mid.of_inputs,?_⟩
  · cases write <;> intros <;> trivial
  · intro repeated
    rw [ready.ready.repeatClear] at repeated
    contradiction

/-- The number load and the following SYSCALL both preserve the full
invariant. The RAX value used at syscall entry follows from the first
instruction for every choice of inputs to either run. -/
theorem wrapper_number_entry {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (write : Bool) (pc : s.RIP = numberLoadPC write) (load enter : StepInputs) :
    ∃ u v, Engine.step P s (.run load) = .next u [] ∧ Engine.step P u (.run enter) = .next v [] ∧
      u.RIP = transferSyscallPC write ∧ u.regValue .rax = (transferNumber write).setWidth 64 ∧
      let first := Edge.mk s (.run load) u []
      let second := Edge.mk u (.run enter) v []
      Effect installed h w first w ∧ Effect installed (h ++ [first]) w second w ∧
      planned installed ((h ++ [first]) ++ [second]) w = planned installed h w ∧
      (installed.nsm.observe first).1 = [] ∧ (installed.nsm.observe second).1 = [] := by
  obtain ⟨u,run,ext,ip,nr,args,fixed,ready⟩ := wrapper_number_run inv active write pc load
  let first := Edge.mk s (.run load) u []
  have selected : gateUser u := by simpa only [gateUser,ext] using active
  have guard := number_gate (i := load) ip ready
  have wrappers : (s.RIP.toNat ∈ ReleasePC.readWrapper ∧ u.RIP.toNat ∈ ReleasePC.readWrapper) ∨
      (s.RIP.toNat ∈ ReleasePC.writeWrapper ∧ u.RIP.toNat ∈ ReleasePC.writeWrapper) := by
    rw [pc,ip]; cases write <;> decide
  have ref := (Successor.wrapper_registers inv hist active run ext fixed args guard wrappers).2
  have eff := register_effect_away (i := load) inv hist active ext
    (ip ▸ (by cases write <;> decide : OutsideCuts (transferSyscallPC write).toNat)) ref
  have inv' := inv.extend run eff.1
  have site : (u.RIP = 0x4000ce ∧ u.regValue .rax = 0) ∨ (u.RIP = 0x40016e ∧ u.regValue .rax = 1) := by
    rw [ip,nr]; cases write <;> decide
  obtain ⟨v,entered,after,plan,log⟩ := wire_entry_effect inv' (by simp) selected site enter
  exact ⟨u,v,run,entered,ip,nr,eff.1,after,plan.trans eff.2.1,eff.2.2,log⟩

end ProvableZdr.Gate.Contracts.Wire
