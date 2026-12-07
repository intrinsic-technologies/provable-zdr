import ProvableZdr.Gate.Contracts.Cleanup.Ingress
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Sub

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

private inductive Setup | clear | dst | stop | count
private def Setup.pc : Setup → BitVec 64
  | .clear => 0x400094 | .dst => 0x400096 | .stop => 0x40009d | .count => 0x4000a4
private def Setup.bytes : Setup → List UInt8
  | .clear => [0x31,0xc0] | .dst => [0x48,0x8d,0x3d,0x63,0x7f,0,0]
  | .stop => [0x48,0x8d,0x0d,0x84,0x46,0x15,0] | .count => [0x48,0x29,0xf9]
private def Setup.eff : Setup → KernelState → X86Proofs.Effect
  | .clear => xorR32R32Effect 0x400094 2 0 0
  | .dst => leaR64Effect 0x400096 7 (.rip 0x7f63)
  | .stop => leaR64Effect 0x40009d 1 (.rip 0x154684)
  | .count => subR64R64Effect 0x4000a4 1 7

private theorem setup_code (op : Setup) : ∀ x ∈ codeRange op.pc op.bytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    (op.pc.toNat - 0x400000) op.bytes.length
  all_goals cases op <;> decide +kernel

private theorem setup_effect (op : Setup) (i : StepInputs) :
    StepEffectAt i.tsc i.pageFaultPresent (fun s => s.RIP = op.pc) (codeRange op.pc op.bytes) op.eff := by
  cases op with
  | clear => exact StepEffectAt.of_model (xor_r32_r32_effect_step 0x400094 0xc0 (by decide)) _ _
  | dst => exact StepEffectAt.of_model (lea_r64_effect_step 0x400096 0x48 (by decide) 7 (.rip 0x7f63) (by decide) (by decide) (by decide)) _ _
  | stop => exact StepEffectAt.of_model (lea_r64_effect_step 0x40009d 0x48 (by decide) 1 (.rip 0x154684) (by decide) (by decide) (by decide)) _ _
  | count => exact StepEffectAt.of_model (sub_r64_r64_effect_step 0x4000a4 0x48 0xf9 (by decide) (by decide)) _ _

private theorem setup_exact (op : Setup) (i : StepInputs) :
    StepExactAt i.tsc i.pageFaultPresent (fun s => s.RIP = op.pc) (codeRange op.pc op.bytes) op.eff := by
  cases op with
  | clear => exact StepExactAt.of_model (xor_r32_r32_effect_exact 0x400094 0xc0 (by decide)) _ _
  | dst => exact StepExactAt.of_model (lea_r64_effect_exact 0x400096 0x48 (by decide) 7 (.rip 0x7f63) (by decide) (by decide) (by decide)) _ _
  | stop => exact StepExactAt.of_model (lea_r64_effect_exact 0x40009d 0x48 (by decide) 1 (.rip 0x154684) (by decide) (by decide) (by decide)) _ _
  | count => exact StepExactAt.of_model (sub_r64_r64_effect_exact 0x4000a4 0x48 0xf9 (by decide) (by decide)) _ _

private theorem setup_step {h s w z} (inv : Invariant installed h s w) (active : Control.selected s)
    (same : z.external = s.external) (op : Setup) (pc : z.RIP = op.pc) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent z) :
    ∃ u, Engine.step P z (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      (op.eff (attemptState z i.bits)).Holds z u ∧ u.external = s.external := by
  let m := inv.endpoint.refined.machine
  obtain ⟨t,live,_⟩ := m.user active
  obtain ⟨ref,user⟩ : ∃ ref, z.external.userExecution? pid1 = some ref := by rw [same]; exact ⟨t,live⟩
  have fetch : CodeIn (codeRange op.pc op.bytes) z := by
    intro x hx
    change _ ∧ MemoryLayout.CodeByte z.external _ _
    rw [same]; exact m.fetch active (setup_code op) x hx
  have atPc : CodeIn (codeRange z.RIP op.bytes) z := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by cases op <;> decide) (by cases op <;> decide)
  obtain ⟨u,ran,next,holds,frame⟩ := engineStep_of_stepExact z pid1 ref i user ready (setup_effect op i)
    (setup_exact op i) fetch pc (refusal_of_codeAt z _ (by cases op <;> decide) bytes low)
  exact ⟨u,ran,next,holds,frame.trans (by cases op <;> exact same)⟩

private def Setup.index : Setup → Nat | .clear => 3 | .dst => 4 | .stop => 5 | .count => 6

private theorem setup_gate {s : KernelState} {i : StepInputs} (op : Setup) (pc : s.RIP = op.pc)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) : Control.GateInstruction s := by
  let loc : Control.Location := ⟨⟨Img.Fn.f_400083.fn,Img.place_f_400083⟩,2,op.index,Img.Fn.f_400083.b2 Img.place_f_400083⟩
  refine ⟨⟨loc,?_,?_⟩,fun _ => ready.readyMidRepAt.of_inputs, fun rep => by rw [ready.repeatClear] at rep; contradiction⟩
  · rw [pc]
    cases op <;> kernel_rfl
  · intro t _ j
    refine ⟨trivial,fun hit => ⟨hit,?_⟩,trivial,fun hit => ⟨hit,?_⟩,trivial,fun hit => ⟨hit,?_⟩,
      trivial,fun hit => ⟨hit,?_⟩,trivial⟩
    all_goals apply writesOk_noMem <;> simp [Component.isMem]

/-- At the first wipe RET, the saved gate_stop continuation establishes the
next instruction's guards and the full release postcondition. -/
theorem wipe_return_effect {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400082) (slot : stackPtr s = 0x44dff8) (word : stackTop s = 0x400094) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,ran,ip,_,ext,ready,fixed⟩ := stop_return_frame inv active .wipe pc slot word i
  have guard := setup_gate (i := i) .clear ip ready
  have hist := history_nonempty_of_pc inv (by rw [pc]; decide)
  have user : Control.selected u := by simpa only [Control.selected,ext] using active
  have enter : enterSite u = none := by simp only [enterSite,user.1,user.2,ip]; rfl
  have regs : ∀ x ∈ (retEffect (attemptState s i.bits)).writes, x.component.isMem = false := by
    simp [retEffect,Component.isMem]
  have ref := (Successor.ordinary_registers (effect := retEffect) inv hist active ran
    (ext.trans (applyWrites_external_of_noMem _ s regs).symm) regs fixed guard
    (by rw [ip]; decide) enter).2
  exact ⟨u,ran,Contracts.Wire.register_effect_away inv hist active ext (by rw [ip]; decide) ref⟩

/-- The XOR and both LEAs in the terminal setup preserve the full release
invariant at their successors. The last successor is the count subtraction. -/
theorem terminal_setup_effect {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP ∈ ([0x400094,0x400096,0x40009d] : List (BitVec 64))) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  have which : ∃ a b : Setup, s.RIP = a.pc ∧ ∀ z, (a.eff z).rip = b.pc := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
    rcases pc with ip | ip | ip
    · exact ⟨.clear,.dst,ip,fun _ => rfl⟩
    · exact ⟨.dst,.stop,ip,fun _ => rfl⟩
    · exact ⟨.stop,.count,ip,fun _ => rfl⟩
  obtain ⟨a,b,ip,next⟩ := which
  let m := inv.endpoint.refined.machine
  have ready := (m.gateAt active (by rw [ip]; cases a <;> decide)
    (by rw [ip]; cases a <;> decide)).ready (by rw [ip]; cases a <;> decide) i
  obtain ⟨u,ran,nextReady,holds,ext⟩ := setup_step inv active rfl a ip i ready
  have dest := holds.rip.trans (next _)
  have gate := setup_gate (i := i) b dest nextReady
  have user : Control.selected u := by simpa only [Control.selected,ext] using active
  have hist := history_nonempty_of_pc inv (by rw [ip]; cases a <;> decide)
  have enter : enterSite u = none := by cases b <;> simp only [enterSite,user.1,user.2,dest] <;> rfl
  have regs : ∀ x ∈ (a.eff (attemptState s i.bits)).writes, x.component.isMem = false := by
    cases a <;> simp [Setup.eff,xorR32R32Effect,leaR64Effect,subR64R64Effect,Component.isMem]
  have refined := (Successor.ordinary_registers (effect := a.eff) inv hist active ran
    (ext.trans (applyWrites_external_of_noMem _ s regs).symm) regs holds.agrees.rest gate
    (by rw [dest]; cases b <;> decide) enter).2
  exact ⟨u,ran,Contracts.Wire.register_effect_away inv hist active ext (by rw [dest]; cases b <;> decide) refined⟩

/-- SUB RCX,RDI computes the terminal byte count and retains the fill value,
destination, direction and kernel state. -/
theorem terminal_count_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4000a4) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x4000a7 ∧
      rcx.read u = rcx.read s - rdi.read s ∧ rdi.read u = rdi.read s ∧
      (Operand.reg 0 : Operand 64).read u = (Operand.reg 0 : Operand 64).read s ∧
      u.RFLAGS.DF = s.RFLAGS.DF ∧ u.external = s.external ∧
      fixedPart u = fixedPart s ∧ ReadyToStepAt i.tsc i.pageFaultPresent u := by
  let m := inv.endpoint.refined.machine
  obtain ⟨u,step,ready,holds,ext⟩ := setup_step inv active rfl .count pc i
    ((m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) i)
  refine ⟨u,step,holds.rip,holds.writes,holds.agrees.read (by simp [Setup.eff]),
    holds.agrees.read (by simp [Setup.eff]),?_,ext,holds.agrees.rest,ready⟩
  exact holds.agrees.df (by change Component.df ∉ [Component.reg 1, Component.flags, Component.rip]; decide)

end ProvableZdr.Gate.Proof.Cleanup
