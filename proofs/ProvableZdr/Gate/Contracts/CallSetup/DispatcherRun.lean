import ProvableZdr.Gate.Contracts.CallSetup.DispatcherHistory
import LinuxUserProofs.Lift.Engine
import ProvableZdr.Gate.CryptoBridge.KernelFrame

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers

private def Text (p : BitVec 64) (bytes : List UInt8) :=
  ∀ x ∈ codeRange p bytes, x ∈ Img.code

private theorem mov_text : Text 0x4011b1 [0x48,0x89,0xfb] := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11b1 3 <;> decide +kernel

private theorem lea_text : Text 0x4011b4 [0x8d,0x42,0xff] := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11b4 3 <;> decide +kernel

private theorem cmp_text : Text 0x4011b7 [0x83,0xf8,5] := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11b7 3 <;> decide +kernel

private theorem ja_text : Text 0x4011ba [0x0f,0x87,0xed,0,0,0] := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11ba 6 <;> decide +kernel

private theorem next {h s z pc bytes pre eff} (m : Control.MachineControl h s) (active : Control.selected s)
    (i : StepInputs) (same : z.external = s.external) (ready : ReadyToStepAt i.tsc i.pageFaultPresent z)
    (atPc : z.RIP = pc) (text : Text pc bytes) (free : refusalFree bytes = true)
    (short : bytes.length < 2^32) (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState z i.bits)) :
    ∃ u, Engine.step P z (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      (eff (attemptState z i.bits)).Holds z u ∧
      u.external = (applyWrites z (eff (attemptState z i.bits)).writes).external := by
  obtain ⟨task,exec,_⟩ := m.user active
  obtain ⟨ref, live⟩ : ∃ ref, z.external.userExecution? pid1 = some ref := by rw [same]; exact ⟨task,exec⟩
  have fetch : CodeIn (codeRange pc bytes) z := by
    intro x member
    change _ ∧ MemoryLayout.CodeByte z.external _ _
    rw [same]
    exact m.fetch active text x member
  have atIP : CodeIn (codeRange z.RIP bytes) z := atPc ▸ fetch
  obtain ⟨stored,low⟩ := codeAt_of_codeIn atIP (refusalFree_ne_nil free) short
  exact engineStep_of_stepExact z pid1 ref i live ready step exactly fetch guard
    (refusal_of_codeAt z bytes free stored low)

private abbrev indexMode : AddrMode := .base 2 (.d8 0xff)

private theorem cmp_falls {x : BitVec 32} {flags : StatusFlags}
    (carry : flags.CF = (cmpSpec x 5).CF) (zero : flags.ZF = (cmpSpec x 5).ZF)
    (fall : condHolds 7 flags = false) : x.toNat ≤ 5 := by
  rw [condHolds_7, carry, zero] at fall
  change (!(decide (x.toNat < 5) || (x - 5 == 0))) = false at fall
  by_cases lt : x.toNat < 5
  · omega
  · have eq : x - 5 = 0 := by simpa [lt] using fall
    have hx : x = 5 := by simpa [BitVec.sub_eq_iff_eq_add] using eq
    rw [hx]
    decide

/-- Execute MOV, LEA, CMP and JA from the gate_phase prologue. The local
run transports both incoming pointers and, on the path to the indirect
JMP, proves its unsigned table index is at most five. -/
theorem dispatcher_guard_run {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011b1) (mov lea cmp ja : StepInputs) :
    ∃ a b c u, Engine.step P s (.run mov) = .next a [] ∧ Engine.step P a (.run lea) = .next b [] ∧
      Engine.step P b (.run cmp) = .next c [] ∧ Engine.step P c (.run ja) = .next u [] ∧
      (u.RIP = 0x4012ad ∨ u.RIP = 0x4011c0) ∧
      u.regValue .rbx = s.regValue .rdi ∧ u.regValue .rsi = s.regValue .rsi ∧
      let op := (s.regValue .rdx).setWidth 32
      u.regValue .rax = (op - 1).zeroExtend 64 ∧ (u.RIP = 0x4011c0 → (op - 1).toNat ≤ 5) := by
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) mov
  obtain ⟨a,runA,readyA,ma,extA⟩ := next m active mov rfl ready pc mov_text (by decide) (by decide)
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4011b1 0x48 0xfb (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4011b1 0x48 0xfb (by decide) (by decide)) _ _) pc
  have rbxA : a.regValue .rbx = s.regValue .rdi := ma.writes
  have rdxA : a.regValue .rdx = s.regValue .rdx := ma.agrees.agree (.reg 2) (by simp <;> decide) rfl
  have rsiA : a.regValue .rsi = s.regValue .rsi := ma.agrees.agree (.reg 6) (by simp <;> decide) rfl
  have ipA : a.RIP = 0x4011b4 := ma.rip
  obtain ⟨b,runB,readyB,lb,extB⟩ := next m active lea extA readyA.of_inputs ipA lea_text (by decide) (by decide)
    (StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 indexMode (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 indexMode (by decide) (by decide) (by decide)) _ _) ipA
  let op := (s.regValue .rdx).setWidth 32
  have idx : b.regValue .rax = (op - 1).zeroExtend 64 := by
    have got := lb.writes
    change b.regValue .rax = (((a.regValue .rdx + (0xffffffffffffffff : BitVec 64)).setWidth 32).setWidth 64) at got
    rw [got,rdxA]
    dsimp only [op]
    rw [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), BitVec.sub_eq_add_neg]
    rfl
  have rbxB : b.regValue .rbx = a.regValue .rbx := lb.agrees.agree (.reg 3) (by simp <;> decide) rfl
  have rsiB : b.regValue .rsi = a.regValue .rsi := lb.agrees.agree (.reg 6) (by simp <;> decide) rfl
  have ipB : b.RIP = 0x4011b7 := lb.rip
  have bSame : b.external = s.external := extB.trans extA
  obtain ⟨c,runC,readyC,cmpC,extC⟩ := next m active cmp bSame readyB.of_inputs ipB cmp_text (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 5 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 5 (by decide) (by decide)) _ _) ipB
  have ipC : c.RIP = 0x4011ba := cmpC.rip
  have cSame : c.external = s.external := extC.trans bSame
  letI := Platform.Profile.bindings ja.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := ja.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel ja.tsc ja.pageFaultPresent
  letI := dataModel ja.tsc ja.pageFaultPresent
  obtain ⟨u,runU,_,jump,_⟩ := next m active ja cSame readyC.of_inputs ipC ja_text (by decide) (by decide)
    (jcc_rel32_effect_step (σ := KernelData) 0x4011ba 7 0xed)
    (jcc_rel32_effect_exact (σ := KernelData) 0x4011ba 7 0xed)
    ⟨ipC,fun _ => by change _ < 2^47; decide⟩
  have keep (g : BitVec 5) : u.GPR[gprIndex g] = b.GPR[gprIndex g] := by
    have cu : u.GPR[gprIndex g] = c.GPR[gprIndex g] :=
      jump.agrees.agree (.reg g) (by simp [jccEffect]) rfl
    exact cu.trans (cmpC.agrees.agree (.reg g) (by simp) rfl)
  have dest := jump.rip
  change u.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS c.RFLAGS) then 0x4012ad else 0x4011c0) at dest
  refine ⟨a,b,c,u,runA,runB,runC,runU,by split at dest <;> simp [dest],
    (keep 3).trans (rbxB.trans rbxA),(keep 6).trans (rsiB.trans rsiA),(keep 0).trans idx,?_⟩
  intro fall
  have branch : condHolds 7 (StatusFlags.ofRFLAGS c.RFLAGS) = false := by
    cases cc : condHolds 7 (StatusFlags.ofRFLAGS c.RFLAGS)
    · rfl
    · simp only [cc, ite_true] at dest
      exact (by decide : (0x4012ad : BitVec 64) ≠ 0x4011c0) (dest.symm.trans fall) |>.elim
  have source : (b.regValue .rax).setWidth 32 = op - 1 := by rw [idx]; simp
  rw [← source]
  apply cmp_falls _ _ branch
  · exact cmpC.flags.1
  · exact cmpC.flags.2.2.2.1

private theorem observed {h s i u es pc bytes pre eff} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : Text pc bytes) (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState s i.bits)) : (eff (attemptState s i.bits)).Holds s u := by
  have ready := (m.gateAt sel (ip ▸ limits.1) (ip ▸ limits.2.1)).ready (ip ▸ limits.2.2) i
  obtain ⟨v,actual,_,holds,_⟩ := next m sel i rfl ready ip text free short step exactly guard
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  exact holds

theorem dispatcher_mov_effect {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b1) (run : Engine.step P s (.run i) = .next u es) :
    CryptoBridge.KernelTables s u ∧ u.regValue .rbx = s.regValue .rdi ∧
      u.regValue .rsi = s.regValue .rsi ∧ u.regValue .rdx = s.regValue .rdx := by
  have hold := observed m sel ip run (by decide +kernel) mov_text (by decide) (by decide)
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4011b1 0x48 0xfb (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4011b1 0x48 0xfb (by decide) (by decide)) _ _) ip
  exact ⟨CryptoBridge.kernelTables_of_effect hold,hold.writes,
    hold.agrees.agree (.reg 6) (by simp <;> decide) rfl,hold.agrees.agree (.reg 2) (by simp <;> decide) rfl⟩

theorem dispatcher_lea_registers {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b4) (run : Engine.step P s (.run i) = .next u es) :
    CryptoBridge.KernelTables s u ∧ u.regValue .rax = (((s.regValue .rdx).setWidth 32) - 1).zeroExtend 64 ∧
      u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rsi = s.regValue .rsi ∧
      u.regValue .rdx = s.regValue .rdx := by
  have hold := observed m sel ip run (by decide +kernel) lea_text (by decide) (by decide)
    (StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 indexMode (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 indexMode (by decide) (by decide) (by decide)) _ _) ip
  refine ⟨CryptoBridge.kernelTables_of_effect hold,?_,hold.agrees.agree (.reg 3) (by simp <;> decide) rfl,
    hold.agrees.agree (.reg 6) (by simp <;> decide) rfl,hold.agrees.agree (.reg 2) (by simp <;> decide) rfl⟩
  have got := hold.writes
  change u.regValue .rax = (((s.regValue .rdx + (0xffffffffffffffff : BitVec 64)).setWidth 32).setWidth 64) at got
  rw [got,BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),BitVec.sub_eq_add_neg]
  rfl

theorem dispatcher_lea_effect {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b4) (run : Engine.step P s (.run i) = .next u es) :
    CryptoBridge.KernelTables s u ∧ u.regValue .rax = (((s.regValue .rdx).setWidth 32) - 1).zeroExtend 64 ∧
      u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rsi = s.regValue .rsi := by
  obtain ⟨tables,ax,bx,si,_⟩ := dispatcher_lea_registers m sel ip run
  exact ⟨tables,ax,bx,si⟩

theorem dispatcher_cmp_effect {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b7) (run : Engine.step P s (.run i) = .next u es) :
    CryptoBridge.KernelTables s u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      (condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = false → ((s.regValue .rax).setWidth 32).toNat ≤ 5) := by
  have hold := observed m sel ip run (by decide +kernel) cmp_text (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 5 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 5 (by decide) (by decide)) _ _) ip
  refine ⟨CryptoBridge.kernelTables_of_effect hold,?_,cmp_falls hold.flags.1 hold.flags.2.2.2.1⟩
  intro r
  have g := hold.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp) rfl
  cases r <;> exact g

theorem dispatcher_ja_effect {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011ba) (run : Engine.step P s (.run i) = .next u es) :
    CryptoBridge.KernelTables s u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      (u.RIP = 0x4011c0 → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  have hold := observed m sel ip run (by decide +kernel) ja_text (by decide) (by decide)
    (jcc_rel32_effect_step (σ := KernelData) 0x4011ba 7 0xed) (jcc_rel32_effect_exact (σ := KernelData) 0x4011ba 7 0xed)
    ⟨ip,fun _ => by change _ < 2^47; decide⟩
  refine ⟨CryptoBridge.kernelTables_of_effect hold,?_,?_⟩
  · intro r
    have g := hold.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp [jccEffect]) rfl
    cases r <;> exact g
  · intro fall
    have dest := hold.rip
    change u.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x4012ad else 0x4011c0) at dest
    cases cc : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS)
    · rfl
    · simp only [cc,ite_true] at dest
      exact (by decide : (0x4012ad : BitVec 64) ≠ 0x4011c0) (dest.symm.trans fall) |>.elim

end ProvableZdr.Gate.Proof.CallSetup
