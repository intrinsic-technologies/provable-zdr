import ProvableZdr.Gate.Contracts.Receive.LoadPeer
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows

/-! `LoadSession` from the two requested history results.

* `LoadDispatchArrival`: the dispatcher arrival at LOAD's phase target, as `NoExceptionalIncoming`
  for gate_phase's MOV, LEA, CMP, JA, the indexed JMP, then 0x401dc5 and 0x401dcc (to 0x401dd2).
* `GatePhaseSession`: RDI holds the session pointer when PID 1 is at gate_phase's MOV RBX,RDI.

The MOV copies RDI to RBX and the six later instructions keep RBX. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- gate_phase from MOV RBX,RDI through the indexed JMP into LOAD's arm, ending at 0x401dd2. -/
def loadDispatchPath : InstructionPath :=
  ⟨fun j => ([0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x401dc5,0x401dcc,0x401dd2] : List (BitVec 64)).getD j 0, 7⟩

/-- Requested premise: the dispatcher arrival at LOAD's phase target. -/
def LoadDispatchArrival : Prop := NoExceptionalIncoming loadDispatchPath

/-- Requested premise: RDI holds the session pointer at gate_phase's MOV RBX,RDI. -/
def GatePhaseSession : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4011b1 →
    s.regValue .rdi = 0x44e040

/-- One accepted PID-1 instruction with a certified model: its effect holds and memory is exactly
its write list. -/
theorem step_holds {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    {ip : BitVec 64} (pc : s.RIP = ip) (actual : Engine.step P s (.run i) = .next u es)
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect} (bytes : List UInt8)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange ip bytes) eff)
    (precise : StepExactAt i.tsc i.pageFaultPresent pre (codeRange ip bytes) eff)
    (guard : pre (attemptState s i.bits))
    (loaded : ∀ x ∈ codeRange ip bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (low : ip.toNat + bytes.length ≤ LinuxUserProofs.Memory.userLimit)
    (inText : 0x400000 ≤ ip.toNat ∧ ip.toNat < 0x407000)
    (single : ip.toNat ∉ ReleasePC.repeatString) :
    (eff (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external := by
  have gate := m.gateAt active (pc ▸ inText.1) (pc ▸ inText.2)
  have code := m.fetch active loaded
  have executable := refusal_of_codeAt s bytes free (by
    rw [pc]; exact fun j hj => (code _ (mem_codeRange _ _ j hj)).2) (pc ▸ low)
  obtain ⟨task,user,_⟩ := m.user active
  obtain ⟨v,run,_,holds,changed⟩ := engineStep_of_stepExact s pid1 task i user
    (gate.ready (pc ▸ single) i) step precise code guard executable
  obtain rfl := (Step.Result.next.inj (run.symm.trans actual)).1
  exact ⟨holds,changed⟩

private noncomputable def phaseJump : GateEffectSite :=
  phase_effect 0x4011c0, [0xff,0x24,0xc5,0x78,0x70,0x40,0x00], 7, 1, 11, Img.Fn.f_4011a0.b1, 1,
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x4011c0 (.abs (some 0) 3 0x407078)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p),
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x4011c0 (.abs (some 0) 3 0x407078)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)

private noncomputable def kindCheck : GateEffectSite :=
  phase_effect 0x401dc5, [0x80,0xbb,0x80,0x30,0x00,0x00,0x04], 7, 45, 464, Img.Fn.f_4011a0.b45, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data 0x401dc5 (.base 3 (.d32 0x3080)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data 0x401dc5 (.base 3 (.d32 0x3080)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4)) tsc pf))

private theorem text_4011b1 : ∀ x ∈ codeRange 0x4011b1 [0x48,0x89,0xfb], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11b1 3 <;> decide +kernel
private theorem text_4011b4 : ∀ x ∈ codeRange 0x4011b4 [0x8d,0x42,0xff], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11b4 3 <;> decide +kernel
private theorem text_4011b7 : ∀ x ∈ codeRange 0x4011b7 [0x83,0xf8,0x05], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11b7 3 <;> decide +kernel
private theorem text_4011ba : ∀ x ∈ codeRange 0x4011ba [0x0f,0x87,0xed,0x00,0x00,0x00], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x11ba 6 <;> decide +kernel
private theorem text_401dcc : ∀ x ∈ codeRange 0x401dcc [0x0f,0x85,0xa1,0x0b,0x00,0x00], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x1dcc 6 <;> decide +kernel

/-- MOV RBX,RDI. -/
private theorem mov_rbx {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011b1) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rbx = s.regValue .rdi := by
  obtain ⟨holds,ext⟩ := step_holds m active pc run [0x48,0x89,0xfb]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4011b1 0x48 0xfb (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4011b1 0x48 0xfb (by decide) (by decide)) _ _)
    pc text_4011b1
    (by decide) (by decide) (by decide) (by decide +kernel)
  exact ⟨ext.trans rfl, holds.writes⟩

/-- The six later instructions keep RBX and the kernel tables. -/
private theorem rbx_keep {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (site : s.RIP ∈ [0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x401dc5,0x401dcc]) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx := by
  have tables (ext : u.external = s.external) : KernelTables s u := by unfold KernelTables; rw [ext]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with pc | pc | pc | pc | pc | pc
  · obtain ⟨holds,ext⟩ := step_holds m active pc run [0x8d,0x42,0xff]
      (StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide)) _ _)
      pc text_4011b4
      (by decide) (by decide) (by decide) (by decide +kernel)
    exact ⟨tables (ext.trans rfl), holds.agrees.agree (.reg 3) (by simp <;> decide) rfl⟩
  · obtain ⟨holds,ext⟩ := step_holds m active pc run [0x83,0xf8,0x05]
      (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 5 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 5 (by decide) (by decide)) _ _)
      pc text_4011b7
      (by decide) (by decide) (by decide) (by decide +kernel)
    exact ⟨tables (ext.trans rfl), holds.agrees.agree (.reg 3) (by simp) rfl⟩
  · obtain ⟨holds,ext⟩ := step_holds m active pc run [0x0f,0x87,0xed,0x00,0x00,0x00]
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x4011ba 7 0xed)) _ _)
      (StepExactAt.of_models (fun _ => (jcc_rel32_effect_exact 0x4011ba 7 0xed)) _ _)
      (fun _ _ => ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      text_4011ba
      (by decide) (by decide) (by decide) (by decide +kernel)
    exact ⟨tables (ext.trans rfl), holds.agrees.agree (.reg 3) (by simp [jccEffect]) rfl⟩
  · obtain ⟨holds,ext⟩ := phaseJump.step m active pc run
    exact ⟨by unfold KernelTables; rw [ext], holds.agrees.agree (.reg 3)
      (by change Component.reg 3 ∉ [Component.rip]; decide) rfl⟩
  · obtain ⟨holds,ext⟩ := kindCheck.step m active pc run
    exact ⟨by unfold KernelTables; rw [ext], holds.agrees.agree (.reg 3) (by simp [kindCheck, GateEffectSite.ofModels]) rfl⟩
  · obtain ⟨holds,ext⟩ := step_holds m active pc run [0x0f,0x85,0xa1,0x0b,0x00,0x00]
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x401dcc 5 0xba1)) _ _)
      (StepExactAt.of_models (fun _ => (jcc_rel32_effect_exact 0x401dcc 5 0xba1)) _ _)
      (fun _ _ => ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩)
      text_401dcc
      (by decide) (by decide) (by decide) (by decide +kernel)
    exact ⟨tables (ext.trans rfl), holds.agrees.agree (.reg 3) (by simp [jccEffect]) rfl⟩

/-- LOAD's session register at one history, from the dispatcher arrival on that history
and the gate_phase entry RDI at its prefixes. -/
theorem load_session_at {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x401dd2) (arrival : ¬ ExceptionalIncoming h loadDispatchPath)
    (entry : ∀ {front x back c}, h = front ++ x :: back → Invariant installed front x.before c →
      Control.selected x.before → x.before.RIP = 0x4011b1 → x.before.regValue .rdi = 0x44e040) :
    s.regValue .rbx = 0x44e040 := by
  obtain ⟨front,x,back,i,hist,hist',split,ran,run,mx,selx,ipx,step,_,carry⟩ :=
    block_after_on inv active arrival (by decide +kernel) (k := 7) (by decide) (by rw [pc]; decide +kernel)
      (A := []) (q := 0x4011b1) (B := [0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x401dc5,0x401dcc])
      (by decide +kernel) (by decide) (fun t => t.regValue .rbx) rbx_keep
      (fun same => register_view same _)
  obtain ⟨ext,value⟩ := mov_rbx mx selx ipx step
  obtain ⟨_,kept⟩ := carry (by unfold KernelTables; rw [ext])
  obtain ⟨cursor,atX⟩ := inv.prefix front.length x (by simp [split])
  have invX : Invariant installed front x.before cursor := by
    rw [split] at atX
    simpa using atX
  rw [kept, value, entry split invX selx ipx]

/-- `LoadSession` from the two requested results. -/
theorem load_session (arrival : LoadDispatchArrival) (entry : GatePhaseSession) : LoadSession :=
  fun inv active pc => load_session_at inv active pc (arrival inv) (fun _ invX selx ipx => entry invX selx ipx)

end ProvableZdr.Gate.Proof.Receive
