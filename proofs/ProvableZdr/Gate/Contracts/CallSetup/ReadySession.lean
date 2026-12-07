import ProvableZdr.Gate.Contracts.CallSetup.ReadyRegisters
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part00
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import X86Proofs.Instructions.Add.Generated.Imm32.Triple

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Crypto
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private noncomputable def readyAddress : GateEffectSite :=
  phase_effect 0x4012e0, [0x4c,0x8d,0x83,0xa9,0x30,0x10,0], 7, 15, 74, Img.Fn.f_4011a0.b15, 5,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step _ 0x4c (by decide) 0 (.base 3 (.d32 0x1030a9))
      (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact _ 0x4c (by decide) 0 (.base 3 (.d32 0x1030a9))
      (by decide) (by decide) (by decide)) t p)

private noncomputable def readyByte : GateEffectSite :=
  phase_effect 0x4012e7, [0xc6,0x83,0xad,0x30,0x10,0,0x59], 7, 15, 75, Img.Fn.f_4011a0.b15, 6,
    (fun t p => StepEffectAt.of_models (fun _ => mov_m8_imm8_effect_step_data _ (.base 3 (.d32 0x1030ad))
      (by decide) (by decide) (by decide) 0x59) t p),
    (fun t p => StepExactAt.of_models (fun _ => mov_m8_imm8_effect_exact_data _ (.base 3 (.d32 0x1030ad))
      (by decide) (by decide) (by decide) 0x59) t p)

private noncomputable def readyKey : GateEffectSite :=
  phase_effect 0x4012ee, [0x48,0x81,0xc3,0x30,0x30,0,0], 7, 15, 76, Img.Fn.f_4011a0.b15, 8,
    (fun t p => StepEffectAt.of_model (add_r64_imm32_effect_step _ 0x48 0xc3 0x3030 (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (add_r64_imm32_effect_exact _ 0x48 0xc3 0x3030 (by decide) (by decide) (by decide)) t p)

def ReadySession : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4012e0 →
  s.regValue .rbx = 0x44e040

private noncomputable def block := callBlocks[1]'(by decide +kernel)

private theorem ready_before_args (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (base : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x4012e0 →
      s.regValue .rbx = 0x44e040) {h s w} (qh : Q h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4012fd) :
    s.regValue .rbx = 0x451070 ∧ s.regValue .r8 = 0x5510e9 := by
  let p : InstructionPath := ⟨block.pc,7⟩
  have mem : block ∈ callBlocks := List.getElem_mem ..
  have within : 7 ≤ block.path.steps := by decide +kernel
  have incoming {hist st v} (q : Q hist) (iv : Invariant installed hist st v) : ¬ ExceptionalIncoming hist p := by
    rintro ⟨pre,e,post,cursor,split,source,j,atPC,wrong⟩
    exact crypto_caller_of_prior mem (transfers q iv) iv ⟨pre,e,post,cursor,split,source,
      ⟨j.val, by have := j.isLt; change j.val < 7 at this; omega⟩,atPC,wrong⟩
  let F (j : Nat) (t : KernelState) := t.regValue .rbx = (if j < 6 then 0x44e040 else 0x451070) ∧
    t.regValue .r8 = 0x5510e9
  refine (field_of_path_steps_when Q back incoming 3 F (by decide +kernel)
    (fun view f => ⟨(Receive.register_view view _).trans f.1,(Receive.register_view view _).trans f.2⟩)
    ?_ qh inv (k := 7) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc.trans (by decide +kernel)⟩).2
  intro j le h t w i u es q prior active ip prev step
  have m := prior.endpoint.refined.machine
  have n : j.val < 7 := j.isLt
  have positions : j = ⟨3,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨5,by decide⟩ ∨ j = ⟨6,by decide⟩ := by
    simp only [Fin.ext_iff]; omega
  rcases positions with rfl | rfl | rfl | rfl
  · obtain ⟨hold,backing⟩ := readyAddress.step m active (ip.trans (by decide +kernel)) step
    have session := base q prior active (ip.trans (by decide +kernel))
    have addr : u.regValue .r8 = t.regValue .rbx + 0x1030a9 := hold.writes
    rw [session] at addr
    have same : u.regValue .rbx = t.regValue .rbx :=
      hold.agrees.agree (.reg 3) (by change ¬ Component.reg 3 ∈ [Component.reg 8,.rip]; decide) rfl
    exact ⟨by unfold KernelTables; rw [backing],same.trans session,addr⟩
  · have old := prev (by decide)
    obtain ⟨tables,regs⟩ := Receive.store_keeps_registers readyByte m active (ip.trans (by decide +kernel)) step
      (by intro t n; change ¬ Component.reg n ∈ [Component.mem _ _,.rip]; simp)
    exact ⟨tables,(regs .rbx).trans old.1,(regs .r8).trans old.2⟩
  · have old := prev (by decide)
    obtain ⟨hold,backing⟩ := readyKey.step m active (ip.trans (by decide +kernel)) step
    have addr : u.regValue .rbx = t.regValue .rbx + 0x3030 := hold.writes
    rw [show t.regValue .rbx = 0x44e040 from old.1] at addr
    have same : u.regValue .r8 = t.regValue .r8 :=
      hold.agrees.agree (.reg 8) (by change ¬ Component.reg 8 ∈ [Component.reg 3,.flags,.rip]; decide) rfl
    exact ⟨by unfold KernelTables; rw [backing],addr,same.trans old.2⟩
  · have old := prev (by decide)
    obtain ⟨tables,regs⟩ := Receive.store_keeps_registers (storeEffects00[2]'(by decide)) m active (ip.trans (by decide +kernel)) step
      (by intro t n; change ¬ Component.reg n ∈ [Component.mem _ _,.rip]; simp)
    exact ⟨tables,(regs .rbx).trans old.1,(regs .r8).trans old.2⟩

private def readyInputs : KnownRegs
  | .rbx => some 0x451070 | .r8 => some 0x5510e9 | _ => none

theorem ready_seal_pointers_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (session : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x4012e0 →
      s.regValue .rbx = 0x44e040) {h s w} (qh : Q h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    reg s .rdi = 0x451070 ∧ reg s .r8 = 0x5510e9 := by
  have mem : block ∈ callBlocks := List.getElem_mem ..
  obtain ⟨_,regs⟩ := assignment_block_cases_when (fun _ : Unit => readyInputs) mem Q back transfers readyRows 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun q prior active atPC => by
      obtain ⟨key,out⟩ := ready_before_args Q back transfers session q prior active (atPC.trans (by decide +kernel))
      refine ⟨(),?_⟩
      intro g v eq
      cases g <;> simp [readyInputs] at eq <;> subst v <;> assumption) qh inv sel (pc.trans (by decide +kernel))
  exact ⟨congrArg BitVec.toNat (regs .rdi 0x451070 rfl),congrArg BitVec.toNat (regs .r8 0x5510e9 rfl)⟩

theorem ready_seal_pointers (coverage : GateTransferCoverage) (session : ReadySession) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    reg s .rdi = 0x451070 ∧ reg s .r8 = 0x5510e9 :=
  ready_seal_pointers_when (fun _ => True) (fun _ => trivial) (fun _ iv => coverage.prior iv)
    (fun _ prior active at0 => session prior active at0) trivial inv sel pc

theorem seal_callers_of_session (coverage : GateTransferCoverage) (session : ReadySession)
    (forward : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401319 → s.RFLAGS.DF = 0)
    (reply : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
      s.RFLAGS.DF = 0 ∧ reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧
        reg s .r8 = 0x5510f1) : GcmSealCallers :=
  seal_callers_of_pointers coverage (fun inv sel pc =>
    ⟨(ready_seal_pointers coverage session inv sel pc).1,(ready_seal_pointers coverage session inv sel pc).2,
      forward inv sel pc⟩) reply

end ProvableZdr.Gate.Proof.CallSetup
