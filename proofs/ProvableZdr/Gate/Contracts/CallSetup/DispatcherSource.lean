import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.CallSetup.IndirectTable
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private abbrev mode : AddrMode := .abs (some 0) 3 0x407078

private noncomputable def phaseJump : GateEffectSite :=
  phase_effect 0x4011c0, [0xff,0x24,0xc5,0x78,0x70,0x40,0x00], 7, 1, 11, Img.Fn.f_4011a0.b1, 1,
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x4011c0 mode
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p),
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x4011c0 mode
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)

/-- The indirect phase dispatch changes only the instruction pointer. -/
theorem dispatcher_jump_frame {h s u i es} (m : Control.MachineControl h s)
    (sel : gateUser s) (pc : s.RIP = 0x4011c0)
    (step : Engine.step P s (.run i) = .next u es) :
    CryptoBridge.KernelTables s u ∧ ∀ r : Syntax.Reg, u.regValue r = s.regValue r := by
  obtain ⟨hold,ext⟩ := phaseJump.step m sel pc step
  refine ⟨by unfold CryptoBridge.KernelTables; rw [ext], ?_⟩
  intro r
  have eq := hold.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val))
    (by change Component.reg _ ∉ [Component.rip]; simp) rfl
  cases r <;> exact eq

set_option maxRecDepth 8192 in
private theorem table_rows : ∀ row : Fin 6,
    (rodataTarget (0x78+8*row.val)).toNat = Successor.phaseTarget row ∧
      (Successor.phaseTarget row = 0x401dc5 ↔ row.val = 3) ∧
      (Successor.phaseTarget row = 0x40133a ↔ row.val = 2) := by decide +kernel

/-- Observe the table index, actual landing address and unchanged SESSION and
CONFIG registers on the same JMP edge. Only rows two and three select
the WEIGHTS and LOAD entries, respectively. -/
theorem dispatcher_jump_row {h s u w i es} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x4011c0) (row : Fin 6)
    (index : s.regValue .rax = BitVec.ofNat 64 row.val)
    (step : Engine.step P s (.run i) = .next u es) :
    u.RIP.toNat = Successor.phaseTarget row ∧ u.regValue .rbx = s.regValue .rbx ∧
      u.regValue .rsi = s.regValue .rsi ∧ (u.RIP = 0x401dc5 ↔ row.val = 3) ∧
      (u.RIP = 0x40133a ↔ row.val = 2) := by
  obtain ⟨eff,_⟩ := phaseJump.step inv.endpoint.refined.machine active pc step
  have addr : mode.addr (attemptState s i.bits) (0x4011c0+7) =
      BitVec.ofNat 64 (0x407000+(0x78+8*row.val)) := by
    change (s.regValue .rax <<< 3) + 0x407078 = _
    rw [index]; clear index; revert row; decide +kernel
  have dest := eff.rip
  change u.RIP = memLoad s.external (mode.addr (attemptState s i.bits) (0x4011c0+7)) 64 at dest
  rw [addr,reached_rodata_target inv active _ (by have := row.isLt; omega)] at dest
  obtain ⟨value,load,weights⟩ := table_rows row
  have target := (congrArg BitVec.toNat dest).trans value
  refine ⟨target,eff.agrees.agree (.reg 3) (by change Component.reg 3 ∉ [Component.rip]; decide) rfl,eff.agrees.agree (.reg 6) (by change Component.reg 6 ∉ [Component.rip]; decide) rfl,?_,?_⟩
  · exact (BitVec.toNat_inj (x := u.RIP) (y := 0x401dc5)).symm.trans (target ▸ load)
  · exact (BitVec.toNat_inj (x := u.RIP) (y := 0x40133a)).symm.trans (target ▸ weights)

/-- Extend the witnessed MOV, LEA, CMP, JA prefix through the actual JMP.
The op is the incoming EDX. LOAD and WEIGHTS recover it from the target. -/
theorem dispatcher_op_of_steps {h k s a b c j u w es} (m : Control.MachineControl h s)
    (active : gateUser s) (start : s.RIP = 0x4011b1) (mov lea cmp ja jump : StepInputs)
    (aRun : Engine.step P s (.run mov) = .next a []) (bRun : Engine.step P a (.run lea) = .next b [])
    (cRun : Engine.step P b (.run cmp) = .next c []) (jRun : Engine.step P c (.run ja) = .next j [])
    (inv : Invariant installed k j w) (atJump : gateUser j) (source : j.RIP = 0x4011c0)
    (jumpRun : Engine.step P j (.run jump) = .next u es) :
    let op := (s.regValue .rdx).setWidth 32
    ∃ row : Fin 6, row.val = (op - 1).toNat ∧ j.regValue .rax = BitVec.ofNat 64 row.val ∧
      u.RIP.toNat = Successor.phaseTarget row ∧ u.regValue .rbx = s.regValue .rdi ∧
      u.regValue .rsi = s.regValue .rsi ∧ (u.RIP = 0x401dc5 ↔ op = 4) ∧
      (u.RIP = 0x40133a ↔ op = 3) := by
  let op := (s.regValue .rdx).setWidth 32
  obtain ⟨a',b',c',j',ha,hb,hc,hj,_,rbx,rsi,rax,bound⟩ := dispatcher_guard_run m active start mov lea cmp ja
  cases (Step.Result.next.inj (ha.symm.trans aRun)).1
  cases (Step.Result.next.inj (hb.symm.trans bRun)).1
  cases (Step.Result.next.inj (hc.symm.trans cRun)).1
  cases (Step.Result.next.inj (hj.symm.trans jRun)).1
  have small : (op-1).toNat ≤ 5 := bound source
  let row : Fin 6 := ⟨(op - 1).toNat,by omega⟩
  have idx : j.regValue .rax = BitVec.ofNat 64 row.val := by
    rw [rax]
    apply BitVec.toNat_inj.mp
    change ((op-1).setWidth 64).toNat = (BitVec.ofNat 64 (op-1).toNat).toNat
    rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨dest,bx,si,load,weights⟩ := dispatcher_jump_row inv atJump source row idx jumpRun
  refine ⟨row,rfl,idx,dest,bx.trans rbx,si.trans rsi,load.trans ?_,weights.trans ?_⟩
  · change (op-1).toNat = 3 ↔ op = 4
    rw [show 3 = (3 : BitVec 32).toNat from rfl,BitVec.toNat_inj,BitVec.sub_eq_iff_eq_add]; rfl
  · change (op-1).toNat = 2 ↔ op = 3
    rw [show 2 = (2 : BitVec 32).toNat from rfl,BitVec.toNat_inj,BitVec.sub_eq_iff_eq_add]; rfl

end ProvableZdr.Gate.Proof.CallSetup
