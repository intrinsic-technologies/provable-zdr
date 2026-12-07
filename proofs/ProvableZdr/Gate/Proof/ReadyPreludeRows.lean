import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Census CallSetup CryptoBridge

/-- The READY marker loads opcode 0x85. Its dispatcher chooses neither
the request jump table nor the engine handler before calling AES. -/
def readyPrepPCs : List Nat := [
  0x400e30, 0x400e37, 0x400e3e, 0x400e43, 0x400e45, 0x400014, 0x400016, 0x400019,
  0x400020, 0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa,
  0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4012ad, 0x4012b3, 0x4012b9, 0x4012bf,
  0x4012c5, 0x4012cf, 0x4012d9, 0x4012e0, 0x4012e7, 0x4012ee, 0x4012f5, 0x4012fd,
  0x401302, 0x401308, 0x40130b, 0x401312, 0x401319]

def readyPrepPC (n : Nat) := BitVec.ofNat 64 (readyPrepPCs.getD n 0)

def ReadyTag (n : Nat) (s : KernelState) : Prop :=
  match n with
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 20 | 22 => s.regValue .rdx = 0x85
  | 18 => s.regValue .rdx = 0x85 ∧ s.regValue .rax = 0x84
  | 19 => s.regValue .rdx = 0x85 ∧ condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  | 21 => s.regValue .rdx = 0x85 ∧ condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | 23 => condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  | _ => True

private theorem hold_rdx {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (pc : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components) : u.regValue .rdx = s.regValue .rdx :=
  (row.step m sel pc step).1.agrees.agree (.reg 2) free rfl

private theorem branch {h s w i u es} {p : BitVec 64} {cc : BitVec 4} {disp : BitVec 32} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = p) (lo : 0x400000 ≤ p.toNat) (hi : p.toNat < 0x407000)
    (check : (JumpForm.jcc32 cc disp).check p = true) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc32 cc disp).target p else BitVec.add p 6 := by
  obtain ⟨_,_,regs,dest⟩ := Receive.jumpForm_step_exact (.jcc32 cc disp) inv.endpoint.refined.machine sel
    (pc ▸ lo) (pc ▸ hi) (pc ▸ check) step
  exact ⟨congrArg (fun gprs => gprs[gprIndex 2]) regs,pc ▸ dest⟩

set_option maxRecDepth 8192 in
theorem ready_prep_step (j : Fin 36) {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = readyPrepPC j) (tag : ReadyTag j s) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = readyPrepPC (j.val+1) ∧ ReadyTag (j.val+1) u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨n,bound⟩ := j
  match n with
  | 0 =>
    have atPC : s.RIP = 0x400e30 := pc
    obtain ⟨tables,_,flow⟩ := F400980P1.step400e30 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 1 =>
    have atPC : s.RIP = 0x400e37 := pc
    obtain ⟨tables,_,flow⟩ := F400980P1.step400e37 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 2 =>
    have atPC : s.RIP = 0x400e3e := pc
    obtain ⟨tables,_,flow⟩ := F400980P1.step400e3e inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (F400980P1.row400e3e.step m sel atPC step).1.writes
  | 3 =>
    have atPC : s.RIP = 0x400e43 := pc
    obtain ⟨tables,_,flow⟩ := F400980P1.step400e43 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F400980P1.row400e43 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F400980P1.row400e43,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 4 =>
    have atPC : s.RIP = 0x400e45 := pc
    obtain ⟨tables,_,flow⟩ := F400980P1.step400e45 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · obtain ⟨_,_,_,_,_,regs,_⟩ := Receive.direct_call_exec (dest := 0x400014) m sel (by rw [atPC]; decide +kernel) (by rw [atPC]; decide +kernel) step
      exact (regs 2 (by decide)).trans tag
  | 5 =>
    have atPC : s.RIP = 0x400014 := pc
    obtain ⟨tables,_,flow⟩ := F400014.step400014 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F400014.row400014 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F400014.row400014,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 6 =>
    have atPC : s.RIP = 0x400016 := pc
    obtain ⟨tables,_,flow⟩ := F400014.step400016 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F400014.row400016 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F400014.row400016,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 7 =>
    have atPC : s.RIP = 0x400019 := pc
    obtain ⟨tables,_,flow⟩ := F400014.step400019 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F400014.row400019 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F400014.row400019,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 8 =>
    have atPC : s.RIP = 0x400020 := pc
    obtain ⟨tables,_,flow⟩ := F400014.step400020 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · obtain ⟨_,_,_,_,_,regs,_⟩ := Receive.direct_call_exec (dest := 0x4011a0) m sel (by rw [atPC]; decide +kernel) (by rw [atPC]; decide +kernel) step
      exact (regs 2 (by decide)).trans tag
  | 9 =>
    have atPC : s.RIP = 0x4011a0 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011a0 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011a0 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a0,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 10 =>
    have atPC : s.RIP = 0x4011a1 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011a1 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011a1 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a1,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 11 =>
    have atPC : s.RIP = 0x4011a3 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011a3 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011a3 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a3,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 12 =>
    have atPC : s.RIP = 0x4011a5 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011a5 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011a5 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a5,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 13 =>
    have atPC : s.RIP = 0x4011a7 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011a7 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011a7 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a7,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 14 =>
    have atPC : s.RIP = 0x4011a9 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011a9 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011a9 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a9,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 15 =>
    have atPC : s.RIP = 0x4011aa := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011aa inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011aa m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011aa,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 16 =>
    have atPC : s.RIP = 0x4011b1 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011b1 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · exact (hold_rdx F4011a0P00.row4011b1 m sel atPC step (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011b1,GateEffectSite.ofModels,pushR64Effect,subR64Imm32Effect])).trans tag
  | 17 =>
    have atPC : s.RIP = 0x4011b4 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011b4 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · have holds := (F4011a0P00.row4011b4.step m sel atPC step).1
      refine ⟨(hold_rdx F4011a0P00.row4011b4 m sel atPC step (by exact of_decide_eq_true rfl)).trans tag,?_⟩
      change u.regValue .rax = 0x84
      have wrote : u.regValue .rax = ((s.regValue .rdx + 0xffffffffffffffff).setWidth 32).setWidth 64 := holds.writes
      rw [wrote,show s.regValue .rdx = 0x85 from tag]; rfl
  | 18 =>
    have atPC : s.RIP = 0x4011b7 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011b7 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · have holds := (F4011a0P00.row4011b7.step m sel atPC step).1
      constructor
      · exact (hold_rdx F4011a0P00.row4011b7 m sel atPC step (by exact of_decide_eq_true rfl)).trans tag.1
      · have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) 0x5).ZF := holds.flags.2.2.2.1
        have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).CF := holds.flags.1
        change condHolds 7 _ = true
        rw [condHolds_7,cf,zf,tag.2]; decide
  | 19 =>
    have atPC : s.RIP = 0x4011ba := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4011ba inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · obtain ⟨_,jump⟩ := branch (cc := 7) (disp := 0xed) inv sel atPC (by decide) (by decide) (by decide +kernel) step
      have cond : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true := tag.2
      rw [jump,cond]; rfl
    · exact (branch (cc := 7) (disp := 0xed) inv sel atPC (by decide) (by decide) (by decide +kernel) step).1.trans tag.1
  | 20 =>
    have atPC : s.RIP = 0x4012ad := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012ad inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · have holds := (F4011a0P00.row4012ad.step m sel atPC step).1
      constructor
      · exact (hold_rdx F4011a0P00.row4012ad m sel atPC step (by exact of_decide_eq_true rfl)).trans tag
      · have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) 0x82).ZF := holds.flags.2.2.2.1
        change condHolds 4 _ = false
        rw [condHolds_4,zf,show s.regValue .rdx = 0x85 from tag]; decide
  | 21 =>
    have atPC : s.RIP = 0x4012b3 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012b3 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · obtain ⟨_,jump⟩ := branch (cc := 4) (disp := 0x1926) inv sel atPC (by decide) (by decide) (by decide +kernel) step
      have cond : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := tag.2
      rw [jump,cond]; rfl
    · exact (branch (cc := 4) (disp := 0x1926) inv sel atPC (by decide) (by decide) (by decide +kernel) step).1.trans tag.1
  | 22 =>
    have atPC : s.RIP = 0x4012b9 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012b9 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · have holds := (F4011a0P00.row4012b9.step m sel atPC step).1
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) 0x85).ZF := holds.flags.2.2.2.1
      change condHolds 5 _ = false
      rw [condHolds_5,zf,show s.regValue .rdx = 0x85 from tag]; decide
  | 23 =>
    have atPC : s.RIP = 0x4012bf := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012bf inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · obtain ⟨_,jump⟩ := branch (cc := 5) (disp := 0x4518) inv sel atPC (by decide) (by decide) (by decide +kernel) step
      have cond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := tag
      rw [jump,cond]; rfl
    · trivial
  | 24 =>
    have atPC : s.RIP = 0x4012c5 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012c5 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 25 =>
    have atPC : s.RIP = 0x4012cf := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012cf inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 26 =>
    have atPC : s.RIP = 0x4012d9 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012d9 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 27 =>
    have atPC : s.RIP = 0x4012e0 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012e0 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 28 =>
    have atPC : s.RIP = 0x4012e7 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012e7 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 29 =>
    have atPC : s.RIP = 0x4012ee := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012ee inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 30 =>
    have atPC : s.RIP = 0x4012f5 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012f5 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 31 =>
    have atPC : s.RIP = 0x4012fd := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step4012fd inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 32 =>
    have atPC : s.RIP = 0x401302 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step401302 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 33 =>
    have atPC : s.RIP = 0x401308 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step401308 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 34 =>
    have atPC : s.RIP = 0x40130b := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step40130b inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | 35 =>
    have atPC : s.RIP = 0x401312 := pc
    obtain ⟨tables,_,flow⟩ := F4011a0P00.step401312 inv sel atPC step
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_,?_⟩
    · exact flow.1
    · trivial
  | n+36 => omega

end ProvableZdr.Gate.Proof
