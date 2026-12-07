import ProvableZdr.Gate.Contracts.CallSetup.AgreementPath
import ProvableZdr.Gate.Contracts.Receive.LoadSym

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Receive

private def clearOp (j : Nat) : LoadOp :=
  .movM8Imm8 (.sib 4 none 0 (.d32 (BitVec.ofNat 32 (0x1e0+j)))) 0

private theorem listed : ∀ j : Fin 73, loadTable0[48+j.val]? = some ((peerClearPath.pc j.val).toNat, clearOp j.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Each of the 73 byte stores erases one byte of the decoder result. The ECDH
peer buffer is below all of them, and the saved branch result in BPL is untouched. -/
theorem peerClearStore (j : Fin 73) {h s i u es} (m : Control.MachineControl h s)
    (act : Control.selected s) (ip : s.RIP = peerClearPath.pc j.val)
    (step : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rbp = s.regValue .rbp ∧
    ∀ n < 65, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n) := by
  have small := List.mem_of_getElem? (listed j)
  have mem : ((peerClearPath.pc j.val).toNat, clearOp j.val) ∈ loadTable := by
    simp only [loadTable,List.mem_append,small,true_or]
  have stk : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (m.dispatcher.stack _ (Control.activeContext act.1 act.2) (.inl (by
      change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
      rw [ip]
      exact (by decide +kernel : ∀ n : Fin 73, 0x4011b1 ≤ (peerClearPath.pc n.val).toNat ∧
        (peerClearPath.pc n.val).toNat ≤ 0x4057e4) j)))
  let a : BitVec 64 := s.regValue .rsp + (BitVec.ofNat 32 (0x1e0+j.val)).signExtend 64
  have addr : a.toNat = 0x447bb0+j.val := by
    dsimp only [a]
    rw [stk]
    exact (by decide +kernel : ∀ n : Fin 73,
      ((0x4479d0 : BitVec 64) + (BitVec.ofNat 32 (0x1e0+n.val)).signExtend 64).toNat = 0x447bb0 + n.val) j
  have safe : (clearOp j.val).memPre (peerClearPath.pc j.val) s := by
    change 0x408000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x554728
    omega
  obtain ⟨_,_,tables,holds,ext⟩ := LoadOp.step m act (peerClearPath.pc j.val) (clearOp j.val) (loadTable_ok ((peerClearPath.pc j.val).toNat,clearOp j.val) mem) ip safe step
  have bp : u.regValue .rbp = s.regValue .rbp :=
    holds.agrees.agree (.reg 5) (by
      simp [clearOp,LoadOp.effect,movM8Imm8Effect,storeEffect,Effect.components,Write.component,Operand.component]) rfl
  refine ⟨tables,bp,fun n hn => ?_⟩
  have write : u.external = (applyWrites s [⟨(Operand.mem a : Operand 8), 0⟩]).external := ext
  exact gateByte_outside_single_mem m act write (by omega) (Or.inl (by omega))

end ProvableZdr.Gate.Proof.CallSetup
