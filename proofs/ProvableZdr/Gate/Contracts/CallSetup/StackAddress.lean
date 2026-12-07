import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAssignment
import ProvableZdr.Gate.Contracts.Receive.LoadBlock

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86 CryptoBridge

/-- The temporary holding a frame address immediately after its LEA, including
all accepted interleavings before the next PID-1 instruction. -/
theorem stack_address_after_on {b : BlockSpan} (member : b ∈ callBlocks)
    (j : Nat) (bound : j+1 ≤ b.steps) (row : AssignmentRule) (off : Nat)
    (matchPC : (b.pc j).toNat = row.pc) (source : row.source = .stack off)
    (outside : ¬ ChildWindow (b.pc j).toNat) (away : b.pc (j+1) ≠ 0x400000)
    (phase : 0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = b.pc (j+1)) :
    s.regValue row.dest = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 off := by
  let p : InstructionPath := ⟨b.pc,j+1⟩
  let F (_ : Nat) (s : KernelState) := s.regValue row.dest = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 off
  have incoming {hist st v} (prior : PriorTransfers hist) (iv : Invariant installed hist st v) :
      ¬ ExceptionalIncoming hist p := by
    rintro ⟨q,e,t,c,cut,src,k,after,bad⟩
    apply prior.noExceptional iv (crypto_caller_protected member) (crypto_caller_single member)
    exact ⟨q,e,t,c,cut,src,⟨k.val,Nat.lt_of_lt_of_le k.isLt bound⟩,after,bad⟩
  have index (k : Fin p.steps) (le : j ≤ k.val) : k.val = j := by
    have upper : k.val < j+1 := k.isLt
    omega
  have reached := field_of_path_steps_when PriorTransfers (fun q => q.prefix) incoming j F
    (fun k le => by change ¬ ChildWindow (b.pc k.val).toNat ∧ b.pc (k.val+1) ≠ 0x400000
                    rw [index k le]; exact ⟨outside,away⟩)
    (fun view before => (Receive.register_view view _).trans before)
    (fun k le {h src w i dst es} _ prior active atRow _ step => by
      change src.RIP = b.pc k.val at atRow
      rw [index k le] at atRow
      obtain ⟨ext,regs⟩ := row.run prior.endpoint.refined.machine active ((congrArg BitVec.toNat atRow).trans matchPC) step
      have stack : src.regValue .rsp = (0x4479d0 : BitVec 64) := BitVec.toNat_inj.mp
        (prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
          (by change 0x4011b1 ≤ src.RIP.toNat ∧ src.RIP.toNat ≤ 0x4057e4; rw [atRow]; exact phase)))
      refine ⟨by unfold KernelTables; rw [ext],?_⟩
      simpa [F,source,RegisterSource.value,stack] using regs row.dest)
    transfers inv (k := j+1) (by omega) (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  exact reached.2
theorem stack_address_after {b : BlockSpan} (member : b ∈ callBlocks) (coverage : GateTransferCoverage)
    (j : Nat) (bound : j+1 ≤ b.steps) (row : AssignmentRule) (off : Nat)
    (matchPC : (b.pc j).toNat = row.pc) (source : row.source = .stack off)
    (outside : ¬ ChildWindow (b.pc j).toNat) (away : b.pc (j+1) ≠ 0x400000)
    (phase : 0x4011b1 ≤ (b.pc j).toNat ∧ (b.pc j).toNat ≤ 0x4057e4)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = b.pc (j+1)) :
    s.regValue row.dest = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 off :=
  stack_address_after_on member j bound row off matchPC source outside away phase (coverage.prior inv) inv sel pc
end ProvableZdr.Gate.Proof.CallSetup
