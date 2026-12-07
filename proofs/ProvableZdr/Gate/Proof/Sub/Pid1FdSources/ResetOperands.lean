import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ResetStores

/-! # At a guarded clear, RDI still holds the dword from the same address -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordClose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open Sub.Kept CallSetup Census Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- Recover the paired load, including the address through a parked context.
The ledger at the reset is still the ledger from the load. -/
theorem at_reset (c : WordClose) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.reset) :
    c.AddressAt (c.address s) ∧
      ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
        SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP.toNat = c.load ∧
        c.address s = c.address e.before ∧ pid1FdLedger h = pid1FdLedger pre ∧
        s.regValue .rdi = (memLoad e.before.external (c.address s) 32).signExtend 64 := by
  obtain ⟨pre,e,tail,i,v,cut,prior,old,_,sel,loaded,ran,visible,same⟩ :=
    own_back (Q := [c.load]) inv src on (by rw [pc]; cases c <;> decide +kernel)
      (by rw [pc]; cases c <;> decide +kernel)
  have ip := List.mem_singleton.mp loaded
  obtain ⟨addr,operand⟩ := c.load_effect prior old sel ip ran
  have next : Control.selected e.after := by
    rcases pid1_run_row_or_syscall prior sel ran with row | ⟨_,_,_,_,issue⟩
    · exact ⟨row.current.trans sel.1,row.task ▸ sel.2⟩
    · have site := issue.site
      have bad : e.before.RIP ∉ syscallPCs := by
        have eq : e.before.RIP = BitVec.ofNat 64 c.load := by
          apply BitVec.eq_of_toNat_eq
          rw [ip]; cases c <;> decide
        rw [eq]; cases c <;> decide +kernel
      exact (bad site).elim
  have cap := Option.some.inj ((Control.activeContext next.1 next.2).symm.trans visible)
  have regs (r : X86.Syntax.Reg) : s.regValue r = e.after.regValue r :=
    congrArg (fun ctx : ThreadContext => ctx.get r) cap.symm
  have kept (r : X86.Syntax.Reg) (which : r = .rax ∨ r = .rbx) :
      s.regValue r = e.before.regValue r := (regs r).trans (reg_kept (pc := c.load)
        (by rcases which with rfl | rfl <;> cases c <;> decide +kernel) prior sel ip ran)
  have eq : c.address s = c.address e.before := by
    cases c <;> simp only [address,kept .rax (.inl rfl),kept .rbx (.inr rfl)]
  exact ⟨eq ▸ addr,pre,e,tail,v,cut,prior,old,sel,ip,eq,same,eq ▸ (regs .rdi).trans operand⟩

/-- Instruction footprints from the write census. -/
def kind : WordClose → WriteCensus.WriteKind
  | .requestLoop | .stopLoop | .overflowLoop => .regDisp 0 0 4
  | .stopFile => .const 0x5510dc 4
  | .weightsFile => .regDisp 3 0x10309c 4
  | .inputWrite => .regDisp 3 0x3044 4
  | .inputRead => .regDisp 3 0x3040 4
  | .outputWrite => .regDisp 3 0x304c 4
  | .markerWrite => .regDisp 3 0x3054 4

theorem clear_row (c : WordClose) : (BitVec.ofNat 64 c.reset,c.kind) ∈ descriptorClears := by
  cases c <;> decide

theorem mayWrite (c : WordClose) (s : KernelState) (a : Nat) :
    c.kind.MayWrite s a ↔ ∃ j < 4, a = (c.address s + BitVec.ofNat 64 j).toNat := by
  have zero : WriteCensus.gpr64 s 0 + 0 = s.regValue .rax := by
    change s.regValue .rax + 0 = s.regValue .rax
    simp
  cases c <;> simp only [kind,WriteCensus.WriteKind.MayWrite,address,zero] <;> rfl

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordClose
