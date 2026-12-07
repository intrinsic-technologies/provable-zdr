import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerInsn
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrMaxWalk

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup CryptoBridge Sub.Kept

/-- A single fixed store gives its value at the next visible state and frames
every byte outside its range across the intervening scheduler decisions. -/
theorem Insn.store {s t n} (row : Census.FastEffectSite) (op : Insn row.pc s t)
    (a : Nat) (v : BitVec n) (room : a + n / 8 < 2^64)
    (writes : ∀ i : StepInputs, (row.effect (attemptState s i.bits)).writes =
      [⟨(Operand.mem (BitVec.ofNat 64 a) : Operand n),v⟩]) :
    memLoad t.external (BitVec.ofNat 64 a) n = v ∧
      ∀ z, (z < a ∨ a + n/8 ≤ z) → Control.gateByte t z = Control.gateByte s z := by
  obtain ⟨h,w,i,u,es,iv,sel,pc,st,view⟩ := op
  obtain ⟨_,ef,frame,_⟩ := AttestEnc.fast_step_mem row iv.endpoint.refined.machine sel pc st
  have wr := ef.writes
  rw [writes] at wr frame
  refine ⟨(load_view view _ _).trans wr, fun z outside => (byte_view view z).trans ?_⟩
  exact Bstr.kept_store (a := a) (A := BitVec.ofNat 64 a) (v := v) (Nat.mod_eq_of_lt (by omega))
    (Nat.le_of_lt room) frame z outside

theorem Insn.machine {s t pc} (op : Insn pc s t) :
    ∃ h, Control.MachineControl h s ∧ Control.selected s := by
  obtain ⟨h,w,i,u,es,iv,sel,_⟩ := op
  exact ⟨h,iv.endpoint.refined.machine,sel⟩

theorem Insn.regs {s t} (row : Census.FastEffectSite) (op : Insn row.pc s t)
    (regs : List Syntax.Reg)
    (assigned : ∀ i : StepInputs, effectWithin regs (row.effect (attemptState s i.bits)) = true) :
    ∀ r ∉ regs, t.regValue r = s.regValue r := by
  obtain ⟨h,w,i,u,es,iv,sel,pc,st,view⟩ := op
  have ef := (row.step iv.endpoint.refined.machine sel pc st).1
  intro r off
  exact ((congrArg (fun x : KernelState => x.regValue r) view.cpu).trans rfl).trans
    (regValue_of_holds ef (assigned i) r off)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
