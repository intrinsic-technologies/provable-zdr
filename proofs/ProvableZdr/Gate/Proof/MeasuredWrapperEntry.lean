import ProvableZdr.Gate.Contracts.CallSetup.WrapperEntryPush
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Wire.SiteControl

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup Contracts.Wire

private structure WrapperText (pc : Nat) : Prop where
  lo : 0x400000 < pc
  hi : pc < 0x407000
  previous : ∀ p ∈ (previousStart pc).toList, Qemu.image.byte (0x23000 + (p - 0x400000)) = 0xc3
  calls : ∀ p ∈ gateDirectSources pc, gateCallLength p = some 5
  single : pc ∉ ReleasePC.repeatString
  indirect : pc ∉ indirectTargets
  saved : savedContinuation pc = false
  crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ pc

set_option maxRecDepth 8192 in
private theorem wrapper_text (pc : Nat) (listed : pc ∈ [0x4000e0,0x400140,0x400160]) : WrapperText pc := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl <;> constructor <;> decide +kernel

/-- At a measured wrapper entry, a passive decision can only retain a
previously visible PC. A saved syscall completion cannot supply this PC. -/
private theorem wrapper_idle {h w} {e : Edge} {target : BitVec 64}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (idle : parentInstruction e = none) (saved : savedContinuation target.toNat = false)
    (arrived : parentAt e.after target) : parentAt e.before target := by
  apply Classical.byContradiction
  intro absent
  have old : SiteControl (fun _ pc => pc ≠ target) h e.before := by
    intro ctx held eq
    rcases (privconst% ProvableZdr.Gate.Contracts.Coverage.KernelFrame ProvableZdr.Gate.Proof.Coverage.Source.arrival)
      mi.pid1Ctx held with visible | stored
    · exact absent (eq ▸ visible)
    · rw [eq,saved] at stored
      contradiction
  have next := site_control_next inv mi old step (fun i run selected => by
    have recorded : parentInstruction e = some e.before.RIP := by
      simp [parentInstruction,run,selected.1,selected.2]
    rw [idle] at recorded
    contradiction)
  obtain ⟨ctx,found,eq⟩ := arrived
  rcases (privconst% ProvableZdr.Gate.Contracts.Coverage.KernelFrame ProvableZdr.Gate.Proof.Coverage.scrubContext_cases)
    found with live | parked
  · exact next _ (.inl live) eq
  · exact next _ (.inr (.inl parked)) eq

/-- Every new arrival at the ioctl, getrandom or write wrapper is a
five-byte direct CALL by the selected parent. -/
theorem measured_wrapper_entry_recorded (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {target : BitVec 64} (listed : target.toNat ∈ [0x4000e0,0x400140,0x400160])
    {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (arrived : parentAt e.after target)
    (changed : ¬ (parentInstruction e = none ∧ parentAt e.before target)) :
    parentInstruction e = some e.before.RIP ∧ gateCallLength e.before.RIP.toNat = some 5 := by
  have text := wrapper_text _ listed
  cases seen : parentInstruction e with
  | none => exact (changed ⟨seen,wrapper_idle inv (machine inv) step seen text.saved arrived⟩).elim
  | some pc =>
    obtain ⟨i,run,sel,ip⟩ := parentInstruction_source seen
    refine ⟨congrArg some ip.symm,?_⟩
    cases e with
    | mk s d u es =>
      change d = .run i at run
      subst d
      by_cases live : Control.LiveCrypto h s
      · rcases live_gate_arrival live step arrived (Nat.le_of_lt text.lo) text.hi with same | ⟨_,_,_,_,_,call⟩
        · rw [same.1] at seen
          contradiction
        · exact (text.crypto _ call.call rfl).elim
      have transfer := coverage inv step live (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq)
        text.lo text.hi arrived
      cases transfer with
      | idle quiet _ => rw [quiet] at seen; contradiction
      | next src _ _ adjacent falls => exact (falls (text.previous _ (by simp [adjacent]))).elim
      | direct low high branch => exact text.calls _ (relative_source_listed low high (Nat.le_of_lt text.lo) text.hi branch)
      | repeated site => exact (text.single site).elim
      | indirect site => exact (text.indirect site).elim
      | continuation word => exact Bool.noConfusion (word.symm.trans text.saved)

/-- Recover the actual stack push at all three measured wrapper boundaries. -/
theorem measured_wrapper_entry_push (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {target : BitVec 64} (listed : target.toNat ∈ [0x4000e0,0x400140,0x400160]) : WrapperEntryPush target :=
  WrapperEntryPush.of_recorded (measured_wrapper_entry_recorded coverage machine listed)

end ProvableZdr.Gate.Proof
