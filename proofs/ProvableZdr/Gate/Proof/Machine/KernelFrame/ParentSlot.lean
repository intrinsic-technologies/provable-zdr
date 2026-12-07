import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- A visible parent keeps its full thread context across any accepted decision in
which it executes no instruction. This also applies on a task switch back to PID 1. -/
theorem peer_scrubContext {h w} {e : Edge} {ctx}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none) :
    Control.scrubContext e.after = Control.scrubContext e.before := by
  rcases e with ⟨s,d,u,es⟩
  change Engine.step P s d = .next u es at step
  rw [shown]
  cases d with
  | run i =>
    exact Coverage.peer_run_context inv mi (fun active => by
      change Control.selected s at active
      simp [parentInstruction,active.1,active.2] at idle) step shown
  | reply a => exact Receive.pid1VisibleKept_closed inv mi (.inl ⟨a,rfl⟩) step shown
  | resume t a => exact Receive.pid1VisibleKept_closed inv mi (.inr ⟨t,a,rfl⟩) step shown
  | schedule t => exact Receive.schedule_keeps_scrub inv mi step shown
  | network id ev => exact (Receive.scrubContext_network step).trans shown
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from accepted mi step).elim

private theorem saved_of_bytes {s u : KernelState} {f : CallFrame} (eq : ∀ a, Control.gateByte u a = Control.gateByte s a)
    (old : SlotSaved s f) : SlotSaved u f := fun i hi => (eq _).trans (old i hi)

/-- Scheduling and network delivery preserve every saved word at its actual address. At the
other decisions only bytes already readable at the source need to be considered. -/
theorem peer_slot_of_active_bytes {s u : KernelState} {d es} {f : CallFrame} (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (active : ( (∃ i, d = .run i) ∨ (∃ a, d = .reply a) ∨ (∃ t a, d = .resume t a)) →
      ∀ i < 8, let a := (f.slot + BitVec.ofNat 64 i).toNat
        ∀ b, Control.gateByte s a = some b → Control.gateByte u a = some b)
    (old : SlotSaved s f) : SlotSaved u f := by
  cases d with
  | schedule t => exact saved_of_bytes (schedule_gateByte mi step) old
  | network id ev => exact saved_of_bytes (network_gateByte step) old
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from accepted mi step).elim
  | run i => exact fun j hj => active (.inl ⟨i,rfl⟩) j hj _ (old j hj)
  | reply a => exact fun j hj => active (.inr (.inl ⟨a,rfl⟩)) j hj _ (old j hj)
  | resume t a => exact fun j hj => active (.inr (.inr ⟨t,a,rfl⟩)) j hj _ (old j hj)

/-- Every byte in the measured BSS survives a peer decision with a visible parent. -/
theorem peer_bss_byte {h w} {e : Edge} {ctx addr} (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (pk : PrefixData e.before.external) (noKvm : NoKvmDevice e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none)
    (inBss : Pid1BssAddress addr) : Control.gateByte e.after addr = Control.gateByte e.before addr := by
  rcases e with ⟨s,d,u,es⟩
  change Engine.step P s d = .next u es at step
  cases d with
  | schedule t => exact schedule_gateByte mi step addr
  | network id ev => exact network_gateByte step addr
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from accepted mi step).elim
  | run i =>
    exact peer_run_gateByte inv mi (fun active => by
      change Control.selected s at active
      simp [parentInstruction,active.1,active.2] at idle) step inBss
  | reply a =>
    exact BssStep.gateByte inv mi.peerPages (childHandlerBss_of_prefix pk noKvm mi (.inl ⟨a,rfl⟩) step shown) inBss
  | resume t a =>
    exact BssStep.gateByte inv mi.peerPages (childHandlerBss_of_prefix pk noKvm mi (.inr ⟨t,a,rfl⟩) step shown) inBss

end ProvableZdr.Gate.Proof.KernelFrame
