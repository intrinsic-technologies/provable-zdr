import ProvableZdr.Gate.CryptoBridge.Walk.RegisterEffect
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- A straight-line sequence records which status flags the next row uses.
Rows may retain incoming flags or determine a different set of flags. -/
inductive Sequence {text} (table : BodyTable text) :
    Nat → BitVec 64 → (StatusFlag → Prop) → BitVec 64 → (StatusFlag → Prop) → Prop where
  | stop {pc live} : Sequence table 0 pc live pc live
  | cons {pc target finish before after last action len} (row : Registered table pc target action)
      (flags : action.supplies before after) (tail : Sequence table len target after finish last) :
      Sequence table (len+1) pc before finish last

/-- The prefix has paired every earlier instruction and reaches this row with
the indicated flags, allowing peers at any point in the sequence. -/
structure AtPC {text} (table : BodyTable text) (inside : Nat → Prop) (b : ReturnBoundary)
    (watch : BitVec 64 → Prop) (full small : RamState) (origin : KernelState) (tick : Nat)
    (pc : BitVec 64) (live : StatusFlag → Prop) : Prop where
  paired : PairedPrefix table inside b watch full small origin tick live
  rip : ∀ {r p k}, KeyReach table inside b watch full small origin tick r p k → r.RIP = pc

/-- A checked owned step with a known successor extends the entire prefix,
including peer decisions at the new instruction. -/
theorem AtPC.advance {text} {table : BodyTable text} {inside b watch initial small origin f g n m tick pc next before after}
    (src : KeyCursor b watch f g n m initial small origin)
    (start : AtPC table inside b watch initial small origin tick pc before)
    (step : ∀ {r p k}, KeyReach table inside b watch initial small origin tick r p k → ∀ i,
      ∃ t q u, KeyOwned table b watch inside r p k i t q u ∧ KeyReady after t q u ∧ t.RIP = next) :
    AtPC table inside b watch initial small origin (tick+1) next after := by
  have atNext {r p k} (here : KeyReach table inside b watch initial small origin (tick+1) r p k) : KeyReady after r p k ∧ r.RIP = next :=
    here.afterOne src (fun r p k => KeyReady after r p k ∧ r.RIP = next)
      (fun view old => ⟨old.1.peer view,old.2⟩) step
  refine ⟨⟨?_, fun here => (atNext here).1⟩, fun here => (atNext here).2⟩
  intro j r p k here bound i
  by_cases earlier : j < tick
  · exact start.paired.1 here earlier i
  obtain rfl : j = tick := by omega
  obtain ⟨t,q,u,owned,_⟩ := step here i
  exact ⟨t,q,u,owned⟩


section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

private abbrev inside (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

include key v rc ep call machine valid fp src in
theorem AtPC.step {tick pc next before after action}
    (start : AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc before) (row : Registered (keyBodyTable w key) pc next action) (flags : action.supplies before after) :
    AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+1) next after := by
  have step {r p k} (here : KeyReach (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (inside w e) r p k i t q u ∧
        KeyReady after t q u ∧ t.RIP = next := by
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,ready,ip,_⟩ := reached key v rc ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans (start.rip here)) (start.paired.2 here) flags i
    exact ⟨t,q,u,owned,ready,ip⟩
  exact start.advance src step

include key v rc ep call machine valid fp src in
theorem Sequence.run {len tick pc stop before after}
    (seq : Sequence (keyBodyTable w key) len pc before stop after)
    (start : AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc before) :
    AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+len) stop after := by
  induction seq generalizing tick with
  | stop => exact start
  | @cons pc target stop before next last action len row flags rest ih =>
    have endBlock := ih (start.step key v rc ep call machine valid fp src row flags)
    rwa [show tick+(len+1) = tick+1+len by omega]

end
end ProvableZdr.Gate.CryptoBridge.RegisterEffect
