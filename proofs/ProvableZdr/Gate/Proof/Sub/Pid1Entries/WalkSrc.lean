import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore

/-! # PID 1's possible predecessors from the carried source facts -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Census

/-- A selected arrival from outside the source list returns to the live top frame. -/
theorem FileAt.into_genS (srcs tgts : List Nat)
    (sweep : All.allEntries.all (Pid1Entries.intoOk srcs tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨ ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation :=
  lands_from_or_returns srcs tgts sweep reached inv active step
    (src.extra.stack.toSS.switch.bound active) (Sub.Kept.PhaseLoops.ret_topS inv src active)
    selU target

/-- The call census restricts such a return to one of the two read calls. -/
theorem into_genS (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (callOk tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧ n < 0x4011a0)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation :=
  lands_from_or_read_return srcs tgts sweep calls (fun n mem => (bounds n mem).1) inv active step
    (src.extra.stack.toSS.switch.bound active) (Sub.Kept.PhaseLoops.ret_topS inv src active)
    selU target

/-- The same call classification for a target table inside a measured gate function. -/
theorem Wipe.into_cryptoS (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (callOk tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation :=
  lands_from_or_read_return srcs tgts sweep calls (fun n mem => (bounds n mem).1) inv active step
    (src.extra.stack.toSS.switch.bound active) (Sub.Kept.PhaseLoops.ret_topS inv src active)
    selU target

end ProvableZdr.Gate.Proof.Pid1Entries
