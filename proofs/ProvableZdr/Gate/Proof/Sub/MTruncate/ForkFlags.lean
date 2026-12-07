import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Supply

/-! # PID 1's flags in the fork window

PID 1's visible context in the fork window carries the parent's fork result. RAX is nonzero at
the wrapper's RET `0x400216` and at the CALL continuation `0x4037aa`. ZF is clear at the JS
`0x4037ad` (after the TEST) and at the JE `0x4037b3`. The reasons:
* a completed fork returns a negative value or a PID above 1 (`fork_return_state`), and only a
  reply completes it: the pending fork holds the CPU and is never blocked;
* a RET lands on `0x4037aa` only from the fork wrapper's RET, which keeps RAX (`wrapperFrame`);
* no other instruction enters the window (a census sweep).

So `parentForkFlags` holds, and it does not use its outstanding-child premise. Since ZF is clear at
the JE, PID 1 never shows the child arm `0x404444` (`parentSkipsChildArm`). -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine X86 X86Proofs
open CallSetup Census Census.Prov

/-- `FileAt.into_gen`, keeping the RET instruction at the source: a selected PID-1 instruction
that lands, selected, on one of `tgts` (none a crypto continuation) starts at one of
`srcs`, or it is a RET to the continuation of the top call frame. -/
theorem into_ret (p : Pid1Entries.MainStackPremises) (srcs tgts : List Nat)
    (sweep : All.allEntries.all (Pid1Entries.FileAt.intoOk srcs tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    (crypto : ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ∉ tgts)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation ∧ Pid1Phase.RetSuccessor s :=
  into_ret_at srcs tgts sweep reached crypto
    (fun inv' => switchBounds_of_coverage p.coverage p.visibleKept p.machine inv')
    (fun inv' => p.retAligned inv') (p.liveFrames inv) inv active step selU target

/-- A selected PID-1 instruction keeps `ForkShown`. -/
theorem forkShown_run (p : Pid1Entries.MainStackPremises) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (held : ForkShown h s) :
    ForkShown (h ++ [⟨s, .run i, u, es⟩]) u :=
  forkShown_run_at (fun inv' => switchBounds_of_coverage p.coverage p.visibleKept p.machine inv')
    (fun inv' => p.retAligned inv') (p.liveFrames inv) (machines_of_inv p.machine inv)
    inv active step held

/-- `ForkShown` at every reached state. -/
theorem forkShown_of (p : Pid1Entries.MainStackPremises) {h s w} (inv : Invariant installed h s w) :
    ForkShown h s := by
  refine (History.historyOfInvariant (A := ForkShown) (fun _ loaded => forkShown_boot loaded) ?_ inv).1
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact forkShown_run p source active step held
  · exact forkShown_other p.machine source step (fun i eq sel => own ⟨i, eq, sel⟩) held

/-- **`ParentForkFlags`** (`Sub/ChildAssembly/ChildArm.lean`), word for word, from the
main-stack premises. The outstanding-child premise is not used: ZF is clear at the JE whenever PID 1
executes it. -/
theorem parentForkFlags_of (p : Pid1Entries.MainStackPremises) :
    ∀ {h w} {e : Edge}, Invariant installed h e.before w → outstandingChild h = none →
      parentInstruction e = some (0x4037b3 : BitVec 64) →
      (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false := by
  intro h w e inv _ record
  obtain ⟨_, _, sel, ip⟩ := parentInstruction_source record
  exact (forkShown_of p inv _ (Control.activeContext sel.1 sel.2)).signed ip

/-- **`ParentSkipsChildArm`** (`Sub/ChildAssembly/PostForkNumbers.lean`), word for word,
from the main-stack premises: PID 1's visible context never shows the child arm `0x404444`. -/
theorem parentSkipsChildArm_of (p : Pid1Entries.MainStackPremises) :
    ∀ {h s w}, Invariant installed h s w → ¬ parentAt s 0x404444 := by
  rintro h s w inv ⟨ctx, vis, ip⟩
  exact (forkShown_of p inv ctx vis).arm ip

/-- `parentForkFlags_of` with the main proof's main-stack premises (`Pid1Entries.mainStackPremises`). -/
theorem parentForkFlags : ∀ {h w} {e : Edge}, Invariant installed h e.before w → outstandingChild h = none →
    parentInstruction e = some (0x4037b3 : BitVec 64) →
    (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false :=
  parentForkFlags_of Pid1Entries.mainStackPremises

/-- `parentSkipsChildArm_of` with the main proof's main-stack premises. -/
theorem parentSkipsChildArm : ∀ {h s w}, Invariant installed h s w → ¬ parentAt s 0x404444 :=
  parentSkipsChildArm_of Pid1Entries.mainStackPremises

end ProvableZdr.Gate.Proof.Sub.MTruncate
