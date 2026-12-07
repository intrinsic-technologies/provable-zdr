import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.MTruncate.Routed
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRouted
import ProvableZdr.Gate.Proof.Sub.MTruncate.ChildFlagSet
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinal
import ProvableZdr.Gate.Proof.Sub.Kept.ByteStep
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4History
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! The exports with every routed premise plugged in, from the source facts and
the output-spill word.

* `ChildSlotStep` and `ChildByteStep`: `childSlotStep_of_spill` and
  `childByteStep_of_spill` (on `Sub.Kept.Parts`, here through `parts_of_src`).
* `BootSlotClear` and `ForkArmed`: `SlotRouted`.
* `Pid1WaitBlockedKept` and `Pid1NoStaleWait`: the handler walks
  (`wait4_blocked_kept_of_handlers`, `wait4_history_of_handlers`), with the source facts as a
  premise rather than the main proof's `Invariant.sourceFacts`.

The `_of` forms take `facts : SourceFactsOfInv` and `spill : Sub.Kept.SlotCalls.OutputSpill`. They
use, through the store walks, the main proof's `Sub.Pid1Stack.cryptoOutputRegisters`
(used by `childByte_step` and `SlotLoose.*_stores_keep`). Every piece uses only the three
allowed axioms. The main-proof forms also plug in `Invariant.sourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser X86 X86Proofs

/-- The source facts as the slot invariant's source predicate. -/
abbrev SrcFacts : List Edge → KernelState → Prop := fun h s => SourceFacts h s

theorem childSlotStep_facts (slot : ChildSlotStep Sub.Kept.Parts) : ChildSlotStep SrcFacts :=
  fun inv src past step notW a addr =>
    slot inv (parts_of_src src) (fun split => parts_of_src (past split)) step notW a addr

/-- Only `.resume pid1` completes a blocked PID-1 call. -/
theorem pid1WaitBlockedKept_of (facts : SourceFactsOfInv) : Pid1WaitBlockedKept :=
  fun inv step found blocked _ other =>
    Extra.KernelStop.wait4_blocked_kept_of_handlers Extra.KernelStop.Wait4Handler.native_handlers
      inv (facts inv) step found blocked other

/-- PID 1 never waits on a stale PID. -/
theorem pid1NoStaleWait_of (facts : SourceFactsOfInv) : Pid1NoStaleWait :=
  fun inv t entry addr usage found =>
    (Extra.KernelStop.wait4_history_of_handlers Extra.KernelStop.Wait4Handler.native_handlers inv
      (facts inv)).2 t entry addr usage found

theorem facts_past (facts : SourceFactsOfInv) {h s w} (inv : Invariant installed h s w) :
    PastSrc SrcFacts h := by
  intro pre x tail split
  obtain ⟨c, inv'⟩ := Sub.Kept.inv_split inv split
  exact facts inv'

/-- **Export.** The outstanding child's process is present while no PID-1 `wait4` has failed. -/
theorem childPresentWired_of (facts : SourceFactsOfInv) (spill : Sub.Kept.SlotCalls.OutputSpill) :
    ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      ∀ tid : Tid, outstandingChild h = some tid →
      (∀ x ∈ h, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
        c.result = some n → 0 ≤ n) →
      (s.external.process? tid.toProcessId).isSome = true := by
  intro h s w inv tid out clean
  have slot : ChildSlotStep SrcFacts := childSlotStep_facts (Sub.Kept.SlotLoose.childSlotStep_of_spill spill)
  exact childPresentRouted (Src := SrcFacts) (fun src => src.machine) (fun src => src.extra.stop)
    (fun src => src.extra.transfers) (fun src => Pid1Prov.sourceFrameArchive src)
    (fun inv => InitSig.carried inv (facts inv)) slot (bootSlotClear_of facts)
    (forkArmed_of facts slot) (pid1WaitBlockedKept_of facts) (pid1NoStaleWait_of facts)
    inv (facts inv) (facts_past facts inv) tid out clean

/-- **`PauseSub.child_flag_set`**, with `childByteStep_of_spill`. -/
theorem childFlagSetWired_of (p : Pid1Entries.MainStackPremises) (facts : SourceFactsOfInv)
    (spill : Sub.Kept.SlotCalls.OutputSpill) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP = 0x4005f7 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true :=
  childFlagSet_of p (Sub.Kept.childByteStep_of_spill spill) (fun inv => parts_of_src (facts inv))

/-! ### Main-proof forms (`Invariant.sourceFacts`, `Pid1Entries.mainStackPremises`) -/

theorem childPresentWired (spill : Sub.Kept.SlotCalls.OutputSpill) :
    ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      ∀ tid : Tid, outstandingChild h = some tid →
      (∀ x ∈ h, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
        c.result = some n → 0 ≤ n) →
      (s.external.process? tid.toProcessId).isSome = true :=
  childPresentWired_of (fun inv => inv.sourceFacts) spill

theorem childFlagSetWired (spill : Sub.Kept.SlotCalls.OutputSpill) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP = 0x4005f7 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true :=
  childFlagSetWired_of Pid1Entries.mainStackPremises (fun inv => inv.sourceFacts) spill

end ProvableZdr.Gate.Proof.Sub.MTruncate
