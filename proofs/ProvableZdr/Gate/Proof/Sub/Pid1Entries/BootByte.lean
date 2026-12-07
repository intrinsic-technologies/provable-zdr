import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSince
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendState
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.ScrubProgress
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotMain
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Contracts.Boot.RecordPrefix
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.BootEntry

/-! # `BootState` from `StateStep` (the boot row and `entry_back` are in `BootEntry.lean`) -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Sub.Kept
open Pid1Entries.Phase (ctxOf here_of)

/-- **The byte at the entry point.** Wherever PID 1 sits at `0x400000`, the state byte is 0. -/
theorem entry_byte (step : StateStep) {h s w} (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = 0x400000 →
      Control.gateByte s stateAddr = some 0 := by
  refine SourceFacts.carried (X := fun _ s => ∀ ctx, Control.scrubContext s = some ctx →
    ctx.RIP = 0x400000 → Control.gateByte s stateAddr = some 0) ?_ ?_ inv inv.sourceFacts
  · intro b s _ loaded _ _ _
    exact Boot.loaded_tag loaded
  · intro h s w d u es inv src old st ctx vis pc
    obtain ⟨ctx0, vis0, pc0⟩ := Sub.BootByte.entry_back inv src st vis pc
    have keep := step inv (parts_of_inv inv) (past_of_inv inv) st (fun _ _ sel => by
      have e := (Control.activeContext sel.1 sel.2).symm.trans vis0
      have r : s.RIP = 0x400000 := by cases Option.some.inj e; exact pc0
      rw [r]; decide)
    rw [keep]
    exact old ctx0 vis0 pc0

/-- **`BootState`** from `StateStep`. -/
theorem bootState_of (step : StateStep) : BootState := by
  intro h s w inv sel pc
  have onLive : ∃ p ∈ bootStateRow.live, onSpan h (ctxOf s) p :=
    ⟨⟨0x4009b5, 0x400b56, []⟩, by simp [bootStateRow],
      by show 0x4009b5 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400b56; rw [pc]; decide, List.nil_prefix⟩
  have since := Row.holds_of_regs bootStateRow bootStateRow_closed
    (fun _ m => by simp [bootStateRow] at m) rfl (fun _ m => by simp [bootStateRow] at m) inv
    (parts_of_inv inv) (past_of_inv inv) (ctxOf s) (here_of sel) onLive
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec0, sel0, anch, byte⟩ :=
    since_byte bootStateRow_off step parts_of_inv inv since
  rw [byte]
  have pc0 : e0.before.RIP = 0x400000 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp [bootStateRow] at mem
      subst mem
      change 0x400000 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400000 at hi
      have : e0.before.RIP.toNat = 0x400000 := by omega
      exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
    · simp [bootStateRow] at mem
  have st0 := anchor_step inv.reached eq dec0
  have keep := step inv0 (parts_of_inv inv0) (past_of_inv inv0) st0
    (fun _ _ _ => by rw [pc0]; decide)
  rw [keep]
  exact entry_byte step inv0 _ (Control.activeContext sel0.1 sel0.2) pc0

/-- **The tag byte at `0x400b56`** in the `bytesAt` form (`InitialRecordAt`'s `tag`). -/
theorem bootTag_of (step : StateStep) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400b56) :
    bytesAt s 0x5510e0 (octets [0]) :=
  Control.memory_byte (bootState_of step inv sel (BitVec.eq_of_toNat_eq pc))

end ProvableZdr.Gate.Proof.Pid1Entries.State
