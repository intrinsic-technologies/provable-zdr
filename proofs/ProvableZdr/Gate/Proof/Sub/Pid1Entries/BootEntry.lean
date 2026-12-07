import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSince
import ProvableZdr.Gate.Proof.ScrubProgress
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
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
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # `BootState`: the state byte is 0 at the ACTIVE store `0x400b56`

* **At the entry point.** Wherever PID 1 sits at `0x400000` the byte `0x5510e0` is 0
  (`entry_byte`). The proof is `SourceFacts.carried`: the boot state has the ELF's BSS byte 0
  (`Boot.loaded_tag`). For an edge whose target has PID 1 at `0x400000`, its source has PID 1
  there too, since PID 1 cannot arrive at `0x400000` (`entry_back`; a copy of the `back` step of
  `MTruncate.entry_quiet`). A PID-1 run at `0x400000` is not a writer, so
  `StateStep` keeps the byte.
* **From the entry to `0x400b56`.** `bootStateRow` is `MTruncate.bootRow` (`SlotRows.lean`) with
  its main span carried from `0x400b4b` to `0x400b56`; `0x400b56`'s only predecessor is
  `0x400b4b`. None of its live spans holds a writer (`WritersOff`), so `since_byte` gives the byte
  after the last anchor step at `0x400000`. That step is not a writer either.

`bootStateS`, `entry_byteS` (here) and `bootState_of step`, `bootTag_of step` (`BootByte.lean`) (the `bytesAt` form, for the
`InitialRecordAt` `tag`) take `StateStep` (`stateStep_of_spill_all`). -/

namespace ProvableZdr.Gate.Proof.Sub.BootByte
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86 X86Proofs CallSetup Census
  Census.Prov

/-- Copy of the private `MTruncate.arrival_any` (`SlotRouted.lean`):
`Census.selectedRunTransfer_local` without its bounds on the target, which its proof does not
use, for the closed `RetTransfer` and `Pid1VisibleKept`. -/
private theorem arrival_any {h : List Edge} {w : Cursor} {e : Edge} {target : BitVec 64}
    {i : StepInputs} (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (machine : ∀ x ∈ h, MachineInv x.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (past : PriorTransfers h) (decision : e.decision = .run i) (selected : Control.selected e.before)
    (live : ¬ Control.LiveCrypto h e.before) (arrived : parentAt e.after target) :
    GateArrival e target := by
  have ran := step
  rw [decision] at ran
  have instruction : parentInstruction e = some e.before.RIP := by
    have current := selected.1
    have user := selected.2
    simp [parentInstruction, decision, current, user]
  rcases inv.endpoint.refined.machine.control selected with gate | crypto
  · have hreached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, _, hspecFn⟩ := Census.All.stepSpec_of_reached hreached
    have hspec := hspecFn inv selected rfl ran
    cases kind with
    | sys =>
      obtain ⟨task, entry, lookup, phase, _, _, _⟩ := hspec
      obtain ⟨ctx, found, _⟩ := arrived
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at found
    | ord se np =>
      have row := hspec.1
      have after : Control.selected e.after :=
        ⟨row.current.trans selected.1, by rw [row.task]; exact selected.2⟩
      obtain ⟨ctx, found, pc⟩ := arrived
      cases Option.some.inj ((Control.activeContext after.1 after.2).symm.trans found)
      change e.after.RIP = target at pc
      have hnp := hspec.2.2
      cases np with
      | fall next =>
        obtain ⟨hrip, hadj, hfalls⟩ := hnp
        exact .next e.before.RIP instruction ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
          (by rw [← pc, hrip]; exact hadj) hfalls
      | branch tgt fallOpt =>
        obtain ⟨hlo, hhi, hrel, hfalls, hdest⟩ := hnp
        rcases hdest with ht | ⟨f, _, hf, hadj⟩
        · exact .direct hlo hhi (by rw [← pc, ht]; exact hrel)
        · exact .next e.before.RIP instruction ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
            (by rw [← pc, hf]; exact hadj) hfalls
      | callDirect tgt =>
        obtain ⟨hrip, hlo, hhi, hrel⟩ := hnp
        exact .direct hlo hhi (by rw [← pc, hrip]; exact hrel)
      | callIndirect tgt =>
        obtain ⟨hrip, hind⟩ := hnp
        exact .indirect (by rw [← pc, hrip]; exact hind)
      | rep fallNext =>
        obtain ⟨hrep, hadj, hfalls, hdest⟩ := hnp
        rcases hdest with hsame | hf
        · exact .repeated (by rw [← pc, hsame]; exact hrep)
        · exact .next e.before.RIP instruction ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
            (by rw [← pc, hf]; exact hadj) hfalls
      | switch j =>
        obtain ⟨hrip, hbound⟩ := hnp
        have hlt := Census.switch_bound_of_prior_local Receive.pid1VisibleKept_closed machine past inv
          selected j hrip
        exact .indirect (by rw [← pc]; exact (hbound hlt).2)
      | ret =>
        exact Coverage.retTransfer_of_machineStack inv mi step decision selected hnp.1 ⟨_, found, pc⟩
  · exact (live crypto).elim

/-- Copy of `MTruncate.crypto_ret_entry`: a crypto CALL never returns to the entry point. -/
theorem crypto_ret_entry {a b r : Nat} (mem : (a, b, r) ∈ ReleasePC.cryptoCalls) (hr : r = 0x400000) :
    False := by
  have all : ∀ t ∈ ReleasePC.cryptoCalls, t.2.2 ≠ 0x400000 := by decide +kernel
  exact all _ mem hr

/-- PID 1 cannot arrive at its entry point: if it is visible at `0x400000` after an edge, it was
visible there before it (the `back` step of `MTruncate.entry_quiet`, copied). -/
theorem entry_back {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) {ctx : ThreadContext}
    (vis : Control.scrubContext u = some ctx) (pc : ctx.RIP = 0x400000) :
    ∃ ctx0, Control.scrubContext s = some ctx0 ∧ ctx0.RIP = 0x400000 := by
  have mi := src.machine
  cases hpi : parentInstruction ⟨s, d, u, es⟩ with
  | none =>
    cases hb : Control.scrubContext s with
    | some ctx0 =>
      have kept := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv mi step hpi hb
      rw [vis] at kept
      cases Option.some.inj kept
      exact ⟨ctx, rfl, pc⟩
    | none =>
      obtain ⟨q, mem, eq⟩ := hiddenContextInstall (e := ⟨s, d, u, es⟩) inv mi step hb vis
      have far : syscallPCs.all (fun q => BitVec.add q 2 != 0x400000) = true := by
        decide +kernel
      have miss := List.all_eq_true.mp far q mem
      rw [eq.symm.trans pc] at miss
      simp at miss
  | some q =>
    exfalso
    obtain ⟨i, dec, sel, _⟩ := parentInstruction_source hpi
    have arrived : parentAt u 0x400000 := ⟨ctx, vis, pc⟩
    by_cases live : Control.LiveCrypto h s
    · rcases live_gate_arrival live step arrived (by decide) (by decide) with
        ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
      · rw [hpi] at quiet; cases quiet
      · exact crypto_ret_entry call.call rfl
    · have arr := arrival_any (e := ⟨s, d, u, es⟩) inv mi src.prefixMachine step
        src.extra.transfers dec sel live arrived
      have start : CallSetup.previousStart 0x400000 = none := by decide +kernel
      have direct : CallSetup.gateDirectSources 0x400000 = [] := by decide +kernel
      cases arr with
      | idle quiet _ => rw [hpi] at quiet; cases quiet
      | next src _ _ adj _ =>
        rw [show (0x400000 : BitVec 64).toNat = 0x400000 from rfl, start] at adj
        cases adj
      | direct lo hi enc =>
        have listed := relative_source_listed lo hi (by decide) (by decide) enc
        rw [show (0x400000 : BitVec 64).toNat = 0x400000 from rfl, direct] at listed
        cases listed
      | repeated site => exact absurd site (by decide +kernel)
      | indirect linked => exact absurd linked (by decide +kernel)
      | continuation saved => exact absurd saved (by decide +kernel)

end ProvableZdr.Gate.Proof.Sub.BootByte

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Sub.Kept

/-- `MTruncate.bootRow` (`SlotRows.lean`; copied) with its main span carried
from `0x400b4b` to the ACTIVE store `0x400b56`. -/
def bootStateRow : Row where
  anchors := [⟨0x400000, 0x400000, []⟩]
  live := [
    ⟨0x400003, 0x40000a, []⟩,
    ⟨0x400980, 0x4009a4, []⟩,
    ⟨0x4009b5, 0x400b56, []⟩,
    ⟨0x400370, 0x400388, [0x400990]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4009e9]⟩,
    ⟨0x4000c0, 0x4000d0, [0x400a4b]⟩,
    ⟨0x400220, 0x400234, [0x400a6c]⟩,
    ⟨0x4002e0, 0x400308, [0x400a7a]⟩,
    ⟨0x400390, 0x4003a8, [0x400a88]⟩,
    ⟨0x400510, 0x40055b, [0x400aa7]⟩,
    ⟨0x400560, 0x4005e5, [0x400ab7]⟩,
    ⟨0x400510, 0x40055b, [0x400ac9]⟩,
    ⟨0x4001c0, 0x4001dc, [0x400518, 0x400aa7]⟩,
    ⟨0x4001c0, 0x4001dc, [0x400518, 0x400ac9]⟩,
    ⟨0x4001e0, 0x4001f5, [0x400542, 0x400aa7]⟩,
    ⟨0x4001e0, 0x4001f5, [0x400542, 0x400ac9]⟩,
    ⟨0x400160, 0x400170, [0x40057f, 0x400ab7]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4005ab, 0x400ab7]⟩,
    ⟨0x400220, 0x400234, [0x4005cb, 0x400ab7]⟩
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootStateRow_closed : bootStateRow.closed = true := by kept_closed bootStateRow

theorem bootStateRow_off : WritersOff bootStateRow = true := by decide


/-- `entry_byte` at a state with source facts. -/
theorem entry_byteS (step : StateStepS) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) :
    ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = 0x400000 →
      Control.gateByte s stateAddr = some 0 := by
  refine SourceFacts.carried (X := fun _ s => ∀ ctx, Control.scrubContext s = some ctx →
    ctx.RIP = 0x400000 → Control.gateByte s stateAddr = some 0) ?_ ?_ inv src
  · intro b s _ loaded _ _ _
    exact Boot.loaded_tag loaded
  · intro h s w d u es inv src old st ctx vis pc
    obtain ⟨ctx0, vis0, pc0⟩ := Sub.BootByte.entry_back inv src st vis pc
    have keep := step inv src st (fun _ _ sel => by
      have e := (Control.activeContext sel.1 sel.2).symm.trans vis0
      have r : s.RIP = 0x400000 := by cases Option.some.inj e; exact pc0
      rw [r]; decide)
    rw [keep]
    exact old ctx0 vis0 pc0

/-- `BootState` at a state with source facts. -/
theorem bootStateS (step : StateStepS) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = 0x400b56) :
    Control.gateByte s stateAddr = some 0 := by
  have onLive : ∃ p ∈ bootStateRow.live, onSpan h (PhaseSrc.ctxOf s) p :=
    ⟨⟨0x4009b5, 0x400b56, []⟩, by simp [bootStateRow],
      by show 0x4009b5 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400b56; rw [pc]; decide, List.nil_prefix⟩
  have since := Row.holds_regs_src bootStateRow bootStateRow_closed
    (fun _ m => by simp [bootStateRow] at m) rfl (fun _ m => by simp [bootStateRow] at m) inv
    src (PhaseSrc.ctxOf s) (PhaseSrc.here_of sel) onLive
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec0, sel0, anch, byte⟩ :=
    since_byteS bootStateRow_off step inv src since
  rw [byte]
  have src0 : SourceFacts h0 e0.before := src_prefix src eq
  have pc0 : e0.before.RIP = 0x400000 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp [bootStateRow] at mem
      subst mem
      change 0x400000 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400000 at hi
      have : e0.before.RIP.toNat = 0x400000 := by omega
      exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
    · simp [bootStateRow] at mem
  have st0 : Engine.step P e0.before e0.decision = .next e0.after e0.events :=
    Cleanup.reached_member_step inv.reached (by rw [eq]; simp)
  have keep := step inv0 src0 st0 (fun _ _ _ => by rw [pc0]; decide)
  rw [keep]
  exact entry_byteS step inv0 src0 _ (Control.activeContext sel0.1 sel0.2) pc0

end ProvableZdr.Gate.Proof.Pid1Entries.State
