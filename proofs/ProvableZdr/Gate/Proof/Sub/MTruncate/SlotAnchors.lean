import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotMain
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

/-! # Child-slot anchors from the source record

The boot row traces the clear back to process entry. The fork row traces the
active flag back to its store and carries it forward with the child-slot
step. Earlier machine and transfer facts are projected from the current
source record's archive.
-/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86 X86Proofs CallSetup Census
  Census.Prov

/-! ### Tools -/

/-- A context at `pc` is in no span of `L` whose intervals all miss `pc`. -/
theorem SlotAnchors.off_rows {L : List Sub.Kept.Span} {pc : Nat}
    (miss : (L.all fun p => !(decide (p.lo ≤ pc ∧ pc ≤ p.hi))) = true)
    {h : List Edge} {ctx : ThreadContext} (rip : ctx.RIP.toNat = pc) :
    ¬ ∃ p ∈ L, Sub.Kept.onSpan h ctx p := by
  rintro ⟨p, mem, lo, hi, _⟩
  have := List.all_eq_true.mp miss p mem
  rw [rip] at lo hi
  simp [lo, hi] at this

/-- No PID-1 fork record: no child is outstanding. -/
theorem SlotAnchors.outstanding_none {h : List Edge}
    (quiet : ∀ x ∈ h, ∀ c, x.call = some c → c.tid = pid1 → c.nr ≠ 57) :
    outstandingChild h = none := by
  suffices ∀ n (h : List Edge), h.length = n →
      (∀ x ∈ h, ∀ c, x.call = some c → c.tid = pid1 → c.nr ≠ 57) → outstandingChild h = none from
    this _ h rfl quiet
  intro n
  induction n with
  | zero =>
    intro h len _
    cases h with
    | nil => rfl
    | cons => simp at len
  | succ n ih =>
    intro h len quiet
    obtain ⟨pre, e, rfl, len'⟩ := snoc_of_length len
    rw [outstandingChild_snoc, ih pre len' (fun x m => quiet x (List.mem_append_left _ m))]
    have qe := quiet e (List.mem_append_right _ (List.mem_singleton_self e))
    cases hc : e.call with
    | none => simp [childAfter, hc]
    | some c =>
      by_cases who : c.tid = pid1
      · have n := qe c hc who
        simp only [childAfter, hc, who, ne_eq, not_true_eq_false, ↓reduceIte]
        split <;> (try rfl) <;> (exfalso; apply n; assumption)
      · simp [childAfter, hc, who]

/-- `Census.selectedRunTransfer_local` without its bounds on the target, which its proof does not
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

/-- A crypto CALL never returns to the entry point. -/
theorem SlotAnchors.crypto_ret_entry {a b r : Nat} (mem : (a, b, r) ∈ ReleasePC.cryptoCalls) (hr : r = 0x400000) :
    False := by
  have all : ∀ t ∈ ReleasePC.cryptoCalls, t.2.2 ≠ 0x400000 := by decide +kernel
  exact all _ mem hr

/-- PID 1 visible at its entry point: no PID-1 call record before. PID 1 cannot arrive at
`0x400000`: no instruction, crypto return or syscall return leads there, and a step of another
kind keeps PID 1's visible context. -/
theorem entry_quiet_at {h : List Edge} {s w}
    (inv : Invariant installed h s w) (record : SourceFacts h s)
    {ctx : ThreadContext} (vis : Control.scrubContext s = some ctx) (pc : ctx.RIP = 0x400000) :
    ∀ x ∈ h, ∀ c, x.call = some c → c.tid ≠ pid1 := by
  suffices ∀ n (h : List Edge) s w, h.length = n → Invariant installed h s w → SourceFacts h s →
      ∀ ctx : ThreadContext, Control.scrubContext s = some ctx → ctx.RIP = 0x400000 →
      ∀ x ∈ h, ∀ c, x.call = some c → c.tid ≠ pid1 from
    this _ h s w rfl inv record ctx vis pc
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ _ _ _ x mem
    cases h with
    | nil => simp at mem
    | cons => simp at len
  | succ n ih =>
    intro h s w len inv record ctx vis pc
    obtain ⟨pre, e, rfl, len'⟩ := snoc_of_length len
    obtain ⟨sb, d, sa, es⟩ := e
    obtain ⟨_, last⟩ := Cleanup.reached_last_source inv.reached
    change s = sa at last
    subst last
    obtain ⟨c0, inv0⟩ := Receive.inv_step_source inv (front := pre) (e := ⟨sb, d, s, es⟩) (back := []) rfl
    have step := Cleanup.reached_member_step inv.reached (e := ⟨sb, d, s, es⟩)
      (List.mem_append_right _ (List.mem_singleton_self _))
    change Engine.step P sb d = .next s es at step
    change Invariant installed pre sb c0 at inv0
    have record0 := Sub.Kept.src_prefix record (pre := pre) (e := ⟨sb, d, s, es⟩) (tail := []) rfl
    have mi := record0.machine
    have back : ∃ ctx0, Control.scrubContext sb = some ctx0 ∧ ctx0.RIP = 0x400000 := by
      cases hpi : parentInstruction ⟨sb, d, s, es⟩ with
      | none =>
        cases hb : Control.scrubContext sb with
        | some ctx0 =>
          have kept := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv0 mi step hpi hb
          rw [vis] at kept
          cases Option.some.inj kept
          exact ⟨ctx, rfl, pc⟩
        | none =>
          obtain ⟨q, mem, eq⟩ := hiddenContextInstall (e := ⟨sb, d, s, es⟩) inv0 mi step hb vis
          have far : syscallPCs.all (fun q => BitVec.add q 2 != 0x400000) = true := by
            decide +kernel
          have miss := List.all_eq_true.mp far q mem
          rw [eq.symm.trans pc] at miss
          simp at miss
      | some q =>
        exfalso
        obtain ⟨i, dec, sel, _⟩ := parentInstruction_source hpi
        have arrived : parentAt s 0x400000 := ⟨ctx, vis, pc⟩
        by_cases live : Control.LiveCrypto pre sb
        · rcases live_gate_arrival live step arrived (by decide) (by decide) with
            ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
          · rw [hpi] at quiet; cases quiet
          · exact SlotAnchors.crypto_ret_entry call.call rfl
        · have arr := arrival_any (e := ⟨sb, d, s, es⟩) inv0 mi record0.prefixMachine step
            record0.extra.transfers dec sel live arrived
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
    obtain ⟨ctx0, vis0, pc0⟩ := back
    intro x mem c call who
    rcases List.mem_append.mp mem with old | now
    · exact ih pre sb c0 len' inv0 record0 ctx0 vis0 pc0 x old c call who
    · rw [List.mem_singleton] at now
      subst now
      obtain ⟨task, entry, found, carry, _⟩ := pid1_record_entry call who
      exact scrub_not_carries vis0 found carry

/-! ### `BootSlotClear` -/

/-- **`BootSlotClear`**, for every source predicate, from the invariant and its source facts. -/
theorem bootSlotClear_at {h s w} (inv : Invariant installed h s w) (record : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400b4b) : outstandingChild h = none := by
  have vis := Control.activeContext sel.1 sel.2
  have holds := Sub.Kept.Row.holds_of_regs bootRow bootRow_closed
    (fun _ m => by simp [bootRow] at m) rfl (fun _ m => by simp [bootRow] at m) inv
    (Sub.Kept.parts_of_src record) (Sub.Kept.past_of_src record)
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec0, sel0, anch, _, _, stay, _⟩ :=
    holds _ (Or.inl vis) ⟨⟨0x4009b5, 0x400b4b, []⟩, by simp [bootRow],
      by show 0x4009b5 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400b4b; rw [pc]; decide, List.nil_prefix⟩
  have pc0 : e0.before.RIP = 0x400000 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp [bootRow] at mem
      subst mem
      change 0x400000 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400000 at hi
      have : e0.before.RIP.toNat = 0x400000 := by omega
      exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
    · simp [bootRow] at mem
  have vis0 := Control.activeContext sel0.1 sel0.2
  rw [eq]
  apply SlotAnchors.outstanding_none
  intro x mem c call who n57
  rcases List.mem_append.mp mem with old | later
  · exact entry_quiet_at inv0 (Sub.Kept.src_prefix record eq) vis0 pc0 x old c call who
  rcases List.mem_cons.mp later with first | inRest
  · subst first
    rw [call_none_of_run dec0] at call
    cases call
  obtain ⟨pre, post, split⟩ := List.append_of_mem inRest
  obtain ⟨task, entry, found, carry, nr, _, _⟩ := pid1_record_entry call who
  have mi := record.prefixMachine x (by rw [eq, split]; simp)
  obtain ⟨q, _, ret, row, _⟩ := entry_row mi found carry
  rw [← nr, n57] at row
  have q57 := fork_row row
  have qq : q = 0x400214 := BitVec.eq_of_toNat_eq (by rw [q57]; rfl)
  subst qq
  have rip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400214 := by
    show (BitVec.sub entry.returnPoint.rip 2).toNat = 0x400214
    rw [ret]; decide
  exact SlotAnchors.off_rows (L := bootRow.live ++ bootRow.anchors) (by decide +kernel) rip
    (stay pre x post split _ (Or.inr ⟨task, entry, found, carry, rfl⟩) (by rw [rip]; decide +kernel))

/-! ### `ForkArmed` -/

/-- The child-slot writers are measured gate instructions. -/
theorem SlotAnchors.writers_reached : ∀ pc ∈ childSlotWriterPCs, ReleasePC.reached pc.toNat = true := by
  have all : childSlotWriterPCs.all (fun pc => ReleasePC.reached pc.toNat) = true := by
    decide +kernel
  exact fun pc mem => List.all_eq_true.mp all pc mem

/-- PID 1's own store at a live position of `armWriters` keeps `ACTIVE`. -/
theorem writer_keeps_at {h s w i u es} (inv : Invariant installed h s w) (record : SourceFacts h s)
    (sel : Control.selected s)
    {p : Sub.Kept.Span} (mem : p ∈ armWriters.live) (lo : p.lo = s.RIP.toNat)
    (hi : p.hi = s.RIP.toNat) (nil : p.chain = []) (reach : ReleasePC.reached s.RIP.toNat = true)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.gateByte u 0x44e001 = Control.gateByte s 0x44e001 :=
  Sub.Kept.own_bytes armWriters_closed (fun _ m => by simp [armWriters] at m) inv
    (Sub.Kept.parts_of_src record) (Sub.Kept.past_of_src record) sel reach mem
    ⟨by show p.lo ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ p.hi; omega,
      by rw [nil]; exact List.nil_prefix⟩
    step 0x44e001 ⟨(0x44e001, 0x44e002), by simp [armWriters], by decide, by decide⟩

/-- **`ForkArmed`**, from the source facts and the child-slot step premise. -/
theorem forkArmed_at {Src : List Edge → KernelState → Prop} (slot : ChildSlotStep Src)
    {h s w} (inv : Invariant installed h s w) (record : SourceFacts h s) (past : PastSrc Src h)
    (sel : Control.selected s) (pc : s.RIP = 0x400214) : Control.gateByte s 0x44e001 = some 1 := by
  have vis := Control.activeContext sel.1 sel.2
  have holds := Sub.Kept.Row.holds_of_regs armPath armPath_closed
    (fun _ m => by simp [armPath] at m) rfl (fun _ m => by simp [armPath] at m) inv
    (Sub.Kept.parts_of_src record) (Sub.Kept.past_of_src record)
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec0, sel0, anch, _, _, stay, fresh⟩ :=
    holds _ (Or.inl vis) ⟨⟨0x400200, 0x400216, []⟩, by simp [armPath],
      by show 0x400200 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400216; rw [pc]; decide, List.nil_prefix⟩
  have pc0 : e0.before.RIP = 0x400b56 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp [armPath] at mem
      subst mem
      change 0x400b56 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400b56 at hi
      have : e0.before.RIP.toNat = 0x400b56 := by omega
      exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
    · simp [armPath] at mem
  have step0 : Engine.step P e0.before (.run i) = .next e0.after e0.events := by
    have := Cleanup.reached_member_step inv.reached (e := e0) (by rw [eq]; simp)
    rwa [dec0] at this
  obtain ⟨c1, inv1⟩ := Cleanup.archived_edge_successor (pre := h0) (e := e0) (tail := rest) (eq ▸ inv)
  -- `ACTIVE := 1` at the anchor step
  have one : Control.gateByte e0.after 0x44e001 = some 1 := by
    have m := inv0.endpoint.refined.machine
    obtain ⟨row, _, _, _⟩ := Census.F400980P0.step400b56 inv0 sel0 pc0 step0
    have on' : Control.selected e0.after := ⟨row.current.trans sel0.1, row.task ▸ sel0.2⟩
    have wr : memLoad e0.after.external 0x44e001 8 = 1 :=
      (Census.F400980P0.row400b56.step m sel0 pc0 step0).1.writes
    have byte := Receive.weights_bss_word_byte inv1.endpoint.refined.machine on' 0x44e001
      (1 : BitVec 8) wr 0 (by decide) (by decide) (by decide)
    have byte' : Control.gateByte e0.after 0x44e001 = some (storedByte (1 : BitVec 8) 0) := byte
    rw [byte']
    rfl
  -- every later edge keeps it
  have keep : ∀ x ∈ rest,
      Control.gateByte x.after 0x44e001 = Control.gateByte x.before 0x44e001 := by
    intro x mem
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    have cut : h = (h0 ++ e0 :: pre) ++ x :: post := by rw [eq, split]; simp
    obtain ⟨cx, invx⟩ := Receive.inv_step_source inv cut
    have stepx := Cleanup.reached_member_step inv.reached (e := x) (by rw [cut]; simp)
    by_cases own : ∃ j, x.decision = .run j ∧ Control.selected x.before ∧
        x.before.RIP ∈ childSlotWriterPCs
    · obtain ⟨j, dj, selx, wpc⟩ := own
      rw [dj] at stepx
      have visx := Control.activeContext selx.1 selx.2
      have reachx := SlotAnchors.writers_reached _ wpc
      have onx := stay pre x post split _ (Or.inl visx) reachx
      have notAnch := fresh pre x post j split dj selx
      have off : ∀ q : Nat, ((armPath.live ++ armPath.anchors).all
          fun p => !(decide (p.lo ≤ q ∧ q ≤ p.hi))) = true → x.before.RIP.toNat = q → False :=
        fun q miss rip => SlotAnchors.off_rows miss rip onx
      simp only [childSlotWriterPCs, List.mem_cons, List.mem_nil_iff, or_false] at wpc
      rcases wpc with r | r | r | r | r | r | r | r
      · exact (off 0x4000a7 (by decide +kernel) (by rw [r]; rfl)).elim
      · exact writer_keeps_at invx (Sub.Kept.src_prefix record cut) selx (p := ⟨0x40042e, 0x40042e, []⟩) (by simp [armWriters])
          (by rw [r]; rfl) (by rw [r]; rfl) rfl reachx stepx
      · exact (off 0x400628 (by decide +kernel) (by rw [r]; rfl)).elim
      · exact (off 0x400b4b (by decide +kernel) (by rw [r]; rfl)).elim
      · exact (notAnch (.inl ⟨reachx, ⟨0x400b56, 0x400b56, []⟩, by simp [armPath],
          by show 0x400b56 ≤ x.before.RIP.toNat; rw [r]; decide,
          by show x.before.RIP.toNat ≤ 0x400b56; rw [r]; decide, List.nil_prefix⟩)).elim
      · exact writer_keeps_at invx (Sub.Kept.src_prefix record cut) selx (p := ⟨0x4037bc, 0x4037bc, []⟩) (by simp [armWriters])
          (by rw [r]; rfl) (by rw [r]; rfl) rfl reachx stepx
      · exact writer_keeps_at invx (Sub.Kept.src_prefix record cut) selx (p := ⟨0x403874, 0x403874, []⟩) (by simp [armWriters])
          (by rw [r]; rfl) (by rw [r]; rfl) rfl reachx stepx
      · exact writer_keeps_at invx (Sub.Kept.src_prefix record cut) selx (p := ⟨0x4039a1, 0x4039a1, []⟩) (by simp [armWriters])
          (by rw [r]; rfl) (by rw [r]; rfl) rfl reachx stepx
    · exact slot invx (past cut) (PastSrc.prefix past cut) stepx
        (fun j dj selx wpc => own ⟨j, dj, selx, wpc⟩) 0x44e001 (Or.inl rfl)
  have r : Reached installed ((h0 ++ [e0]) ++ rest) s := by
    rw [List.append_assoc, List.singleton_append, ← eq]
    exact inv.reached
  exact (Cleanup.reached_observation_across (fun t => Control.gateByte t 0x44e001) r keep).trans one

end ProvableZdr.Gate.Proof.Sub.MTruncate
