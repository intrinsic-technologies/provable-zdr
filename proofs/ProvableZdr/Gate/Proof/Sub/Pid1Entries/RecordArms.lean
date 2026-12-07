import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseZero
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMachine
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Contracts.Receive.LoadPremises
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyArms
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyFrame

/-! # The FAIL entries and the READY record (`FailEntrySending`, `ReadyRecordAt`)

**FAIL.** The two FAIL headers start at `0x40105c` and `0x40114b`. Row `failEntry` is anchored at
the nine jumps that lead there: the read site's five dispatch jumps, the request arm's `js` at
`0x400ea5` (into its failure exit `0x401005 .. 0x40105a`, which falls into `0x40105c`), the WEIGHTS
arm's `js` at `0x400e1d` and LOAD's two jumps `0x400fd6`, `0x400fed`. Every fall-through of an
anchor is off the row, so PID 1's last anchor step was the jump taken. At its source the owner of the
jump gives the sending phase; the anchor step is PID 1's own (no call) and the row holds no SYSCALL,
so no PID-1 call completes after it and the session still sends FAIL (`quiet_stretch`).

**READY.** Row `readyRecord` runs from PID 1's step back from the READY AES call (`returns`
`0x401319` under `[0x400020, 0x400e45]`) through the READY arm's exit `0x40131e .. 0x401327`,
`0x402bd8`, `gate_phase`'s epilogue, `record_phase`'s tail with `wipe_images`, to the record's
return `0x400e4a`, and keeps the 29 bytes at `0x5510e1`. The other jumps into the exits are dead
(`readyExits_never`, `ReadyArms.lean`). At the return the bytes are the frame the session sends
at the call (`ready_frame_at_return`, `ReadyFrame.lean`, from `ReadyCallSending`). No PID-1 call
completes in between: the CALL and the return step are PID 1's own, inside the call PID 1 is alone
in user mode (`window_quiet`), and the row holds no SYSCALL (`quiet_stretch`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

/-! ## Statements -/

/-- PID 1 selected at a FAIL header's entry: the session sends FAIL. -/
def FailEntrySending : Prop := ∀ {h s w}, Invariant installed h s w → MachineInv s →
  Control.selected s → s.RIP.toNat ∈ [0x40105c, 0x40114b] →
  ∃ next, (monAt installed h).session.phase = .sending fail next

/-- PID 1 selected at the READY record's return (`0x400e4a`): the session sends a frame whose
encoding, 0x1d bytes, is at 0x5510e1. -/
def ReadyRecordAt : Prop := ∀ {h s w}, Invariant installed h s w → MachineInv s →
  Control.selected s → s.RIP.toNat = 0x400e4a →
  ∃ f next, (monAt installed h).session.phase = .sending f next ∧ bytesAt s 0x5510e1 f.encode ∧
    f.encode.size = 0x1d

/-- Seal-site's form of `ReadyRecordAt` (`Sub.SealSite.ReadyRecordAt`): the PC as
a `BitVec` equation. -/
theorem readyRecordAt_bitvec (ready : ReadyRecordAt) {h s w} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sel : Control.selected s) (pc : s.RIP = 0x400e4a) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧ bytesAt s 0x5510e1 f.encode ∧
      f.encode.size = 0x1d :=
  ready inv mi sel (by rw [pc]; rfl)

/-! ## External premises (FAIL) -/

/-- Supplied by the read-section walk. A selected PID-1 jump of the read site into the
FAIL entry `0x40105c` (state byte out of range, or the frame's kind does not fit the state): the
session sends FAIL. -/
def ReadFailSending : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
    s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
    ∃ next, (monAt installed h).session.phase = .sending fail next

/-- Supplied by the request arm. The request arm's `js` at `0x400ea5` taken to its
failure exit `0x401005` (`gate_phase` refused the REQ or END frame): the session sends FAIL. -/
def RequestFailSending : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = 0x400ea5 →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x401005 →
    ∃ next, (monAt installed h).session.phase = .sending fail next

/-- Supplied by the WEIGHTS arm. The WEIGHTS arm's `js` at `0x400e1d` taken to the FAIL entry
`0x40114b` (`gate_phase` refused the chunk): the session sends FAIL. -/
def WeightsFailSending : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = 0x400e1d →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40114b →
    ∃ next, (monAt installed h).session.phase = .sending fail next

/-! ## Tools -/

theorem selected_of_runRow {s u : KernelState} (row : Pid1Phase.RunRow s u)
    (sel : Control.selected s) : Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

/-- The edges of a row's stay make no PID-1 call when no measured SYSCALL lies on its spans.
(a copy of `Sub.SealSite.stay_nocall`, which is not in the main proof.) -/
theorem stay_nocall' {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {hist s w} (inv : Invariant installed hist s w) {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ rest, ∀ c, y.call = some c → c.tid ≠ pid1 := by
  intro y mem c call pid
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  obtain ⟨_, invY⟩ := inv_split inv (show hist = (h0 ++ e0 :: a) ++ y :: b by simp [split, eq])
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    Sub.SealSite.call_site (parts_of_inv invY).machine call pid
  have reached := List.all_eq_true.mp Sub.SealSite.rows_reached _ row
  dsimp only at reached
  obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ here (by rw [rip]; exact reached)
  rw [rip] at lo hi
  have o := List.all_eq_true.mp off _ row
  have onAny : (r.live ++ r.anchors).any
      (fun q => decide (q.lo ≤ pc.toNat) && decide (pc.toNat ≤ q.hi)) = true :=
    List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
  dsimp only at o
  rw [onAny] at o
  exact absurd o (by decide)

/-- The anchor step, PID 1's own, and a stay with no SYSCALL make no PID-1 call that completes. -/
theorem since_quiet {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s w i}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) (dec : e0.decision = .run i)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ e0 :: rest, Sub.SealSite.QuietEdge y := by
  have quietRest := stay_nocall' off inv rfl stay
  intro y mem c call pid
  rcases List.mem_cons.mp mem with eq | m
  · subst eq
    exact (Sub.SealSite.no_call_of_run dec call).elim
  · exact (quietRest y m c call pid).elim

/-- The anchor step at a conditional jump whose fall-through is off the row: the jump was taken. -/
theorem jump_taken {r : Row} {h s w ctx} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) {h0 rest : List Edge} {e0 : Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    {pc T F : BitVec 64} (spec : StepSpec pc (.ord .keep (.branch T (some F))))
    {w0 i} (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (ip : e0.before.RIP = pc) (dec : e0.decision = .run i)
    (offF : (r.live ++ r.anchors).all
      (fun p => !(decide (p.lo ≤ F.toNat) && decide (F.toNat ≤ p.hi))) = true)
    (reachedF : ReleasePC.reached F.toNat = true) :
    Engine.step P e0.before (.run i) = .next e0.after e0.events ∧ e0.after.RIP = T := by
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (after_edge reach).1
  rw [dec] at step0
  refine ⟨step0, ?_⟩
  obtain ⟨row, _, _, _, _, _, dir⟩ := spec inv0 sel0 ip step0
  rcases dir with t | ⟨f, hf, eqf, _⟩
  · exact t
  · cases Option.some.inj hf
    exfalso
    obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv here on hEq stay (selected_of_runRow row sel0)
      (by rw [eqf]; exact reachedF)
    exact not_on_of_all offF (congrArg BitVec.toNat eqf) ⟨p, pm, pon⟩

/-- The PC of an anchor edge at a single-PC span. -/
theorem at_rip {h0 : List Edge} {e : Edge} {a : Nat} {ch : List Nat}
    (on : onSpan h0 (ThreadContext.capture e.before) (Span.at a ch)) : e.before.RIP.toNat = a :=
  (rip_of_on on).1

/-! ## FAIL -/

/-- The nine jumps into the FAIL headers (anchors), the request arm's failure exit and the two
entries. -/
def failEntry : Row where
  anchors := [.at 0x400d1b, .at 0x400d2c, .at 0x400da2, .at 0x400e83, .at 0x400fb2, .at 0x400ea5,
    .at 0x400e1d, .at 0x400fd6, .at 0x400fed]
  live := [⟨0x401005, 0x40105c, []⟩, .at 0x40114b]

set_option maxRecDepth 100000 in
theorem failEntry_closed : failEntry.closed = true := by decide +kernel

theorem failEntry_nosys : Coverage.syscallRows.all (fun row =>
    !((failEntry.live ++ failEntry.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by
  decide +kernel

/-- From LOAD's taken `js` (`0x400fd6`) and `ja` (`0x400fed`): the flags `LoadFailReady` reads. -/
theorem load_flags {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (taken : u.RIP = 0x40114b)
    (ip : s.RIP = 0x400fd6 ∨ s.RIP = 0x400fed) :
    (s.RIP = 0x400fd6 ∧ s.RFLAGS.getLsbD 7 = true) ∨
      (s.RIP = 0x400fed ∧ s.RFLAGS.getLsbD 0 = false ∧ s.RFLAGS.getLsbD 6 = false) := by
  rcases ip with ip | ip
  · obtain ⟨-, -, -, rip⟩ := Sub.MTruncate.jcc32_exec (p := 0x400fd6) (cc := 8) (d := 0x16f)
      (T := 0x40114b) (F := 0x400fdc) inv.endpoint.refined.machine sel ip (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide) run
    rw [taken] at rip
    refine .inl ⟨ip, ?_⟩
    cases hc : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rw [hc] at rip; exact absurd rip (by decide)
    | true => simpa [condHolds, StatusFlags.ofRFLAGS] using hc
  · obtain ⟨-, -, -, rip⟩ := Sub.MTruncate.jcc32_exec (p := 0x400fed) (cc := 7) (d := 0x158)
      (T := 0x40114b) (F := 0x400ff3) inv.endpoint.refined.machine sel ip (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide) run
    rw [taken] at rip
    refine .inr ⟨ip, ?_⟩
    cases hc : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rw [hc] at rip; exact absurd rip (by decide)
    | true => simpa [condHolds, StatusFlags.ofRFLAGS] using hc

/-- `FailEntrySending` from the suppliers for the nine jumps. -/
theorem failEntrySending_of (read : ReadFailSending) (request : RequestFailSending)
    (weights : WeightsFailSending) (load : Receive.LoadFailReady) : FailEntrySending := by
  intro h s w inv _ sel pc
  have here : Here s (ThreadContext.capture s) := here_capture sel
  have on : ∃ p ∈ failEntry.live, onSpan h (ThreadContext.capture s) p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
    rcases pc with pc | pc
    · exact ⟨⟨0x401005, 0x40105c, []⟩, by simp [failEntry],
        by show 0x401005 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40105c; omega,
        List.nil_prefix⟩
    · exact ⟨.at 0x40114b, by simp [failEntry],
        by show 0x40114b ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40114b; omega,
        List.nil_prefix⟩
  have holds := Row.holds_regs failEntry failEntry_closed (fun _ m => by simp [failEntry] at m) rfl
    (fun _ m => by simp [failEntry] at m) inv
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, -, -, stay, -⟩ := holds _ here on
  have inv' : Invariant installed (h0 ++ e0 :: rest) s w := hEq ▸ inv
  have quiet := since_quiet failEntry_nosys inv' dec stay
  suffices phase0 : ∃ next, (monAt installed h0).session.phase = .sending fail next by
    obtain ⟨next, phase0⟩ := phase0
    exact ⟨next, by rw [hEq]; exact Sub.SealSite.quiet_stretch (e0 :: rest) phase0 quiet⟩
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [failEntry, List.mem_cons, List.not_mem_nil, or_false] at pm
    have dir {pc T F : BitVec 64} (spec : StepSpec pc (.ord .keep (.branch T (some F))))
        (ip : e0.before.RIP = pc)
        (offF : (failEntry.live ++ failEntry.anchors).all
          (fun p => !(decide (p.lo ≤ F.toNat) && decide (F.toNat ≤ p.hi))) = true)
        (reachedF : ReleasePC.reached F.toNat = true) :=
      jump_taken inv here on hEq stay spec inv0 sel0 ip dec offF reachedF
    rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ip0 : e0.before.RIP = 0x400d1b := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P1.step400d1b ip0 (by decide +kernel) (by decide +kernel)
      exact read inv0 sel0 st t (by rw [at_rip pon]; decide)
    · have ip0 : e0.before.RIP = 0x400d2c := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P1.step400d2c ip0 (by decide +kernel) (by decide +kernel)
      exact read inv0 sel0 st t (by rw [at_rip pon]; decide)
    · have ip0 : e0.before.RIP = 0x400da2 := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P1.step400da2 ip0 (by decide +kernel) (by decide +kernel)
      exact read inv0 sel0 st t (by rw [at_rip pon]; decide)
    · have ip0 : e0.before.RIP = 0x400e83 := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P1.step400e83 ip0 (by decide +kernel) (by decide +kernel)
      exact read inv0 sel0 st t (by rw [at_rip pon]; decide)
    · have ip0 : e0.before.RIP = 0x400fb2 := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P2.step400fb2 ip0 (by decide +kernel) (by decide +kernel)
      exact read inv0 sel0 st t (by rw [at_rip pon]; decide)
    · have ip0 : e0.before.RIP = 0x400ea5 := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P1.step400ea5 ip0 (by decide +kernel) (by decide +kernel)
      exact request inv0 sel0 ip0 st t
    · have ip0 : e0.before.RIP = 0x400e1d := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P1.step400e1d ip0 (by decide +kernel) (by decide +kernel)
      exact weights inv0 sel0 ip0 st t
    · have ip0 : e0.before.RIP = 0x400fd6 := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P2.step400fd6 ip0 (by decide +kernel) (by decide +kernel)
      exact ⟨.paused, load inv0 sel0 (load_flags inv0 sel0 st t (.inl ip0))⟩
    · have ip0 : e0.before.RIP = 0x400fed := BitVec.eq_of_toNat_eq (at_rip pon)
      obtain ⟨st, t⟩ := dir F400980P2.step400fed ip0 (by decide +kernel) (by decide +kernel)
      exact ⟨.paused, load inv0 sel0 (load_flags inv0 sel0 st t (.inr ip0))⟩
  · simp [failEntry] at pm

/-! ## READY -/

/-- In the window of a crypto call no PID-1 call completes: PID 1 is in user mode. -/
theorem window_quiet {y : Edge} (mi : MachineInv y.before) (win : Sub.SealSite.InWindow y.before) :
    Sub.SealSite.QuietEdge y := by
  intro c call pid
  obtain ⟨task, entry, pc, found, carries, -⟩ := Sub.SealSite.call_site mi call pid
  obtain ⟨t, ft, user⟩ := win.solo.user
  cases Option.some.inj (found.symm.trans ft)
  rw [user] at carries
  rcases carries with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- A byte string carried over equal gate bytes, between two selected states. -/
theorem bytesAt_transfer {h s h' u} (m : Control.MachineControl h s) (sel : Control.selected s)
    (m' : Control.MachineControl h' u) (selU : Control.selected u) {addr : Nat} {b : ByteArray}
    (same : ∀ i < b.size, Control.gateByte s (addr + i) = Control.gateByte u (addr + i))
    (src : bytesAt u addr b) : bytesAt s addr b := by
  obtain ⟨ref, _, sid⟩ := m.user sel
  obtain ⟨_, _, _, _, _, vm, _⟩ := m.images.source
  obtain ⟨ref', _, sid'⟩ := m'.user selU
  obtain ⟨_, _, _, _, _, vm', _⟩ := m'.images.source
  apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
  intro i
  have hi : i.val < b.size := by
    have := i.isLt
    simp only [Array.length_toList] at this
    exact this
  rw [same i.val hi]
  exact Receive.observed_bytes_of_bytesAt (Option.get_mem ref'.present) (sid' ▸ vm') src i

/-- (a copy of `Sub.SealSite.SendKept`'s private `inv_after`.) -/
theorem inv_after' {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState} {w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) :
    ∃ w', Invariant installed (h0 ++ [e0]) e0.after w' := by
  obtain ⟨-, path⟩ := CallSetup.last_segment (pre := h0) (e := e0) inv.reached
  cases path with
  | nil => exact ⟨w, inv⟩
  | @cons k d u es tail v step allow rest =>
    rw [show h0 ++ e0 :: (⟨e0.after, d, u, es⟩ : Edge) :: tail =
      (h0 ++ [e0]) ++ (⟨e0.after, d, u, es⟩ : Edge) :: tail by simp] at inv
    exact inv_split inv rfl

/-- The jumps into the READY arm's exits from the other arms of `gate_phase`. -/
def readyExitPCs : List Nat :=
  [0x402bd1, 0x4030db, 0x4030e6, 0x40310c, 0x403221, 0x4032c2, 0x403af8, 0x4057dd]

/-- From PID 1's return into `0x40131e` (the READY AES call's continuation) to the READY record's
return `0x400e4a`, under the READY caller's chain; the 29 bytes at `0x5510e1`. -/
def readyRecord : Row where
  anchors := []
  returns := [Span.at 0x401319 [0x400020, 0x400e45]]
  live := [⟨0x40131e, 0x401327, [0x400020, 0x400e45]⟩, ⟨0x402bd8, 0x402bda, [0x400020, 0x400e45]⟩,
    ⟨0x4057e4, 0x4057f5, [0x400020, 0x400e45]⟩, ⟨0x400025, 0x400046, [0x400e45]⟩,
    ⟨0x400047, 0x400082, [0x40003e, 0x400e45]⟩, Span.at 0x400e4a []]
  dead := readyExitPCs.map (fun pc => Span.at pc [0x400020, 0x400e45])
  bytes := [(0x5510e1, 0x5510fe)]

set_option maxRecDepth 100000 in
theorem readyRecord_closed : readyRecord.closed = true := by decide +kernel

theorem readyRecord_nosys : Coverage.syscallRows.all (fun row =>
    !((readyRecord.live ++ readyRecord.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by
  decide +kernel

theorem readyRecord_calls : ∀ p ∈ readyRecord.live, CallMisses readyRecord p :=
  Sub.Kept.Session.quiet_calls rfl (by decide +kernel)

theorem readyRecord_never : ∀ p ∈ readyRecord.dead, Never p := by
  intro p mem
  simp only [readyRecord, List.mem_map] at mem
  obtain ⟨pc, pm, rfl⟩ := mem
  exact readyExits_never pc pm

/-- `ReadyRecordAt` from the WEIGHTS/READY arm's `ReadyCallSending`. -/
theorem readyRecordAt_of (ready : ReadyCallSending) : ReadyRecordAt := by
  intro h s w inv _ sel pc
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have here : Here s (ThreadContext.capture s) := here_capture sel
  have on : ∃ p ∈ readyRecord.live, onSpan h (ThreadContext.capture s) p :=
    ⟨Span.at 0x400e4a [], by simp [readyRecord], by show 0x400e4a ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x400e4a; omega, List.nil_prefix⟩
  have holds := Row.holds readyRecord readyRecord_closed (fun _ m => by simp [readyRecord] at m)
    readyRecord_calls readyRecord_never inv
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, -, bytes, stay, -⟩ := holds _ here on
  rcases anch with ⟨_, p, pm, _⟩ | ⟨p, pm, pre, e, suf, im, ret, eq, cc, -, onp, live, rip⟩
  · simp [readyRecord] at pm
  simp only [readyRecord, List.mem_cons, List.not_mem_nil, or_false] at pm
  subst pm
  -- the step back from the READY call
  have epc : e.before.RIP.toNat = 0x401319 := at_rip onp
  have retPC : ret = 0x40131e := by
    have table : ∀ row ∈ ReleasePC.cryptoCalls, row.1 = 0x401319 → row.2.2 = 0x40131e := by
      decide +kernel
    exact table _ cc.call epc
  subst retPC
  have pcR : e0.after.RIP.toNat = 0x40131e := by rw [rip]; rfl
  have inv' : Invariant installed (h0 ++ e0 :: rest) s w := hEq ▸ inv
  have reach : Reached installed (h0 ++ e0 :: rest) s := inv'.reached
  have step0 := (after_edge reach).1
  rw [dec] at step0
  obtain ⟨pre', call, inside, args, split0, found, window⟩ :=
    ready_origin_window inv0 live sel0.1 step0 pcR Crypto.LateCalls.gcmSeal
  obtain ⟨w1, invR⟩ := inv_after' inv'
  have e0Eq : e0 = ⟨e0.before, .run i, e0.after, e0.events⟩ := by
    cases e0; simp only at dec ⊢; rw [dec]
  have hR : h0 ++ [e0] = pre' ++ call :: (inside ++ [⟨e0.before, .run i, e0.after, e0.events⟩]) := by
    rw [split0, ← e0Eq]; simp
  obtain ⟨f, nx, phase, enc, size⟩ :=
    ready_frame_at_return coverage Crypto.LateCalls.gcmSeal ready (hR ▸ invR) found
  refine ⟨f, nx, ?_, ?_, size⟩
  · -- no PID-1 call completes after the call
    have hAll : h = pre' ++ (call :: (inside ++ e0 :: rest)) := by rw [hEq, split0]; simp
    rw [hAll]
    apply Sub.SealSite.quiet_stretch _ phase
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨j, dj, _⟩ := found.issued.run
      exact fun c call _ => (Sub.SealSite.no_call_of_run dj call).elim
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a, b, eqI⟩ := List.append_of_mem mem
      obtain ⟨_, invY⟩ := inv_split inv0 (show h0 = (pre' ++ call :: a) ++ y :: b by
        rw [split0, eqI]; simp)
      exact window_quiet (parts_of_inv invY).machine (window y mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fun c call _ => (Sub.SealSite.no_call_of_run dec call).elim
    · exact fun c call pid => (stay_nocall' readyRecord_nosys inv' rfl stay y mem c call pid).elim
  · -- the bytes are kept since the return
    have selR : Control.selected e0.after := found.returned.1
    refine bytesAt_transfer inv.endpoint.refined.machine sel invR.endpoint.refined.machine selR
      (fun j hj => bytes (0x5510e1 + j) ⟨(0x5510e1, 0x5510fe), by simp [readyRecord], by omega,
        by rw [size] at hj; omega⟩) enc

/-- READY with every premise but `ReadyCallSending` supplied. -/
theorem readyRecordAt_holds (ready : ReadyCallSending) : ReadyRecordAt := readyRecordAt_of ready

/-- FAIL with the suppliers' four premises. -/
theorem failEntrySending_holds (read : ReadFailSending) (request : RequestFailSending)
    (weights : WeightsFailSending) (load : Receive.LoadFailReady) : FailEntrySending :=
  failEntrySending_of read request weights load

end ProvableZdr.Gate.Proof.Pid1Entries
