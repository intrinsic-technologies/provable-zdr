import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailOrigin
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWindowCarry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailEntry
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2

/-! # The recoverable FAIL CALL `0x40107b`

The FAIL header `0x40105c` is entered by eight jumps: the five read-section rejections
`readRejects` and the three jumps `reqJumps` of the REQ/END failure path (`0x401005 .. 0x40105a`,
entered at `0x400ea5` when the REQ/END handler returns a negative value). Row `failTail` is
anchored at those eight jumps and lives on `0x40105c .. 0x40107b`, keeping the static block
(`Pid1Entries.Static`).

At the CALL, PID 1's last anchor step `e0` is one of the jumps, taken to the header. Before it,
`FailOriginQ` gives a record point `(h0, s0, w0)`: `reject_origin` (`ParentFailOrigin.lean`) at a
read-section rejection; `ReqJumpOrigin` at a REQ-path jump. From there:
* the continuation is the record point's phase (`FailOrigin`'s last clause, over the quiet edges
  since the origin's anchor);
* the static block at the CALL is the one at `s0` (the row, the jump, `FailOriginQ`);
* the cursor is `w0`: no edge from the origin's anchor on completes a session write
  (`raw_of_window`), and none before it, back to `h0`, emitted vsock output (`raw_of_silent`);
* the record carries to the CALL (`record_carry`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Pid1Entries Sub.Kept
open Sub.SealSite (QuietEdge)

/-- The jumps of the REQ/END failure path into the FAIL header. -/
def reqJumps : List Nat := [0x40100a, 0x40102b, 0x40105a]

/-- `FailOrigin` at an earlier anchor `(hm, sm)` of PID 1, with only quiet edges since, and the
static block unchanged from `sm` to `s`. -/
def FailOriginQ (h : List Edge) (s : KernelState) : Prop :=
  ∃ hm sm rest, h = hm ++ rest ∧ FailOrigin hm sm ∧ (∀ y ∈ rest, QuietEdge y) ∧
    ∀ a, Static a → Control.gateByte s a = Control.gateByte sm a

theorem FailOrigin.toQ {h : List Edge} {s : KernelState} (o : FailOrigin h s) : FailOriginQ h s :=
  ⟨h, s, [], by simp, o, by simp, fun _ _ => rfl⟩

/-- Path (2): at a REQ-path jump taken to the FAIL header, the FAIL resumes the
record point of the REQ/END marker `0x400e89` (`req_origin`), carried over the quiet REQ/END
handler and the receive-buffer scrub. -/
def ReqJumpOrigin : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c → s.RIP.toNat ∈ reqJumps →
    FailOriginQ h s

/-- From the eight jumps into the FAIL header to its CALL. -/
def failTail : Row where
  anchors := [.at 0x400d1b, .at 0x400d2c, .at 0x400da2, .at 0x400e83, .at 0x400fb2,
    .at 0x40100a, .at 0x40102b, .at 0x40105a]
  live := [⟨0x40105c, 0x40107b, []⟩]
  bytes := [(0x451040, 0x4510c0), (0x5510d0, 0x5510e1)]

set_option maxRecDepth 100000 in
theorem failTail_closed : failTail.closed = true := by kept_closed failTail

theorem failTail_static {a : Nat} (st : Static a) : failTail.Q a := by
  rcases st with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ⟨(0x451040, 0x4510c0), by simp [failTail], lo, hi⟩
  · exact ⟨(0x5510d0, 0x5510e1), by simp [failTail], lo, hi⟩

private theorem sel_of_row {s u : KernelState} (row : Pid1Phase.RunRow s u)
    (sel : Control.selected s) : Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

private theorem dest_cases {s u : KernelState} {T F : BitVec 64}
    (br : Census.NextPC.Holds (.branch T (some F)) s u) : u.RIP = T ∨ u.RIP = F := by
  obtain ⟨_, _, _, _, t | ⟨f, hf, d, _⟩⟩ := br
  · exact .inl t
  · cases hf
    exact .inr d

/-- The anchor jump `e0` lands on the FAIL header and writes no memory. -/
private theorem anchor_lands {h s w hA rest} {e0 : Edge} {wA : Cursor} {i0 : StepInputs}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ failTail.live, onSpan h (Machine.ThreadContext.capture s) p)
    (split : h = hA ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ failTail.live ++ failTail.anchors, onSpan (hA ++ e0 :: pre) ctx' p)
    (invA : Invariant installed hA e0.before wA) (sel0 : Control.selected e0.before)
    (step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events)
    (pcA : e0.before.RIP.toNat ∈ readRejects ++ reqJumps) :
    e0.after.RIP = 0x40105c ∧ ∀ a, Control.gateByte e0.after a = Control.gateByte e0.before a := by
  have off {n : Nat} (ipn : e0.after.RIP.toNat = n) (selU : Control.selected e0.after)
      (reached : ReleasePC.reached n = true)
      (away : (failTail.live ++ failTail.anchors).all
        (fun p => !(decide (p.lo ≤ n) && decide (n ≤ p.hi))) = true) : False := by
    obtain ⟨g, p, pm, lo, hi, _⟩ :=
      after_anchor_on inv (here_capture sel) live split stay selU (ipn ▸ reached)
    have o := List.all_eq_true.mp away p pm
    change p.lo ≤ e0.after.RIP.toNat at lo
    change e0.after.RIP.toNat ≤ p.hi at hi
    rw [ipn] at lo hi
    simp [lo, hi] at o
  simp only [readRejects, reqJumps, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at pcA
  rcases pcA with (ip | ip | ip | ip | ip) | (ip | ip | ip)
  · obtain ⟨row, _, br⟩ := Census.F400980P1.step400d1b invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P1.write400d1b invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P1.step400d2c invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P1.write400d2c invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P1.step400da2 invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P1.write400da2 invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P1.step400e83 invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P1.write400e83 invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P2.step400fb2 invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P2.write400fb2 invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P2.step40100a invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P2.write40100a invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P2.step40102b invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P2.write40102b invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact t
    · exact (off (by rw [f]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
  · obtain ⟨row, _, br⟩ := Census.F400980P2.step40105a invA sel0 (BitVec.eq_of_toNat_eq ip) step0
    refine ⟨?_, fun a => (WriteCensus.W400980P2.write40105a invA sel0
      (BitVec.eq_of_toNat_eq ip) step0).1 a (fun x => x)⟩
    rcases dest_cases br with t | f
    · exact (off (by rw [t]) (sel_of_row row sel0) (by decide +kernel) (by decide +kernel)).elim
    · exact f

/-- **The recoverable FAIL CALL.** At `0x40107b`, a FAIL that does not pause has the record of
its continuation in memory. -/
theorem fail_call_record (reqOrigin : ReqJumpOrigin) {h s w i u es next}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u)
    (pc : u.RIP.toNat = 0x40107b)
    (phase : (monAt installed h).session.phase = .sending fail next) (resumes : next ≠ .paused) :
    SendRecord u (rxAt installed h) fail next w := by
  have target : u.RIP.toNat ∈ ReleasePC.frameWrites := by rw [pc]; decide
  have fromPC := gate_sources [0x401074] [0x40107b] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) inv src sel run on (by rw [pc]; decide)
  have ip : s.RIP.toNat = 0x401074 := List.mem_singleton.mp fromPC
  have live : ∃ p ∈ failTail.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x40105c ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x40107b; omega, List.nil_prefix⟩
  obtain ⟨hA, e0, wA, rest, i0, split, invA, dec, sel0, anch, _, bytes, stay, _⟩ :=
    Row.holds_src failTail failTail_closed (fun _ m => by simp [failTail] at m)
      (fun p m => by
        simp only [failTail, List.mem_singleton] at m
        subst m
        exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel))
      (fun _ m => by simp [failTail] at m) inv src _ (here_capture sel) live
  have srcA := src_prefix src split
  have src' : SourceFacts (hA ++ e0 :: rest) s := split ▸ src
  have quiet := row_quiet_src (r := failTail) (by decide +kernel) src' dec stay
  have step0 := PhaseSrc.anchor_step inv split dec
  have pcA : e0.before.RIP.toNat ∈ readRejects ++ reqJumps := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · have shape := (show ∀ q ∈ failTail.anchors, q.lo = q.hi ∧ q.lo ∈ readRejects ++ reqJumps by
        decide) _ mem
      have eq : e0.before.RIP.toNat = p.lo := Nat.le_antisymm (shape.1 ▸ hi) lo
      rw [eq]
      exact shape.2
    · simp [failTail] at mem
  obtain ⟨landed, jumpKeeps⟩ := anchor_lands inv sel live split stay invA sel0 step0 pcA
  have origin : FailOriginQ hA e0.before := by
    rcases List.mem_append.mp pcA with rej | req
    · exact (reject_origin invA srcA sel0 step0 landed rej).toQ
    · exact reqOrigin invA srcA sel0 step0 landed req
  obtain ⟨hm, sm, restM, splitM, ⟨h0, s0, w0, rest0, split0, inv0, rec0, silent0, static0, resume⟩,
    quietM, staticM⟩ := origin
  -- the window from the origin's anchor `hm` to the CALL
  have whole : h = hm ++ (restM ++ e0 :: rest) := by rw [split, splitM, List.append_assoc]
  have quietAll : ∀ y ∈ restM ++ e0 :: rest, QuietEdge y := by
    intro y mem
    rcases List.mem_append.mp mem with m | m
    · exact quietM y m
    · exact quiet y m
  -- the continuation
  have nextEq : next = (monAt installed h0).session.phase :=
    resume _ next quietAll (by rw [← whole]; exact phase) resumes
  -- the static block
  have callKeeps : ∀ a, Control.gateByte u a = Control.gateByte s a := fun a =>
    (WriteCensus.W400980P2.write401074 inv sel (BitVec.eq_of_toNat_eq ip) run).1 a (fun x => x)
  have staticU : ∀ a, Static a → Control.gateByte u a = Control.gateByte s0 a := fun a st =>
    (callKeeps a).trans ((bytes a (failTail_static st)).trans
      ((jumpKeeps a).trans ((staticM a st).trans (static0 a st))))
  -- the cursor
  have rawM : rawAt installed h = rawAt installed hm :=
    raw_of_window inv src sel run on target whole (fun y m => not_done (quietAll y m))
  have tail : h = h0 ++ (rest0 ++ (restM ++ e0 :: rest)) := by
    rw [whole, split0, List.append_assoc]
  have raw0 : rawAt installed (h0 ++ (rest0 ++ (restM ++ e0 :: rest))) = rawAt installed h0 := by
    rw [← tail, rawM, split0]
    exact raw_of_silent silent0
  have inv' : Invariant installed (h0 ++ (rest0 ++ (restM ++ e0 :: rest))) s w := tail ▸ inv
  have same : w = w0 := cursor_of_raw inv0 inv' raw0
  -- the record, carried
  have recU : RecordMemory u (rxAt installed h) next w.ready w.next := by
    rw [tail, same, nextEq]
    exact record_carry rec0 staticU
  unfold SendRecord
  cases next with
  | paused => exact (resumes rfl).elim
  | ready k j =>
    have r := recU
    simp only [RecordMemory] at r
    obtain ⟨_, _, _, _, _, ready, nx⟩ := r
    rw [ready, nx] at recU
    show if fail.kind = 0x82 then _ else RecordMemory u (rxAt installed h) (.ready k j) true j
    split
    · next rep => exact absurd rep (by decide)
    · exact recU
  | _ => exact recU

/-- Path (3): the FAIL sent at the CALL `0x40116a` (LOAD/WEIGHTS failures) pauses. -/
def ArmFailPaused : Prop :=
  ∀ {h s w i u es next}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → Control.selected u → u.RIP.toNat = 0x40116a →
    (monAt installed h).session.phase = .sending fail next → next = .paused

/-- `fail_window` from paths (2) and (3). -/
theorem fail_window_of (reqOrigin : ReqJumpOrigin) (armPaused : ArmFailPaused)
    {h s w i u es next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (pc : u.RIP.toNat ∈ ReleasePC.failWrites)
    (phase : (monAt installed h).session.phase = .sending fail next) (resumes : next ≠ .paused) :
    SendRecord u (rxAt installed h) fail next w := by
  rcases List.mem_cons.mp pc with call | arm
  · exact fail_call_record reqOrigin inv src sel run on call phase resumes
  · exact (resumes (armPaused inv src sel run on (List.mem_singleton.mp arm) phase)).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
