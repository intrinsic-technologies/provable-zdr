import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadFacts
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Regs
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Census.Rows.F4011a0P15
import ProvableZdr.Gate.Census.Prov.ConfigArgument

/-! # Base registers from local kept rows

Each fact is a closed regs-only row of the kept-row engine, read at the run's source through
`Row.holds_regs_src` (source facts, no `Invariant.sourceFacts`), plus the value the row's anchor
step leaves:

* `RunAfter.rowAt`: at a live position of the source, the last anchor step, with the invariant
  and the source facts at its source, its engine step, and the row's registers equal to its
  results.
* `keeps_step`: a step from a PC whose `regsAt` row omits a register keeps it.
* `clockRbx`: `rbx` from the jumps into the clock arm (anchors in `Session.rbxRow.live`, where
  `Session.Src.rbx_at` gives `0x44e040`) through `0x4036a8`–`0x40375b`; `RunAfter.rbx_40398d`.
* `config_after_read`: the CONFIG spill read at `0x4036ab` loads `0x44e008`
  (`Pid1Prov.configWords_at_read_of_table`); `RunAfter.rax_4036b3`, and `cfgRax` for
  `RunAfter.rax_4036b7`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Census.Prov
open Sub.Kept

/-! ## Generic -/

/-- The instruction at `pc` keeps `reg` (its `regsAt` row omits it). -/
def keepsAt (reg : X86.Syntax.Reg) (pc : Nat) : Bool :=
  match regsAt pc with
  | some l => !l.contains reg
  | none => false

theorem keeps_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) {reg : X86.Syntax.Reg}
    (ok : keepsAt reg s.RIP.toNat = true) : u.regValue reg = s.regValue reg := by
  unfold keepsAt at ok
  cases hr : regsAt s.RIP.toNat with
  | none => rw [hr] at ok; cases ok
  | some l =>
    rw [hr] at ok
    exact regSpec_of_regsAt hr inv sel rfl step reg (fun m => by simp [m] at ok)

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- A regs-only row at the source of the run: its last anchor step. -/
theorem rowAt (r : RunAfter h s w i u) (R : Row) (closed : R.closed = true)
    (hand : R.byHand = []) (noBytes : R.bytes = []) (dead : R.dead = []) (rets : R.returns = [])
    {p : Span} (pmem : p ∈ R.live) (on : onSpan h (ThreadContext.capture s) p) :
    ∃ h0 e0 rest i0 w0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      SourceFacts h0 e0.before ∧ Control.selected e0.before ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∃ a ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) a) ∧
      ∀ reg ∈ R.regs, s.regValue reg = e0.after.regValue reg := by
  have holds := Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead]) r.inv r.src
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anch, regs, _, _, _⟩ :=
    holds _ (here_capture r.on) ⟨p, pmem, on⟩
  obtain ⟨⟨mi, extra⟩, _⟩ := r.src.past eq
  have src0 : SourceFacts h0 e0.before := ⟨mi, extra, fun {pre x tail} split =>
    r.src.past (pre := pre) (tail := tail ++ e0 :: rest) (by simp [eq, split])⟩
  refine ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, PhaseSrc.anchor_step r.inv eq dec, ?_, ?_⟩
  · rcases anch with ⟨_, a⟩ | ⟨q, qm, _⟩
    · exact a
    · rw [rets] at qm; cases qm
  · intro reg m
    rw [← capture_get]
    exact regs reg m

end RunAfter

/-- A single-PC anchor span pins the source PC. -/
theorem anchor_pc {h0 : List Edge} {st : KernelState} {a : Span} (single : a.lo = a.hi)
    (on : onSpan h0 (ThreadContext.capture st) a) : st.RIP.toNat = a.lo := by
  obtain ⟨lo, hi, _⟩ := on
  change a.lo ≤ st.RIP.toNat at lo
  change st.RIP.toNat ≤ a.hi at hi
  omega

/-! ## `rbx` through the clock arm -/

/-- From the jumps into the clock arm to its overflow checks. -/
def clockRbx : Row where
  anchors := [Span.at 0x402c21 [], Span.at 0x402c36 [], Span.at 0x402c47 [], Span.at 0x4033e9 [],
    Span.at 0x4033f6 []]
  live := [⟨0x403400, 0x403415, []⟩, ⟨0x400220, 0x400234, [0x403409]⟩, ⟨0x4036a8, 0x40375b, []⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩]
  regs := [.rbx]

set_option maxRecDepth 65536 in
theorem clockRbx_closed : clockRbx.closed = true := by kept_closed clockRbx

/-- Each anchor is one PC of `Session.rbxRow.live` (first two spans of `gate_phase`) that keeps
`rbx`. -/
theorem clockRbx_anchors : ∀ a ∈ clockRbx.anchors, a.lo = a.hi ∧ a.chain = [] ∧
    keepsAt .rbx a.lo = true ∧
    ((0x402bdf ≤ a.lo ∧ a.lo ≤ 0x4030d6) ∨ (0x4032c7 ≤ a.lo ∧ a.lo ≤ 0x4033f6)) := by
  decide +kernel

theorem RunAfter.clockRbx_value {h s w i u} (r : RunAfter h s w i u) {p : Span} (pmem : p ∈ clockRbx.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .rbx = 0x44e040 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt clockRbx clockRbx_closed rfl rfl rfl rfl pmem on
  obtain ⟨single, _, keeps, span⟩ := clockRbx_anchors a amem
  have pc0 := anchor_pc single aon
  have before : e0.before.regValue .rbx = 0x44e040 := by
    rw [← capture_get]
    apply Session.Src.rbx_at _ (Nat.le_refl _) inv0 src0 _ (here_capture sel0)
    rcases span with sp | sp
    · exact ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel,
        by change 0x402bdf ≤ e0.before.RIP.toNat; omega,
        by change e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    · exact ⟨⟨0x4032c7, 0x4033f6, []⟩, by decide +kernel,
        by change 0x4032c7 ≤ e0.before.RIP.toNat; omega,
        by change e0.before.RIP.toNat ≤ 0x4033f6; omega, List.nil_prefix⟩
  have kept := keeps_step inv0 sel0 step0 (by rw [pc0]; exact keeps)
  rw [regs .rbx (by simp [clockRbx]), kept, before]

/-- The overflow branches into `0x40398d`. -/
def into398d : List Nat :=
  [0x4036e3, 0x4036f4, 0x403709, 0x403716, 0x40371f, 0x40372c, 0x403735, 0x403752, 0x40375b]

set_option maxRecDepth 65536 in
private theorem rows_398d : All.allEntries.all (notInto into398d [0x40398d]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_398d : All.allEntries.all (contNotInto [0x40398d]) = true := by
  decide +kernel

private theorem into398d_ok : ∀ pc ∈ into398d,
    0x4036a8 ≤ pc ∧ pc ≤ 0x40375b ∧ keepsAt .rbx pc = true := by
  decide +kernel

/-- `rbx = 0x44e040` at `0x40398d`. -/
theorem RunAfter.rbx_40398d {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x40398d) :
    u.regValue .rbx = 0x44e040 := by
  have m := r.prev_of_into rows_398d conts_398d (by rw [at_]; exact List.mem_singleton_self _)
  obtain ⟨lo, hi, keeps⟩ := into398d_ok _ m
  have v := r.clockRbx_value (p := ⟨0x4036a8, 0x40375b, []⟩) (by decide)
    ⟨by change 0x4036a8 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x40375b; omega,
      List.nil_prefix⟩
  rw [keeps_step r.inv r.on r.step keeps, v]

/-! ## `rax = rbx + 0x30c1` before the key loads at `0x404d08` -/

/-- `rbx` at a state on a chain-free span of `Session.rbxRow.live`. -/
theorem rbx_session_at {h0 : List Edge} {st : KernelState} {w0 : Cursor}
    (inv0 : Invariant installed h0 st w0) (src0 : SourceFacts h0 st) (sel0 : Control.selected st)
    {lo hi : Nat} (span : (⟨lo, hi, []⟩ : Span) ∈ Session.rbxRow.live)
    (l : lo ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ hi) : st.regValue .rbx = 0x44e040 := by
  rw [← capture_get]
  exact Session.Src.rbx_at _ (Nat.le_refl _) inv0 src0 _ (here_capture sel0)
    ⟨_, span, l, hh, List.nil_prefix⟩

/-- From `lea 0x30c1(%rbx),%rax` to the last key load. -/
def keyRax : Row where
  anchors := [Span.at 0x404c73 []]
  live := [⟨0x404c7a, 0x404d20, []⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
theorem keyRax_closed : keyRax.closed = true := by kept_closed keyRax

def keySrcs : List Nat := [0x404d00, 0x404d0c, 0x404d18, 0x404d20]
def keyTargets : List Nat := [0x404d08, 0x404d14, 0x404d20, 0x404d23]

set_option maxRecDepth 65536 in
private theorem rows_key : All.allEntries.all (notInto keySrcs keyTargets) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_key : All.allEntries.all (contNotInto keyTargets) = true := by
  decide +kernel

private theorem keySrcs_ok : ∀ pc ∈ keySrcs,
    0x404c7a ≤ pc ∧ pc ≤ 0x404d20 ∧ keepsAt .rax pc = true := by
  decide +kernel

/-- `rax = 0x44e040 + 0x30c1` at the four key loads. -/
theorem RunAfter.rax_key {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ keyTargets) :
    u.regValue .rax = 0x451101 := by
  have m := r.prev_of_into rows_key conts_key at_
  obtain ⟨lo, hi, keeps⟩ := keySrcs_ok _ m
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt keyRax keyRax_closed rfl rfl rfl rfl (p := ⟨0x404c7a, 0x404d20, []⟩) (by decide)
      ⟨by change 0x404c7a ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x404d20; omega,
        List.nil_prefix⟩
  simp only [keyRax, List.mem_singleton] at amem
  subst amem
  have pc0 := anchor_pc rfl aon
  have ip0 : e0.before.RIP = 0x404c73 := BitVec.eq_of_toNat_eq pc0
  have lea : e0.after.regValue .rax = e0.before.regValue .rbx + 0x30c1 :=
    (Census.F4011a0P15.row404c73.step inv0.endpoint.refined.machine sel0 ip0 step0).1.writes
  have rbx := rbx_session_at inv0 src0 sel0 (lo := 0x4046bb) (hi := 0x40570e) (by decide +kernel)
    (by rw [pc0]; decide) (by rw [pc0]; decide)
  rw [keeps_step r.inv r.on r.step keeps, regs .rax (by simp [keyRax]), lea, rbx]
  rfl

/-! ## The CONFIG pointer read at `0x4036ab` -/

/-- The read of the CONFIG spill at `0x4036ab` loads `0x44e008`. -/
theorem config_after_read {h0 : List Edge} {st st' : KernelState} {w0 : Cursor} {j : StepInputs}
    {es : List Event} (inv0 : Invariant installed h0 st w0) (src0 : SourceFacts h0 st)
    (sel0 : Control.selected st) (ip0 : st.RIP = 0x4036ab)
    (step0 : Engine.step P st (.run j) = .next st' es) : st'.regValue .rax = 0x44e008 := by
  have sp : st.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (inv0.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel0.1 sel0.2)
      (.inl (by change 0x4011b1 ≤ st.RIP.toNat ∧ st.RIP.toNat ≤ 0x4057e4; rw [ip0]; decide)))
  have value : st'.regValue .rax = memLoad st.external (st.regValue .rsp + 0xc8) 64 :=
    (Census.F4011a0P09.row4036ab.step inv0.endpoint.refined.machine sel0 ip0 step0).1.writes
  have e : (0x4479d0 : BitVec 64) + 0xc8 = 0x447a98 := by decide
  rw [value, sp, e]
  exact (Pid1Prov.configWords_at_read_of_table inv0 src0
    (Pid1Prov.preparationHistory_of_source inv0 src0) sel0 ip0).1

set_option maxRecDepth 65536 in
private theorem rows_36b3 : All.allEntries.all (notInto [0x4036ab] [0x4036b3]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_36b3 : All.allEntries.all (contNotInto [0x4036b3]) = true := by
  decide +kernel

/-- `rax = 0x44e008` at `0x4036b3`. -/
theorem RunAfter.rax_4036b3 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x4036b3) :
    u.regValue .rax = 0x44e008 :=
  config_after_read r.inv r.src r.on (r.prev_at rows_36b3 conts_36b3 (by decide) at_) r.step

/-- `rax` from the CONFIG read to the second load. -/
def cfgRax : Row where
  anchors := [Span.at 0x4036ab []]
  live := [⟨0x4036b3, 0x4036b3, []⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
theorem cfgRax_closed : cfgRax.closed = true := by kept_closed cfgRax

set_option maxRecDepth 65536 in
private theorem rows_36b7 : All.allEntries.all (notInto [0x4036b3] [0x4036b7]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_36b7 : All.allEntries.all (contNotInto [0x4036b7]) = true := by
  decide +kernel

/-- `rax = 0x44e008` at `0x4036b7`. -/
theorem RunAfter.rax_4036b7 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x4036b7) :
    u.regValue .rax = 0x44e008 := by
  have atS := r.prev_at rows_36b7 conts_36b7 (by decide) at_
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt cfgRax cfgRax_closed rfl rfl rfl rfl (p := ⟨0x4036b3, 0x4036b3, []⟩) (by decide)
      ⟨by change 0x4036b3 ≤ s.RIP.toNat; rw [atS]; decide,
        by change s.RIP.toNat ≤ 0x4036b3; rw [atS]; decide, List.nil_prefix⟩
  simp only [cfgRax, List.mem_singleton] at amem
  subst amem
  have pc0 := anchor_pc rfl aon
  have ip0 : e0.before.RIP = 0x4036ab := BitVec.eq_of_toNat_eq pc0
  have kept := keeps_step r.inv r.on r.step (reg := .rax) (by rw [atS]; decide +kernel)
  rw [kept, regs .rax (by simp [cfgRax])]
  exact config_after_read inv0 src0 sel0 ip0 step0

/-! ## `rsi = 0x44e008` (the CONFIG argument) at the arm `0x4013fd` -/

/-- The CONFIG argument in `rsi` across the dispatcher's jump-table JMP. -/
def argRsi : Row where
  anchors := [Span.at 0x4011ba []]
  live := [⟨0x4011c0, 0x4011c0, []⟩]
  regs := [.rsi]

set_option maxRecDepth 65536 in
theorem argRsi_closed : argRsi.closed = true := by kept_closed argRsi

set_option maxRecDepth 65536 in
private theorem rows_13fd : All.allEntries.all (notInto [0x4011c0] [0x4013fd]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_13fd : All.allEntries.all (contNotInto [0x4013fd]) = true := by
  decide +kernel

/-- `rsi = 0x44e008` at `0x4013fd` (`Census.Prov.visibleArgument` at the anchor `0x4011ba`). -/
theorem RunAfter.rsi_4013fd {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x4013fd) :
    u.regValue .rsi = 0x44e008 := by
  have atS := r.prev_at rows_13fd conts_13fd (by decide) at_
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt argRsi argRsi_closed rfl rfl rfl rfl (p := ⟨0x4011c0, 0x4011c0, []⟩) (by decide)
      ⟨by change 0x4011c0 ≤ s.RIP.toNat; rw [atS]; decide,
        by change s.RIP.toNat ≤ 0x4011c0; rw [atS]; decide, List.nil_prefix⟩
  simp only [argRsi, List.mem_singleton] at amem
  subst amem
  have pc0 := anchor_pc rfl aon
  have arg : (ThreadContext.capture e0.before).get .rsi = 0x44e008 :=
    (privconst% ProvableZdr.Gate.Census.Prov.ConfigArgument ProvableZdr.Gate.Proof.Census.Prov.visibleArgument)
      inv0 src0.extra.transfers src0.prefixMachine (Control.activeContext sel0.1 sel0.2)
      (by change e0.before.RIP.toNat ∈ _; rw [pc0]; decide +kernel)
  rw [capture_get] at arg
  have kept0 := keeps_step inv0 sel0 step0 (reg := .rsi) (by rw [pc0]; decide +kernel)
  have kept := keeps_step r.inv r.on r.step (reg := .rsi) (by rw [atS]; decide +kernel)
  rw [kept, regs .rsi (by simp [argRsi]), kept0, arg]

/-! ## `r14 = rbx + 0x3088` at the plaintext check `0x4030ec` -/

/-- From `lea 0x3088(%rbx),%r14` across the decrypt call to the check after it. -/
def r14Row : Row where
  anchors := [Span.at 0x40122f []]
  live := [⟨0x401236, 0x40125d, []⟩, ⟨0x4030e0, 0x4030ec, []⟩]
  regs := [.r14]

set_option maxRecDepth 65536 in
theorem r14Row_closed : r14Row.closed = true := by kept_closed r14Row

def r14Srcs : List Nat := [0x4030e6, 0x4030ec]
def r14Targets : List Nat := [0x4030ec, 0x4030f0]

set_option maxRecDepth 65536 in
private theorem rows_r14 : All.allEntries.all (notInto r14Srcs r14Targets) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_r14 : All.allEntries.all (contNotInto r14Targets) = true := by
  decide +kernel

private theorem r14Srcs_ok : ∀ pc ∈ r14Srcs,
    0x4030e0 ≤ pc ∧ pc ≤ 0x4030ec ∧ keepsAt .r14 pc = true := by
  decide +kernel

/-- `r14 = 0x44e040 + 0x3088` at `0x4030ec` and `0x4030f0`. -/
theorem RunAfter.r14_check {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ r14Targets) :
    u.regValue .r14 = 0x4510c8 := by
  have m := r.prev_of_into rows_r14 conts_r14 at_
  obtain ⟨lo, hi, keeps⟩ := r14Srcs_ok _ m
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt r14Row r14Row_closed rfl rfl rfl rfl (p := ⟨0x4030e0, 0x4030ec, []⟩) (by decide)
      ⟨by change 0x4030e0 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x4030ec; omega,
        List.nil_prefix⟩
  simp only [r14Row, List.mem_singleton] at amem
  subst amem
  have pc0 := anchor_pc rfl aon
  have ip0 : e0.before.RIP = 0x40122f := BitVec.eq_of_toNat_eq pc0
  have lea : e0.after.regValue .r14 = e0.before.regValue .rbx + 0x3088 :=
    (PhaseSrc.effectAt Census.F4011a0P00.row40122f inv0 sel0 step0 ip0).writes
  have rbx := rbx_session_at inv0 src0 sel0 (lo := 0x4011b4) (hi := 0x40122f) (by decide +kernel)
    (by rw [pc0]; decide) (by rw [pc0]; decide)
  rw [keeps_step r.inv r.on r.step keeps, regs .r14 (by simp [r14Row]), lea, rbx]
  rfl

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
