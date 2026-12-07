import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # `rdi` into `gate_phase` and `memcmp`'s saved `rbx`, from the source facts

The rows `rdiRow` (`rdi = 0x44e040` from main's six `mov $0x44e040,%rdi` through `record_phase`
to `0x4011b1`) and `slotRow` (`memcmp`'s saved word `0x4479a0 .. 0x4479a7`), with the helpers
that `SessionSrc.lean` uses, as in `Sub/Pid1Entries/PhaseRows.lean`. The difference:
the rows hold by `Row.holds_src` / `Row.holds_regs_src` (`OfSrc.lean`) from `SourceFacts`, not by
`Row.holds` through `Invariant.sourceFacts`, and this file imports neither `OfInv.lean` nor
`Machine/Invariant.lean`. So `rdi_at` can feed facts the history induction consumes. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept

/-! ### The rows -/

def slotRow : Row where
  anchors := [Span.at 0x40672a [0x4031bd]]
  live := [⟨0x40672b, 0x4067e7, [0x4031bd]⟩, ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩]
  bytes := [(0x4479a0, 0x4479a8)]

def rdiRow : Row where
  anchors := [Span.at 0x400d32, Span.at 0x400da8, Span.at 0x400e30, Span.at 0x400e89,
    Span.at 0x400eb5, Span.at 0x400fb8]
  live := [⟨0x400d39, 0x400d48, []⟩, ⟨0x400daf, 0x400dbe, []⟩, ⟨0x400e37, 0x400e45, []⟩,
    ⟨0x400e90, 0x400e9d, []⟩, ⟨0x400ebc, 0x400eca, []⟩, ⟨0x400fbf, 0x400fce, []⟩,
    ⟨0x400014, 0x400020, []⟩, ⟨0x4011a0, 0x4011b1, []⟩]
  regs := [.rdi]

/-! ### Closure, one kernel check per span -/

set_option maxRecDepth 65536

theorem slot_l0 : liveOK slotRow ⟨0x40672b, 0x4067e7, [0x4031bd]⟩ = true := by decide +kernel
theorem slot_l1 : liveOK slotRow ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩ = true := by
  decide +kernel
theorem slot_a0 : anchorOK (Span.at 0x40672a [0x4031bd]) = true := by decide +kernel

theorem rdi_l0 : liveOK rdiRow ⟨0x400d39, 0x400d48, []⟩ = true := by decide +kernel
theorem rdi_l1 : liveOK rdiRow ⟨0x400daf, 0x400dbe, []⟩ = true := by decide +kernel
theorem rdi_l2 : liveOK rdiRow ⟨0x400e37, 0x400e45, []⟩ = true := by decide +kernel
theorem rdi_l3 : liveOK rdiRow ⟨0x400e90, 0x400e9d, []⟩ = true := by decide +kernel
theorem rdi_l4 : liveOK rdiRow ⟨0x400ebc, 0x400eca, []⟩ = true := by decide +kernel
theorem rdi_l5 : liveOK rdiRow ⟨0x400fbf, 0x400fce, []⟩ = true := by decide +kernel
theorem rdi_l6 : liveOK rdiRow ⟨0x400014, 0x400020, []⟩ = true := by decide +kernel
theorem rdi_l7 : liveOK rdiRow ⟨0x4011a0, 0x4011b1, []⟩ = true := by decide +kernel
theorem rdi_a : rdiRow.anchors.all anchorOK = true := by decide +kernel

theorem slot_closed : slotRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => ?_, fun p mem => ?_⟩, fun p mem => ?_⟩
  · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    decide
  · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact slot_l0
    · exact slot_l1
  · simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact slot_a0

theorem rdi_closed : rdiRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => by simp [rdiRow] at mem, fun p mem => ?_⟩,
    List.all_eq_true.mp rdi_a⟩
  simp only [rdiRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rdi_l0
  · exact rdi_l1
  · exact rdi_l2
  · exact rdi_l3
  · exact rdi_l4
  · exact rdi_l5
  · exact rdi_l6
  · exact rdi_l7

/-! ### History lemmas -/

/-- The edges of a reached history chain: each edge is an engine step, the next edge starts where
it ends, and the last one ends at the reached state. -/
theorem reached_link {m : Model} {h s} (r : Reached m h s) :
    ∀ {pre a post}, h = pre ++ a :: post →
      (post = [] → s = a.after) ∧ (∀ b post', post = b :: post' → b.before = a.after) ∧
      Engine.step P a.before a.decision = .next a.after a.events := by
  induction r with
  | boot => intro pre a post eq; simp at eq
  | @snoc h s d u es _ step ih =>
    intro pre a post eq
    rcases List.eq_nil_or_concat post with rfl | ⟨post', last, rfl⟩
    · obtain ⟨_, hx⟩ := List.append_inj' eq rfl
      cases hx
      exact ⟨fun _ => rfl, fun b post' e => by simp at e, step⟩
    · have eq' : h ++ [⟨s, d, u, es⟩] = (pre ++ a :: post') ++ [last] := by simpa using eq
      obtain ⟨hh, hl⟩ := List.append_inj' eq' rfl
      cases hl
      obtain ⟨ihlast, ihnext, ihstep⟩ := ih hh
      refine ⟨fun e => by simp at e, fun b post'' e => ?_, ihstep⟩
      rcases post' with _ | ⟨c, post'⟩
      · cases e
        exact ihlast rfl
      · cases e
        exact ihnext _ _ rfl

theorem take_succ_append (pre : List Edge) (e : Edge) (rest : List Edge) :
    (pre ++ e :: rest).take (pre.length + 1) = pre ++ [e] := by
  induction pre with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The invariant after an edge of the history. -/
theorem after_inv {h s w} (inv : Invariant installed h s w) {pre e post}
    (eq : h = pre ++ e :: post) : ∃ w', Invariant installed (pre ++ [e]) e.after w' := by
  obtain ⟨last, next, _⟩ := reached_link inv.reached eq
  rcases post with _ | ⟨x, post⟩
  · subst eq
    rw [← last rfl]
    exact ⟨w, inv⟩
  · have pos : h[pre.length + 1]? = some x := by simp [eq]
    obtain ⟨w', inv'⟩ := inv.prefix (pre.length + 1) x pos
    have take : h.take (pre.length + 1) = pre ++ [e] := by rw [eq]; exact take_succ_append _ _ _
    rw [take, next x post rfl] at inv'
    exact ⟨w', inv'⟩

/-! ### Calls at live positions -/

/-- A saved PID-1 call was issued at a measured syscall row with its number. -/
theorem saved_row {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    ((Pid1Prov.savedIssueContext entry).RIP.toNat,
      (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows := by
  obtain ⟨pc, rip, regs, _, _⟩ :=
    Sub.Pid1Stack.measured_of_carries mi found carries
  have at_ : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    show BitVec.sub entry.returnPoint.rip 2 = pc
    rw [rip]
    show pc + 2 - 2 = pc
    exact BitVec.add_sub_cancel pc 2
  rw [at_]
  exact regs.row

/-- No syscall row lies in the span. -/
def noSys (p : Span) : Bool := Coverage.syscallRows.all fun row => !p.has row.1

/-- No crypto call lies in the span. -/
def noCrypto (p : Span) : Bool := ReleasePC.cryptoCalls.all fun row => !p.has row.1

theorem not_has {p : Span} {pc : Nat} (has : p.has pc = false) (lo : p.lo ≤ pc) (hi : pc ≤ p.hi) :
    False := by
  rw [Span.has, Bool.and_eq_false_iff] at has
  rcases has with x | x <;> simp_all

theorem sys_off {p : Span} (none : noSys p = true) {s : KernelState} (mi : MachineInv s)
    {task entry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) {k : List Edge}
    (on : onSpan k (Pid1Prov.savedIssueContext entry) p) : False := by
  have row := saved_row mi found carries
  have off := List.all_eq_true.mp none _ row
  simp only [Bool.not_eq_true'] at off
  exact not_has off on.1 on.2.1

theorem crypto_off {p : Span} (none : noCrypto p = true) {im e ret} (call : CryptoCall im e ret)
    {k : List Edge} (on : onSpan k (ThreadContext.capture e.before) p) : False := by
  have off := List.all_eq_true.mp none _ call.call
  simp only [Bool.not_eq_true'] at off
  exact not_has off on.1 on.2.1

/-- A span of a row whose spans hold no syscall row and no crypto call. -/
theorem calls_quiet {r : Row} {p : Span} (sys : noSys p = true) (crypto : noCrypto p = true) :
    CallMisses r p where
  pending := fun _ parts call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact (sys_off sys parts.machine found (Or.inl phase) on).elim
  blocked := fun _ parts task entry wait found phase on =>
    (sys_off sys parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
  crypto := fun _ _ call on => (crypto_off crypto call on).elim

theorem slot_calls : ∀ p ∈ slotRow.live, CallMisses slotRow p := by
  intro p mem
  simp only [slotRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  all_goals exact calls_quiet (by decide +kernel) (by decide +kernel)

/-! ### The rows hold -/

theorem slot_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    slotRow.Holds h s :=
  Row.holds_src slotRow slot_closed (fun _ mem => by simp [slotRow] at mem) slot_calls
    (fun _ mem => by simp [slotRow] at mem) inv src

theorem rdi_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    rdiRow.Holds h s :=
  Row.holds_regs_src rdiRow rdi_closed (fun _ mem => by simp [rdiRow] at mem) rfl
    (fun _ mem => by simp [rdiRow] at mem) inv src

/-! ### Values at the anchors -/

abbrev ctxOf (s : KernelState) : ThreadContext := ThreadContext.capture s

theorem here_of {s : KernelState} (sel : Control.selected s) : Here s (ctxOf s) :=
  Or.inl (Control.activeContext sel.1 sel.2)

theorem effectAt (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : (row.effect (attemptState s i.bits)).Holds s u :=
  (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine active pc step).1

/-- The anchor step of a row is an engine step. -/
theorem anchor_step {h s w} (inv : Invariant installed h s w) {h0 e0 rest i}
    (eq : h = h0 ++ e0 :: rest) (dec : e0.decision = .run i) :
    Engine.step P e0.before (.run i) = .next e0.after e0.events := by
  have := (reached_link inv.reached eq).2.2
  rwa [dec] at this

/-- A `mov $0x44e040,%rdi` row. -/
theorem rdi_of_mov (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc)
    (wr : ∀ st, (row.effect st).writes = [⟨(Operand.reg 7 : Operand 64), 0x44e040⟩] := by
      intro _; rfl) :
    u.regValue .rdi = 0x44e040 := by
  have w := (effectAt row inv active step pc).writes
  rw [wr] at w
  exact w

theorem pc_of_at {s : KernelState} {p : Span} {a : Nat} (l : p.lo = a) (r : p.hi = a)
    (lo : p.lo ≤ (ctxOf s).RIP.toNat) (hi : (ctxOf s).RIP.toNat ≤ p.hi)
    (small : a < 2 ^ 64 := by decide) : s.RIP = BitVec.ofNat 64 a := by
  have e : s.RIP.toNat = a := by
    have : (ctxOf s).RIP.toNat = a := by omega
    exact this
  apply BitVec.eq_of_toNat_eq
  rw [e]
  exact (Nat.mod_eq_of_lt small).symm

/-- `rdi = 0x44e040` at a live position of `rdiRow`. -/
theorem rdi_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) {ctx}
    (here : Here s ctx) (on : ∃ p ∈ rdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := rdi_holds inv src ctx here on
  rw [regs .rdi (by simp [rdiRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [rdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rdi_of_mov F400980P1.row400d32 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400da8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400e30 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400e89 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400eb5 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P2.row400fb8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
  · simp [rdiRow] at pmem

/-! ### `rbx` at the live positions of `rbxRow` -/

/-- A selected PID 1's `RSP` lies in the generated interval of its RIP. -/
theorem rsp_in {h : List Edge} {s : KernelState} (b : Sub.Pid1Stack.Pid1RspBounds h s)
    (sel : Control.selected s) :
    (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧
      (s.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 :=
  Sub.Pid1Stack.rspIn_ctx (b.visible _ (Control.activeContext sel.1 sel.2)).1

/-- `mov %rdi,%rbx` at `0x4011b1`. -/
theorem rbx_of_mov {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x4011b1) :
    u.regValue .rbx = s.regValue .rdi := by
  have w := (effectAt F4011a0P00.row4011b1 inv active step pc).writes
  exact w

/-- PID 1 stays selected across its own step at a census row. -/
theorem selected_after (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : Control.selected u := by
  have ext := (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine active pc step).2
  exact ⟨by rw [ext]; exact active.1, by rw [ext]; exact active.2⟩

end ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
