import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PrevStep
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4066d0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4066d0

/-! # memset's caller provenance

The gate calls the shared `memset` (`0x4066d0`) only through the pointer at `0x4072f8`, from five
sites in `gate_phase`:

| CALL       | `rdi`                                   | `rdx`    |
|------------|-----------------------------------------|----------|
| `0x402bfc` | `lea 0x1030b5(%rbx),%rdi` = `0x5510f5`  | `0x361d` |
| `0x402c62` | `mov %r12,%rdi`, `r12 = rsp + 0x1e0`    | `0x3fe`  |
| `0x402d90` | `mov %r14,%rdi`, `r14 = rsp + 0x1e0`    | `0xa0`   |
| `0x40313f` | `lea 0x204(%rsp),%rdi`                  | `0xdc`   |
| `0x40390a` | `lea 0x1e0(%rsp),%rdi`                  | `0x400`  |

`gate_phase`'s stack pointer is `0x4479d0` and `rbx = 0x44e040`, so every region lies in
`[0x447bb0, 0x554712]`, inside the gate BSS `[0x408000, 0x554728)` (`memset_region_bss`). Two
kept-since rows (`argRdi`, `argRdx`) carry the arguments from the five setters to memset's entry;
two more (`siteR12`, `siteR14`) carry the frame pointers into the `mov`s.

The head `rep stosb` (`0x406704`) is entered from `and $7,%r8d` (`0x406700`) at the end of memset's
straight prologue. Walking back over its 13 instructions (`back`: PID 1 does not run between its
own step at one instruction and the next) reaches the entry edge at `0x4066d0`, whose arguments
give the region, the fill byte and the split `rcx + 8 * rsi + r8 = count`
(`stos_entry_memsetHead`). `RepStos` uses these as `MemsetSrc.memset_region_bss` and
`MemsetSrc.stos_entry_memsetHead`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace MemsetSrc
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift X86.UserProcess Census CallSetup
open Sub.Kept (Row Span onSpan Here)

/-! ## Shared facts -/

/-- The invariant at the source of an earlier edge. -/
theorem inv_at {h s w pre e tail} (inv : Invariant installed h s w) (cut : h = pre ++ e :: tail) :
    ∃ w0, Invariant installed pre e.before w0 := by
  have pos : h[pre.length]? = some e := by rw [cut]; simp
  obtain ⟨w0, i0⟩ := inv.prefix pre.length e pos
  have tk : h.take pre.length = pre := by rw [cut]; simp
  rw [tk] at i0
  exact ⟨w0, i0⟩

/-- An accepted run of the current PID 1 is a selected step. -/
theorem run_selected {s u : KernelState} {i : StepInputs} {es}
    (cur : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected s := by
  cases ex : s.external.userExecution? pid1 with
  | none => simp [Engine.step, cur, ex] at step
  | some ref =>
    have user := ref.user
    change ref.task.phase.isUser = true at user
    refine ⟨cur, ?_⟩
    rw [show s.external.task? pid1 = some ref.task from (Option.some_get ref.present).symm]
    simpa using user

/-- `gate_phase`'s stack pointer. -/
theorem rspPhase {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext sel.1 sel.2) (.inl ⟨lo, hi⟩))

/-- The anchor of a regs-only row: its index, source facts, step and PC span. -/
theorem since_of {r : Row} (closed : r.closed = true) (hand : r.byHand = []) (noBytes : r.bytes = [])
    (dead : r.dead = []) (rets : r.returns = []) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) {p : Span} (pmem : p ∈ r.live)
    (on : onSpan h (Machine.ThreadContext.capture s) p) :
    ∃ (h0 : List Edge) (e0 : Edge) (rest : List Edge) (w0 : Cursor) (i0 : StepInputs),
      h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧ SourceFacts h0 e0.before ∧
      Control.selected e0.before ∧ e0.decision = .run i0 ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∃ a ∈ r.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) a) ∧
      ∀ reg ∈ r.regs, s.regValue reg = e0.after.regValue reg := by
  have holds := Sub.Kept.Row.holds_regs_src r closed (by simp [hand]) noBytes (by simp [dead]) inv src
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anchd, regs, _⟩ :=
    holds _ (Sub.Kept.here_capture sel) ⟨p, pmem, on⟩
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events := by
    have st := Sub.SealSite.Plain.reached_edge inv.reached e0 (by rw [eq]; simp)
    rwa [dec] at st
  exact ⟨h0, e0, rest, w0, i0, eq, inv0, Sub.Kept.src_prefix src eq, sel0, dec, step0,
    Sub.SealSite.Plain.anchored_plain rets anchd,
    fun reg mem => by rw [← capture_get]; exact regs reg mem⟩

/-- A single-PC span pins the PC. -/
theorem pc_at {h0 : List Edge} {st : KernelState} {a : Nat} {c : List Nat}
    (on : onSpan h0 (Machine.ThreadContext.capture st) (Span.at a c)) (small : a < 2 ^ 64 := by decide) :
    st.RIP = BitVec.ofNat 64 a := by
  have e : st.RIP.toNat = a := anchor_pc rfl on
  apply BitVec.eq_of_toNat_eq
  rw [e]
  exact (Nat.mod_eq_of_lt small).symm

theorem onAt {h : List Edge} {s : KernelState} {lo hi : Nat} (l : lo ≤ s.RIP.toNat)
    (g : s.RIP.toNat ≤ hi) : onSpan h (Machine.ThreadContext.capture s) ⟨lo, hi, []⟩ :=
  ⟨l, g, List.nil_prefix⟩

/-! ## The arguments at memset's entry -/

/-- `rdi` from the five setters to memset's entry. -/
def argRdi : Row where
  anchors := [Span.at 0x402bee, Span.at 0x402c5d, Span.at 0x402d8b, Span.at 0x40312d, Span.at 0x4038f3]
  live := [⟨0x402bf5, 0x402bfc, []⟩, ⟨0x402c60, 0x402c62, []⟩, ⟨0x402d8e, 0x402d90, []⟩,
    ⟨0x403135, 0x40313f, []⟩, ⟨0x4038fb, 0x40390a, []⟩, Span.at 0x4066d0]
  regs := [.rdi]

/-- `rdx` from the five `mov $imm,%edx` to memset's entry. -/
def argRdx : Row where
  anchors := [Span.at 0x402bf5, Span.at 0x402c58, Span.at 0x402d7e, Span.at 0x403135, Span.at 0x4038fb]
  live := [⟨0x402bfa, 0x402bfc, []⟩, ⟨0x402c5d, 0x402c62, []⟩, ⟨0x402d83, 0x402d90, []⟩,
    ⟨0x40313a, 0x40313f, []⟩, ⟨0x403900, 0x40390a, []⟩, Span.at 0x4066d0]
  regs := [.rdx]

/-- `r12 = rsp + 0x1e0` from `0x402c4d` to `mov %r12,%rdi` (`0x402c5d`). -/
def siteR12 : Row where
  anchors := [Span.at 0x402c4d]
  live := [⟨0x402c55, 0x402c5d, []⟩]
  regs := [.r12]

/-- `r14 = rsp + 0x1e0` from `0x402d83` to `mov %r14,%rdi` (`0x402d8b`). -/
def siteR14 : Row where
  anchors := [Span.at 0x402d83]
  live := [Span.at 0x402d8b]
  regs := [.r14]

set_option maxRecDepth 65536 in
theorem argRdi_closed : argRdi.closed = true := by kept_closed argRdi

set_option maxRecDepth 65536 in
theorem argRdx_closed : argRdx.closed = true := by kept_closed argRdx

set_option maxRecDepth 65536 in
theorem siteR12_closed : siteR12.closed = true := by kept_closed siteR12

set_option maxRecDepth 65536 in
theorem siteR14_closed : siteR14.closed = true := by kept_closed siteR14

/-- `rsp + 0x1e0` in a frame pointer at `mov %r12,%rdi` or `mov %r14,%rdi`. -/
theorem frame_reg (R : Row) (closed : R.closed = true) (anchor : FastEffectSite) {a : Nat}
    {reg : X86.Syntax.Reg} (shape : R.byHand = [] ∧ R.bytes = [] ∧ R.dead = [] ∧ R.returns = [])
    (anch : R.anchors = [Span.at a]) (regs : reg ∈ R.regs) {p : Span} (pmem : p ∈ R.live)
    (pcA : anchor.pc = BitVec.ofNat 64 a) (inPhase : 0x4011b1 ≤ a ∧ a ≤ 0x4057e4)
    (small : a < 2 ^ 64)
    (wr : ∀ {s u : KernelState} {b}, (anchor.effect (attemptState s b)).Holds s u →
      u.regValue reg = s.regValue .rsp + 0x1e0)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (on : onSpan h (Machine.ThreadContext.capture s) p) :
    s.regValue reg = 0x447bb0 := by
  obtain ⟨_, e0, _, _, _, _, inv0, _, sel0, _, step0, ⟨sp, amem, aon⟩, kept⟩ :=
    since_of closed shape.1 shape.2.1 shape.2.2.1 shape.2.2.2 inv src sel pmem on
  rw [anch, List.mem_singleton] at amem
  subst amem
  have at_ : e0.before.RIP = BitVec.ofNat 64 a := pc_at aon small
  have rn : e0.before.RIP.toNat = a := by rw [at_]; exact Nat.mod_eq_of_lt small
  rw [kept reg regs, wr (anchor.step inv0.endpoint.refined.machine sel0 (at_.trans pcA.symm) step0).1,
    rspPhase inv0 sel0 (by omega) (by omega)]
  rfl

/-- `rdi` at memset's entry. -/
theorem rdi_entry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4066d0) :
    (s.regValue .rdi).toNat = 0x5510f5 ∨ (s.regValue .rdi).toNat = 0x447bb0 ∨
      (s.regValue .rdi).toNat = 0x447bd4 := by
  obtain ⟨h0, e0, _, _, _, eq, inv0, src0, sel0, _, step0, ⟨sp, amem, aon⟩, kept⟩ :=
    since_of argRdi_closed rfl rfl rfl rfl inv src sel (p := Span.at 0x4066d0) (by simp [argRdi])
      (onAt (by omega) (by omega))
  rw [kept .rdi (by simp [argRdi])]
  simp only [argRdi, List.mem_cons, List.not_mem_nil, or_false] at amem
  rcases amem with rfl | rfl | rfl | rfl | rfl
  · have at_ : e0.before.RIP = 0x402bee := pc_at aon
    have eff := (F4011a0P06.row402bee.step inv0.endpoint.refined.machine sel0 at_ step0).1
    have rb : e0.before.regValue .rbx = 0x44e040 := by
      have r := Sub.Kept.Session.Src.rbx_at _ (Nat.le_refl _) inv0 src0 _ (Sub.Kept.here_capture sel0)
        ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel,
          by change 0x402bdf ≤ e0.before.RIP.toNat; rw [at_]; decide,
          by change e0.before.RIP.toNat ≤ 0x4030d6; rw [at_]; decide, List.nil_prefix⟩
      rwa [capture_get] at r
    have wr : e0.after.regValue .rdi =
        e0.before.regValue .rbx + (0x1030b5 : BitVec 32).signExtend 64 := eff.writes
    left
    rw [wr, rb]
    rfl
  · have at_ : e0.before.RIP = 0x402c5d := pc_at aon
    have eff := (F4011a0P06.row402c5d.step inv0.endpoint.refined.machine sel0 at_ step0).1
    have wr : e0.after.regValue .rdi = e0.before.regValue .r12 := eff.writes
    have r12 := frame_reg siteR12 siteR12_closed F4011a0P06.row402c4d (reg := .r12)
      (p := ⟨0x402c55, 0x402c5d, []⟩) ⟨rfl, rfl, rfl, rfl⟩ rfl
      (by simp [siteR12]) (by simp [siteR12]) rfl (by decide) (by decide)
      (fun {_ u _} e => by have w : u.regValue .r12 = _ := e.writes; rw [w]; rfl)
      inv0 src0 sel0 (onAt (by rw [at_]; decide) (by rw [at_]; decide))
    right; left
    rw [wr, r12]
    rfl
  · have at_ : e0.before.RIP = 0x402d8b := pc_at aon
    have eff := (F4011a0P06.row402d8b.step inv0.endpoint.refined.machine sel0 at_ step0).1
    have wr : e0.after.regValue .rdi = e0.before.regValue .r14 := eff.writes
    have r14 := frame_reg siteR14 siteR14_closed F4011a0P06.row402d83 (reg := .r14)
      (p := Span.at 0x402d8b) ⟨rfl, rfl, rfl, rfl⟩ rfl
      (by simp [siteR14]) (by simp [siteR14]) rfl (by decide) (by decide)
      (fun {_ u _} e => by have w : u.regValue .r14 = _ := e.writes; rw [w]; rfl)
      inv0 src0 sel0 (onAt (by rw [at_]; decide) (by rw [at_]; decide))
    right; left
    rw [wr, r14]
    rfl
  · have at_ : e0.before.RIP = 0x40312d := pc_at aon
    have eff := (F4011a0P07.row40312d.step inv0.endpoint.refined.machine sel0 at_ step0).1
    have wr : e0.after.regValue .rdi = e0.before.regValue .rsp + 0x204 := by
      have w : e0.after.regValue .rdi = _ := eff.writes; rw [w]; rfl
    right; right
    rw [wr, rspPhase inv0 sel0 (by rw [at_]; decide) (by rw [at_]; decide)]
    rfl
  · have at_ : e0.before.RIP = 0x4038f3 := pc_at aon
    have eff := (F4011a0P10.row4038f3.step inv0.endpoint.refined.machine sel0 at_ step0).1
    have wr : e0.after.regValue .rdi = e0.before.regValue .rsp + 0x1e0 := by
      have w : e0.after.regValue .rdi = _ := eff.writes; rw [w]; rfl
    right; left
    rw [wr, rspPhase inv0 sel0 (by rw [at_]; decide) (by rw [at_]; decide)]
    rfl

/-- `rdx` at memset's entry. -/
theorem rdx_entry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4066d0) : (s.regValue .rdx).toNat ≤ 0x361d := by
  obtain ⟨h0, e0, _, _, _, eq, inv0, src0, sel0, _, step0, ⟨sp, amem, aon⟩, kept⟩ :=
    since_of argRdx_closed rfl rfl rfl rfl inv src sel (p := Span.at 0x4066d0) (by simp [argRdx])
      (onAt (by omega) (by omega))
  rw [kept .rdx (by simp [argRdx])]
  have imm : ∀ (row : FastEffectSite) (n : Nat), e0.before.RIP = row.pc →
      (∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u → (u.regValue .rdx).toNat = n) →
      n ≤ 0x361d → (e0.after.regValue .rdx).toNat ≤ 0x361d := by
    intro row n at_ wr le
    rw [wr (row.step inv0.endpoint.refined.machine sel0 at_ step0).1]
    exact le
  simp only [argRdx, List.mem_cons, List.not_mem_nil, or_false] at amem
  rcases amem with rfl | rfl | rfl | rfl | rfl
  · exact imm F4011a0P06.row402bf5 0x361d (pc_at aon)
      (fun {_ u _} e => by have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl) (by decide)
  · exact imm F4011a0P06.row402c58 0x3fe (pc_at aon)
      (fun {_ u _} e => by have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl) (by decide)
  · exact imm F4011a0P06.row402d7e 0xa0 (pc_at aon)
      (fun {_ u _} e => by have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl) (by decide)
  · exact imm F4011a0P07.row403135 0xdc (pc_at aon)
      (fun {_ u _} e => by have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl) (by decide)
  · exact imm F4011a0P10.row4038fb 0x400 (pc_at aon)
      (fun {_ u _} e => by have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl) (by decide)

/-- The entry edge of a `MemsetEntry`: a selected run at `0x4066d0` after the prefix. -/
theorem entry_state {h s w start count byte} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (entry : Control.MemsetEntry h start count byte) :
    ∃ (pre : List Edge) (e : Edge) (w0 : Cursor), Invariant installed pre e.before w0 ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP.toNat = 0x4066d0 ∧
      start = (e.before.regValue .rdi).toNat ∧ count = (e.before.regValue .rdx).toNat := by
  obtain ⟨pre, e, tail, ctx, split, sc, rip, ⟨d, dec⟩, cur, st, cnt, _, _⟩ := entry
  obtain ⟨w0, inv0⟩ := inv_at inv split
  have step : Engine.step P e.before (.run d) = .next e.after e.events := by
    have st := Sub.SealSite.Plain.reached_edge inv.reached e (by rw [split]; simp)
    rwa [dec] at st
  have sel := run_selected cur step
  rw [Control.activeContext sel.1 sel.2] at sc
  cases Option.some.inj sc
  refine ⟨pre, e, w0, inv0, Sub.Kept.src_prefix src split, sel, rip, ?_, ?_⟩
  · rw [st, capture_get]
  · rw [cnt, capture_get]

/-- A nonempty memset region lies in the gate BSS: the five CALLs' arguments. -/
theorem memset_region_bss {h s w start count byte} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (entry : Control.MemsetEntry h start count byte) (pos : 0 < count) :
    0x408000 ≤ start ∧ start + count ≤ 0x554728 := by
  obtain ⟨_, e, _, inv0, src0, sel, pc, st, cnt⟩ := entry_state inv src entry
  have dx := rdx_entry inv0 src0 sel pc
  rw [st, cnt]
  rcases rdi_entry inv0 src0 sel pc with di | di | di <;> rw [di] <;> omega

/-! ## memset's prologue -/

/-- No run of PID 1 at memset's return along the edges. -/
def Quiet (l : List Edge) : Prop :=
  ∀ edge ∈ l, ∀ d, edge.decision = .run d → edge.before.external.current = some pid1 →
    edge.before.RIP.toNat ≠ ReleasePC.memsetRet

/-- `MemsetEntry` across edges none of which runs PID 1 at memset's return. -/
theorem entry_extend {h more : List Edge} {start count byte}
    (old : Control.MemsetEntry h start count byte) (off : Quiet more) :
    Control.MemsetEntry (h ++ more) start count byte := by
  obtain ⟨pre, e, tail, ctx, split, c1, c2, c3, c4, c5, c6, c7, offOld⟩ := old
  refine ⟨pre, e, tail ++ more, ctx, by rw [split]; simp, c1, c2, c3, c4, c5, c6, c7, ?_⟩
  intro edge mem d run cur
  rcases List.mem_append.mp mem with o | n
  · exact offOld edge o d run cur
  · exact off edge n d run cur

/-- No measured SYSCALL lies in the spans. -/
def noSyscallIn (l : List Span) : Bool :=
  l.all fun p => Coverage.syscallRows.all fun q => !(decide (p.lo ≤ q.1) && decide (q.1 ≤ p.hi))

/-- PID 1's one step from `a` into `q`. -/
def gap (a q : Nat) : Row where
  anchors := [Span.at a]
  live := [Span.at q]

theorem reg_of {s x : KernelState}
    (cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture x)
    (reg : X86.Syntax.Reg) : s.regValue reg = x.regValue reg := by
  rw [← capture_get, cap, capture_get]

/-- PID 1's context at a selected state at `q` is the one its last step from `a` left, when only `a`
steps into `q` (`gap a q`) and `row` steps off `q` to `nxt`: along the later edges PID 1 does not
run and carries no call (`RepStos.source_context`, at any state with source facts). -/
theorem back {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) {a q nxt : Nat} (closed : (gap a q).closed = true)
    (arow row : GateEffectSite) (pcA : arow.pc.toNat = a) (toQ : ∀ t, (arow.effect t).rip.toNat = q)
    (atQ : row.pc.toNat = q) (out : ∀ t, (row.effect t).rip.toNat = nxt) (ne : nxt ≠ q)
    (neA : nxt ≠ a) (reachedNxt : ReleasePC.reached nxt = true)
    (free : noSyscallIn ((gap a q).live ++ (gap a q).anchors) = true)
    (qRet : q ≠ ReleasePC.memsetRet) (aRet : a ≠ ReleasePC.memsetRet) (at_ : s.RIP.toNat = q) :
    ∃ (h0 : List Edge) (e0 : Edge) (rest : List Edge) (i0 : StepInputs) (w0 : Cursor),
      h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧ SourceFacts h0 e0.before ∧
      Control.selected e0.before ∧ e0.decision = .run i0 ∧ e0.before.RIP = arow.pc ∧
      e0.before.RIP.toNat = a ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (arow.effect (attemptState e0.before i0.bits)).Holds e0.before e0.after ∧
      Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after ∧
      Quiet (e0 :: rest) := by
  subst pcA
  have holds := Sub.Kept.Row.holds_regs_src (gap arow.pc.toNat q) closed (by simp [gap]) rfl
    (by simp [gap]) inv src
  have onQ : onSpan h (Machine.ThreadContext.capture s) (Span.at q) :=
    ⟨by change q ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ q; omega, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anchd, _, _, stay, _⟩ :=
    holds _ (Sub.Kept.here_capture on) ⟨_, List.mem_singleton_self _, onQ⟩
  obtain ⟨sp, amem, aon⟩ := Sub.SealSite.Plain.anchored_plain rfl anchd
  obtain rfl := List.mem_singleton.mp amem
  have pc0 : e0.before.RIP.toNat = arow.pc.toNat := anchor_pc rfl aon
  have ip0 : e0.before.RIP = arow.pc := BitVec.eq_of_toNat_eq pc0
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events := by
    have st := Sub.SealSite.Plain.reached_edge inv.reached e0 (by rw [eq]; simp)
    rwa [dec] at st
  obtain ⟨eff0, ext0⟩ := arow.step inv0.endpoint.refined.machine sel0 ip0 step0
  have selU0 : Control.selected e0.after := by
    unfold Control.selected; rw [ext0]; exact sel0
  have quiet : Quiet (e0 :: rest) := by
    intro edge mem d dd cur atRet
    rcases List.mem_cons.mp mem with same | inRest
    · rw [same] at atRet
      exact aRet (pc0.symm.trans atRet)
    · obtain ⟨pre, post, cut⟩ := List.append_of_mem inRest
      have stE := Sub.SealSite.Plain.reached_edge inv.reached edge (by rw [eq, cut]; simp)
      rw [dd] at stE
      have selE := run_selected cur stE
      obtain ⟨p, pmem, plo, phi, _⟩ := stay pre edge post cut _ (Sub.Kept.here_capture selE)
        (by change ReleasePC.reached edge.before.RIP.toNat = true; rw [atRet]; decide +kernel)
      change p.lo ≤ edge.before.RIP.toNat at plo
      change edge.before.RIP.toNat ≤ p.hi at phi
      rw [atRet] at plo phi
      simp only [gap, List.mem_append, List.mem_singleton] at pmem
      rcases pmem with rfl | rfl
      · exact qRet (Nat.le_antisymm plo phi)
      · exact aRet (Nat.le_antisymm plo phi)
  refine ⟨h0, e0, rest, i0, w0, eq, inv0, Sub.Kept.src_prefix src eq, sel0, dec, ip0, pc0, step0,
    eff0, ?_, quiet⟩
  subst eq
  let J : KernelState → Prop := fun x =>
    (∀ v, Here x v → v = Machine.ThreadContext.capture e0.after) ∨
      (Control.selected x ∧ x.RIP.toNat = nxt)
  have walk : J s := by
    refine Sub.SealSite.Plain.carried_along (J := J) rest h0 e0 inv
      (.inl fun v here => Sub.Kept.here_selected selU0 here) ?_
    intro a' x b cut w0' w1' ia ib jx
    have split : h0 ++ e0 :: rest = (h0 ++ e0 :: a') ++ x :: b := by rw [cut]; simp
    have parts := Sub.Kept.past_of_src src split
    have stepX := Sub.SealSite.Plain.reached_edge inv.reached x (by rw [split]; simp)
    have stayX := stay a' x b cut
    rcases jx with same | ⟨selX, pcX⟩
    · by_cases own : ∃ j, x.decision = .run j ∧ Control.selected x.before
      · obtain ⟨j, dj, selX⟩ := own
        have cap := same _ (Sub.Kept.here_capture selX)
        have pcq : x.before.RIP.toNat = q := by
          have e := congrArg (·.RIP) cap
          change x.before.RIP = e0.after.RIP at e
          rw [e, eff0.rip]; exact toQ _
        rw [dj] at stepX
        obtain ⟨effX, extX⟩ := row.step ia.endpoint.refined.machine selX
          (BitVec.eq_of_toNat_eq (x := x.before.RIP) (y := row.pc) (by rw [pcq, atQ])) stepX
        refine .inr ⟨by unfold Control.selected; rw [extX]; exact selX, ?_⟩
        rw [effX.rip]; exact out _
      · have notOwn : ∀ j, x.decision = .run j → ¬ Control.selected x.before :=
          fun j dj sel => own ⟨j, dj, sel⟩
        have freeX : ∀ task entry, x.before.external.task? pid1 = some task →
            ¬ Coverage.Carries task.phase entry := by
          intro task entry found carries
          obtain ⟨pc, rip, regs, _, _⟩ :=
            Sub.Pid1Stack.measured_of_carries parts.machine found carries
          have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
            change entry.returnPoint.rip - (2 : BitVec 64) = pc
            rw [rip]
            exact BitVec.add_sub_cancel _ _
          obtain ⟨p, mem, lo, hi, _⟩ := stayX _ (.inr ⟨task, entry, found, carries, rfl⟩)
            (by rw [issue]; exact Sub.SealSite.Plain.row_reached regs.row)
          rw [issue] at lo hi
          have none := List.all_eq_true.mp (List.all_eq_true.mp free p mem) _ regs.row
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at none
          rcases none with n | n <;> exact n (by assumption)
        obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers ia parts.machine
          stepX notOwn
        refine .inl fun v here => same v ?_
        rcases here with shown | ⟨task, entry, found, carries, rfl⟩
        · rcases frame.visible v shown with prev | ⟨old, entry, _, was, carries, _⟩
          · exact .inl prev
          · exact (freeX old entry was carries).elim
        · obtain ⟨old, was, carries'⟩ := frame.carries task entry found carries
          exact (freeX old entry was carries').elim
    · exfalso
      obtain ⟨p, mem, lo, hi, _⟩ := stayX _ (Sub.Kept.here_capture selX)
        (by change ReleasePC.reached x.before.RIP.toNat = true; rw [pcX]; exact reachedNxt)
      change p.lo ≤ x.before.RIP.toNat at lo
      change x.before.RIP.toNat ≤ p.hi at hi
      rw [pcX] at lo hi
      simp only [gap, List.mem_append, List.mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact ne (Nat.le_antisymm hi lo)
      · exact neA (Nat.le_antisymm hi lo)
  rcases walk with same | ⟨_, pcN⟩
  · exact same _ (Sub.Kept.here_capture on)
  · exact absurd (pcN.symm.trans at_) ne

set_option maxRecDepth 65536 in
theorem gap_d3 : (gap 0x4066d0 0x4066d3).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_d6 : (gap 0x4066d3 0x4066d6).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_da : (gap 0x4066d6 0x4066da).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_e4 : (gap 0x4066da 0x4066e4).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_e8 : (gap 0x4066e4 0x4066e8).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_ea : (gap 0x4066e8 0x4066ea).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_ec : (gap 0x4066ea 0x4066ec).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_ef : (gap 0x4066ec 0x4066ef).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_f2 : (gap 0x4066ef 0x4066f2).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_f6 : (gap 0x4066f2 0x4066f6).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_f9 : (gap 0x4066f6 0x4066f9).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_fc : (gap 0x4066f9 0x4066fc).closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem gap_00 : (gap 0x4066fc 0x406700).closed = true := by decide +kernel

/-- From `imul` on: the destination in `rdi` and `rdx`, and the fill pattern in `rax`. -/
def Base (x : KernelState) (D S : BitVec 64) : Prop :=
  x.regValue .rdi = D ∧ x.regValue .rdx = D ∧
    (x.regValue .rax).toNat = 0x0101010101010101 * (S.toNat % 256)

theorem Base.move {s x y : KernelState} {D S : BitVec 64} (b : Base y D S)
    (keep : ∀ reg : X86.Syntax.Reg, reg = .rdi ∨ reg = .rdx ∨ reg = .rax →
      x.regValue reg = y.regValue reg)
    (cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture x) : Base s D S := by
  obtain ⟨di, dx, ax⟩ := b
  refine ⟨?_, ?_, ?_⟩
  · rw [reg_of cap, keep _ (.inl rfl), di]
  · rw [reg_of cap, keep _ (.inr (.inl rfl)), dx]
  · rw [reg_of cap, keep _ (.inr (.inr rfl)), ax]

theorem cond2 (f : StatusFlags) : condHolds 2 f = f.CF := by
  cases f; rfl

/-- At `mov %rdi,%rdx`: the entry edge, its arguments, and `r8 = rdx`. -/
theorem at_d3 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066d3) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      s.regValue .rdi = D ∧ s.regValue .r8 = N ∧ s.regValue .rsi = S := by
  obtain ⟨h0, e0, rest, i0, _, eq, inv0, _, sel0, dec, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066d0) (q := 0x4066d3) (nxt := 0x4066d6) inv src on gap_d3 F4066d0.row4066d0
      F4066d0.row4066d3 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  have keep := Sub.Kept.RegRows.R4066d0.reg4066d0 inv0 sel0 pc0 step0
  have wr : e0.after.regValue .r8 = e0.before.regValue .rdx := eff.writes
  refine ⟨e0.before.regValue .rdi, e0.before.regValue .rdx, e0.before.regValue .rsi, ?_,
    by rw [reg_of cap, keep .rdi (by decide)], by rw [reg_of cap, wr],
    by rw [reg_of cap, keep .rsi (by decide)]⟩
  exact ⟨h0, e0, rest, Machine.ThreadContext.capture e0.before, eq,
    Control.activeContext sel0.1 sel0.2, pc0, ⟨i0, dec⟩, sel0.1, by rw [capture_get],
    by rw [capture_get], by rw [capture_get], fun edge mem => quiet edge (List.mem_cons_of_mem _ mem)⟩

/-- At `movzbl %sil,%ecx`: `rdx` is the destination too. -/
theorem at_d6 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066d6) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      s.regValue .rdi = D ∧ s.regValue .rdx = D ∧ s.regValue .r8 = N ∧ s.regValue .rsi = S := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066d3) (q := 0x4066d6) (nxt := 0x4066da) inv src on gap_d6 F4066d0.row4066d3
      F4066d0.row4066d6 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, di, r8, si⟩ := at_d3 inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066d3 inv0 sel0 pc0 step0
  have wr : e0.after.regValue .rdx = e0.before.regValue .rdi := eff.writes
  exact ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    by rw [reg_of cap, keep .rdi (by decide), di], by rw [reg_of cap, wr, di],
    by rw [reg_of cap, keep .r8 (by decide), r8], by rw [reg_of cap, keep .rsi (by decide), si]⟩

/-- At `movabs`: `rcx` is the fill byte. -/
theorem at_da {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066da) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      s.regValue .rdi = D ∧ s.regValue .rdx = D ∧ s.regValue .r8 = N ∧
      (s.regValue .rcx).toNat = S.toNat % 256 := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066d6) (q := 0x4066da) (nxt := 0x4066e4) inv src on gap_da F4066d0.row4066d6
      F4066d0.row4066da rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, di, dx, r8, si⟩ := at_d6 inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066d6 inv0 sel0 pc0 step0
  have wr : e0.after.regValue .rcx = _ := eff.writes
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    by rw [reg_of cap, keep .rdi (by decide), di], by rw [reg_of cap, keep .rdx (by decide), dx],
    by rw [reg_of cap, keep .r8 (by decide), r8], ?_⟩
  rw [reg_of cap, wr]
  show (((e0.before.regValue .rsi).setWidth 8).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← si]
  omega

/-- At `imul`: `rax` is the ones pattern. -/
theorem at_e4 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066e4) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      s.regValue .rdi = D ∧ s.regValue .rdx = D ∧ s.regValue .r8 = N ∧
      (s.regValue .rcx).toNat = S.toNat % 256 ∧ s.regValue .rax = 0x0101010101010101 := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066da) (q := 0x4066e4) (nxt := 0x4066e8) inv src on gap_e4 F4066d0.row4066da
      F4066d0.row4066e4 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, di, dx, r8, cx⟩ := at_da inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066da inv0 sel0 pc0 step0
  have wr : e0.after.regValue .rax = 0x0101010101010101 := by
    have e : e0.after.regValue .rax = _ := eff.writes
    exact e.trans rfl
  exact ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    by rw [reg_of cap, keep .rdi (by decide), di], by rw [reg_of cap, keep .rdx (by decide), dx],
    by rw [reg_of cap, keep .r8 (by decide), r8], by rw [reg_of cap, keep .rcx (by decide), cx],
    by rw [reg_of cap, wr]⟩

/-- At `mov %edx,%ecx`: the fill pattern. -/
theorem at_e8 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066e8) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066e4) (q := 0x4066e8) (nxt := 0x4066ea) inv src on gap_e8 F4066d0.row4066e4
      F4066d0.row4066e8 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, di, dx, r8, cx, ax⟩ := at_e4 inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066e4 inv0 sel0 pc0 step0
  have prod : e0.after.regValue .rax = BitVec.ofInt 64
      ((e0.before.regValue .rax).toInt * (e0.before.regValue .rcx).toInt) := by
    have e : e0.after.regValue .rax = _ := eff.writes
    exact e.trans rfl
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    ⟨by rw [reg_of cap, keep .rdi (by decide), di], by rw [reg_of cap, keep .rdx (by decide), dx], ?_⟩,
    by rw [reg_of cap, keep .r8 (by decide), r8]⟩
  have lt : (e0.before.regValue .rcx).toNat < 256 := by rw [cx]; omega
  have hx : (e0.before.regValue .rcx).toInt = ((e0.before.regValue .rcx).toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hk : (0x0101010101010101 : BitVec 64).toInt = ((0x0101010101010101 : Nat) : Int) := by
    decide
  rw [reg_of cap, prod, ax, hx, hk, BitVec.toNat_ofInt, ← Int.natCast_mul]
  have small : 0x0101010101010101 * (e0.before.regValue .rcx).toNat < 2^64 := by omega
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt small, cx]

/-- One of `neg %ecx`, `and $7,%ecx` and `cmp %rcx,%r8`: only `rcx` (and the flags) change. -/
theorem at_rcx {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) {a q nxt : Nat} (closed : (gap a q).closed = true)
    (arow row : GateEffectSite) (pcA : arow.pc.toNat = a) (toQ : ∀ t, (arow.effect t).rip.toNat = q)
    (atQ : row.pc.toNat = q) (out : ∀ t, (row.effect t).rip.toNat = nxt) (ne : nxt ≠ q)
    (neA : nxt ≠ a) (reachedNxt : ReleasePC.reached nxt = true)
    (free : noSyscallIn ((gap a q).live ++ (gap a q).anchors) = true)
    (qRet : q ≠ ReleasePC.memsetRet) (aRet : a ≠ ReleasePC.memsetRet)
    (keeps : Sub.Kept.RegSpec a [.rcx])
    (prev : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP.toNat = a → ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
        Base s D S ∧ s.regValue .r8 = N)
    (at_ : s.RIP.toNat = q) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, _, cap, quiet⟩ :=
    back inv src on closed arow row pcA toQ atQ out ne neA reachedNxt free qRet aRet at_
  obtain ⟨D, N, S, entry, base, r8⟩ := prev inv0 src0 sel0 pc0
  have keep := keeps inv0 sel0 pc0 step0
  exact ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    base.move (fun reg m => keep reg (by rcases m with rfl | rfl | rfl <;> decide)) cap,
    by rw [reg_of cap, keep .r8 (by decide), r8]⟩

theorem at_ea {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066ea) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N :=
  at_rcx (a := 0x4066e8) (q := 0x4066ea) (nxt := 0x4066ec) inv src on gap_ea F4066d0.row4066e8
    F4066d0.row4066ea rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    Sub.Kept.RegRows.R4066d0.reg4066e8 at_e8 pc

theorem at_ec {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066ec) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N :=
  at_rcx (a := 0x4066ea) (q := 0x4066ec) (nxt := 0x4066ef) inv src on gap_ec F4066d0.row4066ea
    F4066d0.row4066ec rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    Sub.Kept.RegRows.R4066d0.reg4066ea at_ea pc

theorem at_ef {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066ef) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N :=
  at_rcx (a := 0x4066ec) (q := 0x4066ef) (nxt := 0x4066f2) inv src on gap_ef F4066d0.row4066ec
    F4066d0.row4066ef rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    Sub.Kept.RegRows.R4066d0.reg4066ec at_ec pc

/-- At `cmovb %r8,%rcx`: the carry of `cmp %rcx,%r8`. -/
theorem at_f2 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066f2) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = decide (N.toNat < (s.regValue .rcx).toNat) := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066ef) (q := 0x4066f2) (nxt := 0x4066f6) inv src on gap_f2 F4066d0.row4066ef
      F4066d0.row4066f2 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, base, r8⟩ := at_ef inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066ef inv0 sel0 pc0 step0
  have cf : (StatusFlags.ofRFLAGS e0.after.RFLAGS).CF =
      decide ((e0.before.regValue .r8).toNat < (e0.before.regValue .rcx).toNat) := eff.flags.1
  have fl : s.RFLAGS = e0.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cap
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    base.move (fun reg _ => keep reg (by simp)) cap, by rw [reg_of cap, keep .r8 (by simp), r8], ?_⟩
  rw [fl, cf, r8, reg_of cap .rcx, keep .rcx (by simp)]

/-- At `sub %rcx,%r8`: the head length is at most the count. -/
theorem at_f6 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066f6) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ s.regValue .r8 = N ∧ (s.regValue .rcx).toNat ≤ N.toNat := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066f2) (q := 0x4066f6) (nxt := 0x4066f9) inv src on gap_f6 F4066d0.row4066f2
      F4066d0.row4066f6 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, base, r8, cf⟩ := at_f2 inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066f2 inv0 sel0 pc0 step0
  have val := eff.writes
  change e0.after.regValue .rcx = (if condHolds 2 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
    e0.before.regValue .r8 else e0.before.regValue .rcx) at val
  rw [cond2, cf, r8] at val
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    base.move (fun reg m => keep reg (by rcases m with rfl | rfl | rfl <;> decide)) cap,
    by rw [reg_of cap, keep .r8 (by decide), r8], ?_⟩
  rw [reg_of cap, val]
  split
  · exact Nat.le_refl _
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    omega

/-- At `mov %r8,%rsi`: the head length and the rest. -/
theorem at_f9 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066f9) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ (s.regValue .rcx).toNat + (s.regValue .r8).toNat = N.toNat := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066f6) (q := 0x4066f9) (nxt := 0x4066fc) inv src on gap_f9 F4066d0.row4066f6
      F4066d0.row4066f9 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, base, r8, le⟩ := at_f6 inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066f6 inv0 sel0 pc0 step0
  have wr : e0.after.regValue .r8 = e0.before.regValue .r8 - e0.before.regValue .rcx := eff.writes
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    base.move (fun reg m => keep reg (by rcases m with rfl | rfl | rfl <;> decide)) cap, ?_⟩
  rw [reg_of cap .rcx, reg_of cap .r8, keep .rcx (by decide), wr,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, r8]; exact le), r8]
  omega

/-- At `shr $3,%rsi`: `rsi` is the rest. -/
theorem at_fc {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4066fc) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧ (s.regValue .rcx).toNat + (s.regValue .r8).toNat = N.toNat ∧
      s.regValue .rsi = s.regValue .r8 := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066f9) (q := 0x4066fc) (nxt := 0x406700) inv src on gap_fc F4066d0.row4066f9
      F4066d0.row4066fc rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, base, sum⟩ := at_f9 inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066f9 inv0 sel0 pc0 step0
  have wr : e0.after.regValue .rsi = e0.before.regValue .r8 := eff.writes
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    base.move (fun reg m => keep reg (by rcases m with rfl | rfl | rfl <;> decide)) cap, ?_, ?_⟩
  · rw [reg_of cap .rcx, reg_of cap .r8, keep .rcx (by decide), keep .r8 (by decide)]
    exact sum
  · rw [reg_of cap .rsi, reg_of cap .r8, wr, keep .r8 (by decide)]

/-- At `and $7,%r8d`: the head, the words and the rest. -/
theorem at_00 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x406700) :
    ∃ D N S : BitVec 64, Control.MemsetEntry h D.toNat N.toNat S.toNat.toUInt8 ∧
      Base s D S ∧
      (s.regValue .rcx).toNat + 8 * (s.regValue .rsi).toNat + (s.regValue .r8).toNat % 8 =
        N.toNat := by
  obtain ⟨_, e0, _, _, _, eq, inv0, src0, sel0, _, _, pc0, step0, eff, cap, quiet⟩ :=
    back (a := 0x4066fc) (q := 0x406700) (nxt := 0x406704) inv src on gap_00 F4066d0.row4066fc
      F4066d0.row406700 rfl (fun _ => rfl) rfl (fun _ => rfl) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) pc
  obtain ⟨D, N, S, entry, base, sum, si⟩ := at_fc inv0 src0 sel0 pc0
  have keep := Sub.Kept.RegRows.R4066d0.reg4066fc inv0 sel0 pc0 step0
  have wr : e0.after.regValue .rsi = e0.before.regValue .rsi >>> 3 := eff.writes
  refine ⟨D, N, S, by rw [eq]; exact entry_extend entry quiet,
    base.move (fun reg m => keep reg (by rcases m with rfl | rfl | rfl <;> decide)) cap, ?_⟩
  rw [reg_of cap .rcx, reg_of cap .rsi, reg_of cap .r8, keep .rcx (by decide), keep .r8 (by decide),
    wr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, si]
  omega

set_option maxRecDepth 65536 in
theorem rows_04 : All.allEntries.all (notInto [0x406700, 0x406704] [0x406704]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem conts_04 : All.allEntries.all (contNotInto [0x406704]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem ones_byte : ∀ c < 256, ((0x0101010101010101 * c) / 256 ^ 0).toUInt8 = c.toUInt8 := by
  decide +kernel

theorem toNat_low3 (x : BitVec 64) :
    (((x.setWidth 32) &&& 7).setWidth 64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  have : (7 : BitVec 32).toNat = 2 ^ 3 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have lt : x.toNat % 2 ^ 32 % 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt lt, Nat.mod_mod_of_dvd _ (by decide)]

theorem toUInt8_mod (n : Nat) : (n % 256).toUInt8 = n.toUInt8 := by
  apply UInt8.toNat.inj
  simp

/-- Entry into memset's head `rep stosb`, from `and $7,%r8d` at `0x406700`: the region is the
entry's `[rdi, rdi + rdx)` (`at_00`), in the gate BSS when nonempty (`memset_region_bss`). -/
theorem stos_entry_memsetHead {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x406704)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have pcU : u.RIP.toNat = 0x406704 := by rw [pc]; rfl
  have ipN : s.RIP.toNat = 0x406700 := by
    have m := r.prev_of_into rows_04 conts_04 (by rw [pcU]; exact List.mem_singleton_self _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with e | e
    · exact e
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [e, pcU])) enter
  have ip : s.RIP = 0x406700 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  obtain ⟨D, N, S, entry, ⟨di, dx, ax⟩, sum⟩ := at_00 r.inv r.src r.on ipN
  obtain ⟨eff, _⟩ := F4066d0.row406700.step r.inv.endpoint.refined.machine r.on ip r.step
  have keep := Sub.Kept.RegRows.R4066d0.reg406700 r.inv r.on ipN r.step
  have r8U : (u.regValue .r8).toNat = (s.regValue .r8).toNat % 8 := by
    have w : u.regValue .r8 = ((s.regValue .r8).setWidth 32 &&& 7).setWidth 64 := eff.writes
    rw [w, toNat_low3]
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W4066d0.write406700 r.inv r.on ip r.step).1 a id
  have entryU : Control.MemsetEntry (h ++ [⟨s,.run i,u,[]⟩]) D.toNat N.toNat S.toNat.toUInt8 :=
    entry_extend entry (by
      intro edge mem _ _ _
      rw [List.mem_singleton.mp mem]
      change s.RIP.toNat ≠ _
      rw [ipN]; decide)
  have bss : 0 < N.toNat → 0x408000 ≤ D.toNat ∧ D.toNat + N.toNat ≤ 0x554728 :=
    fun pos => memset_region_bss r.inv r.src entry pos
  have diU : u.regValue .rdi = D := by rw [keep .rdi (by decide), di]
  have dxU : u.regValue .rdx = D := by rw [keep .rdx (by decide), dx]
  have axU : u.regValue .rax = s.regValue .rax := keep .rax (by decide)
  have cxU : u.regValue .rcx = s.regValue .rcx := keep .rcx (by decide)
  have siU : u.regValue .rsi = s.regValue .rsi := keep .rsi (by decide)
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  have reads : ∀ a, D.toNat ≤ a → a < D.toNat + N.toNat → (Control.gateByte u a).isSome = true := by
    intro a lo hi
    obtain ⟨blo, bhi⟩ := bss (by omega)
    rw [same]
    exact r.inv.endpoint.refined.machine.images.gateBssReadable found (by omega) (by omega)
  have remU : Control.stosRemaining (Machine.ThreadContext.capture u) =
      (u.regValue .rcx).toNat + 8 * (u.regValue .rsi).toNat + (u.regValue .r8).toNat := by
    unfold Control.stosRemaining
    simp only [show (Machine.ThreadContext.capture u).RIP.toNat = 0x406704 from pcU]
    rfl
  refine ⟨D.toNat, N.toNat, S.toNat.toUInt8, ⟨.inr (.inr ⟨?_, ?_, entryU⟩), ?_,
    r.target.pid1Ctx.df r.after, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change u.RIP.toNat ∈ _
    rw [pcU]; decide
  · change D.toNat = (u.regValue .rdx).toNat
    rw [dxU]
  · rintro (e | ⟨site, e⟩)
    · change u.RIP.toNat = _ at e
      rw [pcU] at e; exact absurd e (by decide)
    · have n := congrArg BitVec.toNat e
      change u.RIP.toNat = _ at n
      rw [pcU] at n; cases site <;> exact absurd n (by decide)
  · intro j lt
    change j < Control.stosWidth u.RIP.toNat at lt
    rw [pcU] at lt
    change j < 1 at lt
    obtain rfl : j = 0 := by omega
    change ((u.regValue .rax).toNat / 256 ^ 0).toUInt8 = _
    rw [axU, ax, ones_byte _ (Nat.mod_lt _ (by decide)), toUInt8_mod]
  · change D.toNat ≤ (u.regValue .rdi).toNat
    rw [diU]
    exact Nat.le_refl _
  · change (u.regValue .rdi).toNat + _ = _
    rw [remU, diU, cxU, siU, r8U]
    omega
  · rcases Nat.eq_zero_or_pos N.toNat with z | p
    · rw [z]; exact D.isLt
    · obtain ⟨_, bhi⟩ := bss p
      omega
  · intro y lo hi
    change (u.regValue .rdi).toNat > y at hi
    rw [diU] at hi
    omega
  · intro posC j lt
    change (u.regValue .rcx).toNat > 0 at posC
    change j < Control.stosWidth u.RIP.toNat at lt
    rw [pcU] at lt
    change j < 1 at lt
    change (Control.gateByte u ((u.regValue .rdi).toNat + j)).isSome = true
    rw [diU]
    rw [cxU] at posC
    exact reads _ (by omega) (by omega)
  · intro a lo hi
    change (u.regValue .rdi).toNat ≤ a at lo
    rw [diU] at lo
    exact reads a lo hi

end MemsetSrc
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
