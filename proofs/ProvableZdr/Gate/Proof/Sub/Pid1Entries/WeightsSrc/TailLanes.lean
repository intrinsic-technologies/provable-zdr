import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.TailRows
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P08
import ProvableZdr.Gate.Census.Rows.F4011a0P18

/-! # From main's `jne` at `0x400e2a` back to the not-last exit at `0x403221`

PID 1 selected at `0x400e2a` with the `jne` taken to `0x40108a` (the scrub-and-record path):

* the `jne` was taken, so ZF is clear: the `cmpb $3` at `0x400e23` saw a state byte other than `3`;
* the `js` at `0x400e1d` fell through, so SF is clear: the `test %rax,%rax` at `0x400e1a` saw a
  non-negative `rax`;
* the four tail rows (`TailRows`) carry `rax` and the record bytes `Q4` back through main's body
  wipe, `record_phase`'s image wipe and `gate_phase`'s epilogue to the result store: `-1` at
  `0x4057dd` is excluded by the sign, so it is `0` at `0x402bd8`, reached from the not-last exit
  (`jne` at `0x403221`, taken) or the state-3 store at `0x4032bb`, which the state byte excludes.

`tail_lane` returns the not-last exit edge, the bytes `Q4` at `s` equal to those at its source, and
that no edge from it on completes a PID-1 call. Everything runs on the source facts. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept Pid1Entries.Weights

/-! ## Rows: the last anchor -/

/-- PID 1's own run step that anchors the row. -/
def AnchorRun (r : Row) (g : List Edge) (y : Edge) : Prop :=
  (∃ j, y.decision = .run j) ∧ Control.selected y.before ∧ r.Anchored g y

/-- The last anchor step of a history is unique. -/
theorem last_anchor_unique {r : Row} {A B As Bs : List Edge} {a b : Edge}
    (eq : A ++ a :: As = B ++ b :: Bs)
    (ra : AnchorRun r A a) (la : ∀ pre y post, As = pre ++ y :: post → ¬ AnchorRun r (A ++ a :: pre) y)
    (rb : AnchorRun r B b) (lb : ∀ pre y post, Bs = pre ++ y :: post → ¬ AnchorRun r (B ++ b :: pre) y) :
    A = B ∧ a = b := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hB, hrest⟩ | ⟨c', hA, hrest⟩
  · rcases a' with _ | ⟨c, cs⟩
    · rw [List.append_nil] at hB
      rw [List.nil_append] at hrest
      exact ⟨hB.symm, (List.cons.inj hrest).1⟩
    · rw [List.cons_append] at hrest
      obtain ⟨hac, hAs⟩ := List.cons.inj hrest
      exact (la cs b Bs hAs (by rw [hac, ← hB]; exact rb)).elim
  · rcases c' with _ | ⟨c, cs⟩
    · rw [List.append_nil] at hA
      rw [List.nil_append] at hrest
      exact ⟨hA, (List.cons.inj hrest).1.symm⟩
    · rw [List.cons_append] at hrest
      obtain ⟨hbc, hBs⟩ := List.cons.inj hrest
      exact (lb cs a As hBs (by rw [hbc, ← hA]; exact ra)).elim

/-- Two `Since` facts of one row, at `s` and at the source of an earlier edge `x`, share their
anchor when neither `x` nor a later edge is an anchor step: the registers agree, and the row's
bytes at `s` are those at `x`'s source. -/
theorem since_back {r : Row} {h : List Edge} {s : KernelState} {val val' : X86.Syntax.Reg → BitVec 64}
    {pre post : List Edge} {x : Edge} (split : h = pre ++ x :: post)
    (now : r.Since h s val) (old : r.Since pre x.before val')
    (fresh : ∀ y ∈ x :: post, ∀ g, ¬ AnchorRun r g y) :
    (∀ reg ∈ r.regs, val reg = val' reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte x.before a) := by
  obtain ⟨h0, e0, _, rest, i, eq0, _, dec0, sel0, anch0, regs0, bytes0, _, last0⟩ := now
  obtain ⟨h1, e1, _, rest1, i1, eq1, _, dec1, sel1, anch1, regs1, bytes1, _, last1⟩ := old
  have whole : h0 ++ e0 :: rest = h1 ++ e1 :: (rest1 ++ x :: post) := by
    rw [← eq0, split, eq1]; simp
  have lastA : ∀ pre' y post', rest = pre' ++ y :: post' → ¬ AnchorRun r (h0 ++ e0 :: pre') y := by
    rintro pre' y post' e ⟨⟨j, d⟩, sl, an⟩
    exact last0 pre' y post' j e d sl an
  have lastB : ∀ pre' y post', rest1 ++ x :: post = pre' ++ y :: post' →
      ¬ AnchorRun r (h1 ++ e1 :: pre') y := by
    intro pre' y post' e ar
    rcases List.append_eq_append_iff.mp e with ⟨a', _, ht⟩ | ⟨c', hr, ht⟩
    · have mem : y ∈ x :: post := by rw [ht]; exact List.mem_append_right _ List.mem_cons_self
      exact fresh y mem _ ar
    · rcases c' with _ | ⟨c, cs⟩
      · rw [List.nil_append] at ht
        have mem : y ∈ x :: post := by rw [(List.cons.inj ht).1]; exact List.mem_cons_self
        exact fresh y mem _ ar
      · rw [List.cons_append] at ht
        obtain ⟨hyc, _⟩ := List.cons.inj ht
        obtain ⟨⟨j, d⟩, sl, an⟩ := ar
        exact last1 pre' y cs j (by rw [hr, hyc]) d sl an
  obtain ⟨_, he⟩ := last_anchor_unique whole ⟨⟨i, dec0⟩, sel0, anch0⟩ lastA
    ⟨⟨i1, dec1⟩, sel1, anch1⟩ lastB
  subst he
  refine ⟨fun reg mem => (regs0 reg mem).trans (regs1 reg mem).symm, fun a q => ?_⟩
  exact (bytes0 a q).trans (bytes1 a q).symm

/-- The anchor span of an anchor step, for a row with no `returns`. -/
theorem anchor_on {r : Row} (noRet : r.returns = []) {h0 : List Edge} {e0 : Edge}
    (anch : r.Anchored h0 e0) : ∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
  rcases anch with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · exact ⟨p, mem, on⟩
  · rw [noRet] at mem; cases mem

theorem pc_of_on {h0 : List Edge} {s : KernelState} {a : Nat} {ch : List Nat}
    (on : onSpan h0 (ThreadContext.capture s) (Span.at a ch)) (small : a < 2 ^ 64 := by decide) :
    s.RIP = BitVec.ofNat 64 a := by
  have t : s.RIP.toNat = a := (rip_of_on on).1
  exact BitVec.eq_of_toNat_eq (by rw [t]; simp [Nat.mod_eq_of_lt small])

/-- No span of the list holds `pc`. -/
theorem not_on_all {ps : List Span} {pc : Nat}
    (off : ps.all (fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true)
    {h0 : List Edge} {ctx : ThreadContext} (ip : ctx.RIP.toNat = pc) :
    ¬ ∃ p ∈ ps, onSpan h0 ctx p := by
  rintro ⟨p, mem, lo, hi, _⟩
  have o := List.all_eq_true.mp off p mem
  rw [ip] at lo hi
  simp [lo, hi] at o

/-- An edge that is no PID-1 instruction is no anchor step. -/
theorem not_anchor_quiet {r : Row} {y : Edge} (q : parentInstruction y = none) (g : List Edge) :
    ¬ AnchorRun r g y := by
  rintro ⟨⟨j, dec⟩, sel, _⟩
  unfold parentInstruction at q
  rw [dec] at q
  simp [sel.1, sel.2] at q

/-- A step at a PC off the anchors is no anchor step. -/
theorem not_anchor_pc {r : Row} (noRet : r.returns = []) {y : Edge} {pc : Nat}
    (ip : y.before.RIP.toNat = pc)
    (off : r.anchors.all (fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true)
    (g : List Edge) : ¬ AnchorRun r g y := by
  rintro ⟨_, _, anch⟩
  exact not_on_all off ip (anchor_on noRet anch)

/-- A context on a single-PC span is on a wider span with a shorter chain. -/
theorem on_of_at {h0 : List Edge} {ctx : ThreadContext} {a : Nat} {ch : List Nat} (p : Span)
    (on : onSpan h0 ctx (Span.at a ch)) (lo : p.lo ≤ a) (hi : a ≤ p.hi) (sub : p.chain <+: ch) :
    onSpan h0 ctx p :=
  ⟨Nat.le_trans lo on.1, Nat.le_trans on.2.1 hi, sub.trans on.2.2⟩

theorem on_live {h : List Edge} {s : KernelState} (p : Span) {pc : Nat} (ip : s.RIP.toNat = pc)
    (lo : p.lo ≤ pc) (hi : pc ≤ p.hi) (ch : p.chain <+: callSites h) :
    onSpan h (ThreadContext.capture s) p :=
  ⟨by show p.lo ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ p.hi; omega, ch⟩

/-! ## Rows: no PID-1 call -/

/-- No PID-1 call completes on a stay whose spans hold no measured SYSCALL (source-facts form of
`Pid1Entries.stay_nocall'`). -/
theorem stay_nocallS {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {hist : List Edge} {s : KernelState} (src : SourceFacts hist s) {h0 : List Edge} {e0 : Edge}
    {rest : List Edge} (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ rest, ∀ c, y.call = some c → c.tid ≠ pid1 := by
  intro y mem c call pid
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have mi : MachineInv y.before := src.prefixMachine y (by rw [split, eq]; simp)
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    Sub.SealSite.call_site_of_machine mi call pid
  have reached := Sub.SealSite.Plain.row_reached row
  obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ here (by rw [rip]; exact reached)
  rw [rip] at lo hi
  have o := List.all_eq_true.mp off _ row
  have onAny : (r.live ++ r.anchors).any
      (fun q => decide (q.lo ≤ pc.toNat) && decide (pc.toNat ≤ q.hi)) = true :=
    List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
  dsimp only at o
  rw [onAny] at o
  exact absurd o (by decide)

/-- A run edge completes no call. -/
theorem no_call_of_run {y : Edge} {i : StepInputs} (run : y.decision = .run i) {c : Call}
    (call : y.call = some c) : False := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩ <;> rw [run] at d <;> cases d

/-- The anchor step and the stay of a `Since` complete no PID-1 call. -/
theorem since_nocall {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {hist : List Edge} {s : KernelState} (src : SourceFacts hist s) {h0 : List Edge} {e0 : Edge}
    {rest : List Edge} {i : StepInputs} (split : hist = h0 ++ e0 :: rest) (dec : e0.decision = .run i)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ e0 :: rest, ∀ c, y.call = some c → c.tid ≠ pid1 := by
  intro y mem c call
  rcases List.mem_cons.mp mem with rfl | m
  · exact (no_call_of_run dec call).elim
  · exact stay_nocallS off src split stay y m c call

set_option maxRecDepth 100000 in
theorem tailRL_off : Coverage.syscallRows.all (fun row =>
    !((tailRL.live ++ tailRL.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tailRT1_off : Coverage.syscallRows.all (fun row =>
    !((tailRT1.live ++ tailRT1.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tailRT2_off : Coverage.syscallRows.all (fun row =>
    !((tailRT2.live ++ tailRT2.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tailRT3_off : Coverage.syscallRows.all (fun row =>
    !((tailRT3.live ++ tailRT3.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by decide +kernel

/-! ## PID 1's previous own step -/

/-- PID 1 selected at `cur`, whose only measured predecessor is `prev`: the history ends with
PID 1's run step at `prev`, then edges that are no PID-1 instruction (`prev_step_bv_src` with the
step and the quiet suffix). -/
theorem back_step {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) {prev cur : BitVec 64} (ip : s.RIP = cur)
    (clear : ProtectedInterior (SlotLoops.prevPath prev cur))
    (single : cur.toNat ∉ ReleasePC.repeatString) (away : cur ≠ 0x400000) :
    ∃ h0 e0 i1 j0 w0, h = h0 ++ e0 :: i1 ∧ Invariant installed h0 e0.before w0 ∧
      e0.decision = .run j0 ∧ Control.selected e0.before ∧ e0.before.RIP = prev ∧
      Engine.step P e0.before (.run j0) = .next e0.after e0.events ∧
      (∀ x ∈ i1, parentInstruction x = none) ∧
      (Control.selected e0.after → ThreadContext.capture s = ThreadContext.capture e0.after) := by
  have pos : parentAt s ((SlotLoops.prevPath prev cur).pc (SlotLoops.prevPath prev cur).steps) :=
    ⟨_, Control.activeContext active.1 active.2, ip⟩
  obtain ⟨pre, suffix, hEq, seq, _⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
      ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.visible_history_of_prior) src.extra.transfers inv clear
    (fun j => by cases j using Fin.cases with
      | zero => exact single
      | succ j => exact j.elim0)
    (fun j hj => by
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact away) pos
  change suffix.filterMap parentInstruction = [prev] at seq
  obtain ⟨i0, e0, i1, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  have q1 : ∀ e ∈ i1, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq0
  have split0 : h = (pre ++ i0) ++ e0 :: i1 := by rw [hEq]; simp
  obtain ⟨j0, dec0, sel0, ip0⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
    ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.parentInstr_source) run0
  obtain ⟨w0, inv0⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
    ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.inv_at_split) inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  refine ⟨pre ++ i0, e0, i1, j0, w0, split0, inv0, dec0, sel0, ip0, dec0 ▸ st0, q1,
    fun selAfter => ?_⟩
  exact (privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
    ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ctx_of_selected_idle) Receive.pid1VisibleKept_closed
    src.prefixMachine inv (back := []) (by rw [List.append_nil]; exact split0) selAfter q1 path0 active

set_option maxRecDepth 16384 in
theorem clear_400e2a : ProtectedInterior (SlotLoops.prevPath 0x400e23 0x400e2a) := by
  unfold ProtectedInterior; decide +kernel
set_option maxRecDepth 16384 in
theorem clear_400e23 : ProtectedInterior (SlotLoops.prevPath 0x400e1d 0x400e23) := by
  unfold ProtectedInterior; decide +kernel
set_option maxRecDepth 16384 in
theorem clear_400e1d : ProtectedInterior (SlotLoops.prevPath 0x400e1a 0x400e1d) := by
  unfold ProtectedInterior; decide +kernel

/-! ## Instruction effects -/

theorem cond5 (f : StatusFlags) : condHolds 5 f = !f.ZF := by cases f; rfl
theorem cond8 (f : StatusFlags) : condHolds 8 f = f.SF := by cases f; rfl

theorem selected_ext {s u : KernelState} (ext : u.external = s.external) (sel : Control.selected s) :
    Control.selected u := by
  unfold Control.selected; rw [ext]; exact sel

/-- A fast census row without stores keeps the kernel data (`Cut.fast_external`). -/
theorem fast_ext {h s i u es} (row : FastEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es)
    (hno : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true := by intro _; rfl) :
    u.external = s.external := by
  obtain ⟨_, ext⟩ := WriteCensus.fastStepExactBacking row m active atPC run
  rw [flatMap_writeBytes_nil (hno _)] at ext
  exact ext

/-- The `cmpb $3` at `0x400e23` stores nothing, and a state byte `3` at its source sets ZF. -/
theorem cmp_byte3 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x400e23)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      (Control.gateByte s 0x5510e0 = some 3 → (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true) := by
  obtain ⟨eff, ext⟩ := plain F400980P1.row400e23 m active ip run (fun _ => rfl)
  refine ⟨ext, fun byte => ?_⟩
  have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external
      ((0x400e23 + BitVec.ofNat 64 7 : BitVec 64) +
        (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34).signExtend 64) 8)
      (3 : BitVec 8))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
  have rel : (0x400e23 + BitVec.ofNat 64 7 : BitVec 64) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34).signExtend 64 = 0x5510e0 := by
    decide +kernel
  rw [rel] at al
  have load := load8 m active (a := 0x5510e0) (by decide) (by decide) byte
  rw [load] at al
  exact (cmp_zf al).mpr (by decide)

/-- Copy of `Pid1Entries.State.gateByte_store_self` (`WriterValues`, whose closure is not
source-local). -/
theorem gateByte_store_self {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) {a : Nat} {v b : UInt8}
    (store : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing [(a, v)]})
    (present : Control.gateByte s a = some b) :
    Control.gateByte u a = some v := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      active.1, task, sid, vm]
  rw [chosen] at store
  unfold Control.gateByte at present ⊢
  rw [store]
  simp only [KernelData.task?] at task present ⊢
  simp only [KernelData.space?] at vm present ⊢
  simp only [task, bind, Option.bind, sid, vm] at present ⊢
  split at present
  · rename_i user
    simp only [user, ↓reduceIte]
    unfold AddressSpace.readByte? at present ⊢
    simp only [Cleanup.applyByteStores, List.foldl_cons, List.foldl_nil,
      LinuxUserProofs.Memory.writeByte, LinuxUserProofs.Memory.location]
    cases res : sp.resolve a with
    | none => simp [res] at present
    | some cell =>
      obtain ⟨mapping, page, off⟩ := cell
      have offEq : off = a % BackingStore.pageSize := by
        simp only [AddressSpace.resolve, Option.bind_eq_some_iff, Option.map_eq_some_iff] at res
        obtain ⟨_, _, _, _, eq⟩ := res
        exact (congrArg (fun x => x.2.2) eq).symm
      have inside : off < BackingStore.pageSize := by
        rw [offEq]; exact Nat.mod_lt _ (by decide)
      simp only [res, Option.map_some, bind, Option.bind] at present ⊢
      split at present
      · rename_i allowed
        simp only [allowed, ↓reduceIte,
          LinuxUserProofs.Memory.read_write _ _ _ _ _ _ inside inside]
      · cases present
  · cases present

/-- The state-3 store at `0x4032bb` with `rbx = 0x44e040` (a copy of `WriterValues.store_state` at
that row). -/
theorem store_state3 {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = F4011a0P08.row4032bb.pc) (run : Engine.step P s (.run i) = .next u es)
    (rbx : s.regValue .rbx = 0x44e040) :
    Control.gateByte u 0x5510e0 = some 3 := by
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := WriteCensus.fastStepExactBacking F4011a0P08.row4032bb m active pc run
  have bytes : ∀ st, (F4011a0P08.row4032bb.effect st).writes.flatMap writeBytes =
      [((WriteCensus.gpr64 st 3 + 0x1030a0 + BitVec.ofNat 64 0).toNat, (3 : UInt8))] :=
    fun _ => rfl
  have reg : WriteCensus.gpr64 (attemptState s i.bits) 3 = 0x44e040 := by
    change s.regValue .rbx = 0x44e040
    exact rbx
  rw [bytes, reg] at ext
  have addr : ((0x44e040 : BitVec 64) + 0x1030a0 + BitVec.ofNat 64 0).toNat = 0x5510e0 := by
    decide
  rw [addr] at ext
  obtain ⟨ref, _, _⟩ := m.user active
  have readable : (Control.gateByte s 0x5510e0).isSome = true :=
    m.images.gateBssReadable (Option.get_mem ref.present) (by decide) (by decide)
  obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp readable
  exact gateByte_store_self m active ext byte

/-! ## The lane -/

/-- The record bytes (`Q4`) as a predicate. -/
def Q4a (a : Nat) : Prop := ∃ p ∈ Q4, p.1 ≤ a ∧ a < p.2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- **The lane back to the not-last exit.** PID 1 selected at `0x400e2a` with the `jne` taken to
`0x40108a`: the history holds PID 1's step at the not-last exit (`jne` at `0x403221`, taken to
`0x402bd8`) under the WEIGHTS chain; the record bytes at `s` are those at its source, and no edge
from it on completes a PID-1 call. -/
theorem tail_lane {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e2a)
    (step : Engine.step P s (.run i) = .next u es) (taken : u.RIP = 0x40108a) :
    ∃ hd ed tl wd i', h = hd ++ ed :: tl ∧ Invariant installed hd ed.before wd ∧
      ed.decision = .run i' ∧ Control.selected ed.before ∧ ed.before.RIP = 0x403221 ∧
      Engine.step P ed.before (.run i') = .next ed.after ed.events ∧ ed.after.RIP = 0x402bd8 ∧
      chain <+: callSites hd ∧
      (∀ a, Q4a a → Control.gateByte s a = Control.gateByte ed.before a) ∧
      (∀ x ∈ ed :: tl, ∀ c, x.call = some c → c.tid ≠ pid1) := by
  have m := inv.endpoint.refined.machine
  -- The `jne` was taken: ZF clear at `s`.
  obtain ⟨_, _, _, target⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x25a) m sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : u.RIP = if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then
      (JumpForm.jcc32 5 0x25a).target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc32 5 0x25a).length) := target
  have zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
    cases c : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false =>
      rw [c, pc, taken] at rip
      exact absurd rip (by decide +kernel)
    | true =>
      rw [cond5] at c
      simpa using c
  -- Back to the `cmpb` at `0x400e23`.
  obtain ⟨h1, e1, i1, j1, w1, split1, inv1, dec1, sel1, ip1, st1, quiet1, cap1⟩ :=
    back_step inv src sel pc clear_400e2a (by decide +kernel) (by decide)
  have src1 : SourceFacts h1 e1.before := src_prefix src split1
  obtain ⟨ext1, byte3⟩ := cmp_byte3 inv1.endpoint.refined.machine sel1 ip1 st1
  have cap1' := cap1 (selected_ext ext1 sel1)
  have not3 : Control.gateByte e1.before 0x5510e0 ≠ some 3 := by
    intro b3
    have z := byte3 b3
    rw [← SlotLoops.flags_of_cap cap1', zf] at z
    cases z
  -- Back to the `js` at `0x400e1d`, which fell through.
  obtain ⟨h2, e2, i2, j2, w2, split2, inv2, dec2, sel2, ip2, st2, quiet2, cap2⟩ :=
    back_step inv1 src1 sel1 ip1 clear_400e23 (by decide +kernel) (by decide)
  have src2 : SourceFacts h2 e2.before := src_prefix src1 split2
  obtain ⟨ext2, _, _, rip2⟩ := Sub.MTruncate.jcc32_exec (p := 0x400e1d) (cc := 8) (d := 0x328)
    (T := 0x40114b) (F := 0x400e23) inv2.endpoint.refined.machine sel2 ip2
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) st2
  have cap2' := cap2 (selected_ext ext2 sel2)
  have at2 : e2.after.RIP = 0x400e23 := (SlotLoops.rip_of_cap cap2').symm.trans ip1
  have sf2 : (StatusFlags.ofRFLAGS e2.before.RFLAGS).SF = false := by
    cases c : condHolds 8 (StatusFlags.ofRFLAGS e2.before.RFLAGS) with
    | false => rw [cond8] at c; exact c
    | true =>
      rw [c] at rip2
      simp only [ite_true] at rip2
      exact absurd (at2.symm.trans rip2) (by decide)
  -- Back to the `test %rax,%rax` at `0x400e1a`: `rax` is non-negative there.
  obtain ⟨h3, e3, i3, j3, w3, split3, inv3, dec3, sel3, ip3, st3, quiet3, cap3⟩ :=
    back_step inv2 src2 sel2 ip2 clear_400e1d (by decide +kernel) (by decide)
  have src3 : SourceFacts h3 e3.before := src_prefix src2 split3
  have m3 := inv3.endpoint.refined.machine
  have sf3 : (StatusFlags.ofRFLAGS e3.after.RFLAGS).SF =
      (e3.before.regValue .rax &&& e3.before.regValue .rax).msb :=
    (F400980P1.row400e1a.step m3 sel3 ip3 st3).1.flags.2.2.2.2.1
  have ext3 : e3.after.external = e3.before.external :=
    (plain F400980P1.row400e1a m3 sel3 ip3 st3 (fun _ => rfl)).2
  have cap3' := cap3 (selected_ext ext3 sel3)
  have msb3 : (e3.before.regValue .rax).msb = false := by
    rw [← SlotLoops.flags_of_cap cap3', sf2, BitVec.and_self] at sf3
    exact sf3.symm
  -- The row `tailRT3` at `s`, at the `cmpb` and at the `test`: one anchor.
  have n1 : e1.before.RIP.toNat = 0x400e23 := by rw [ip1]; rfl
  have n3 : e3.before.RIP.toNat = 0x400e1a := by rw [ip3]; rfl
  have ns : s.RIP.toNat = 0x400e2a := by rw [pc]; rfl
  have S0 := tailRT3_holds inv src (PhaseSrc.ctxOf s) (PhaseSrc.here_of sel)
    ⟨⟨0x400dc3, 0x400e2a, []⟩, by decide, on_live _ ns (by decide) (by decide) List.nil_prefix⟩
  have S1 := tailRT3_holds inv1 src1 (PhaseSrc.ctxOf e1.before) (PhaseSrc.here_of sel1)
    ⟨⟨0x400dc3, 0x400e2a, []⟩, by decide, on_live _ n1 (by decide) (by decide) List.nil_prefix⟩
  have S3 := tailRT3_holds inv3 src3 (PhaseSrc.ctxOf e3.before) (PhaseSrc.here_of sel3)
    ⟨⟨0x400dc3, 0x400e2a, []⟩, by decide, on_live _ n3 (by decide) (by decide) List.nil_prefix⟩
  have offA : ∀ pc' : Nat, pc' ≠ 0x400043 →
      tailRT3.anchors.all (fun p => !(decide (p.lo ≤ pc') && decide (pc' ≤ p.hi))) = true := by
    intro pc' ne
    simp only [tailRT3, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    omega
  have fresh1 : ∀ y ∈ e1 :: i1, ∀ g, ¬ AnchorRun tailRT3 g y := by
    intro y mem g
    rcases List.mem_cons.mp mem with rfl | m'
    · exact not_anchor_pc rfl n1 (offA _ (by decide)) g
    · exact not_anchor_quiet (quiet1 y m') g
  obtain ⟨_, bytes1⟩ := since_back split1 S0 S1 fresh1
  have splitAll : h = h3 ++ e3 :: (i3 ++ e2 :: (i2 ++ e1 :: i1)) := by
    rw [split1, split2, split3]; simp
  have n2 : e2.before.RIP.toNat = 0x400e1d := by rw [ip2]; rfl
  have fresh3 : ∀ y ∈ e3 :: (i3 ++ e2 :: (i2 ++ e1 :: i1)), ∀ g, ¬ AnchorRun tailRT3 g y := by
    intro y mem g
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | m' | rfl | m' | rfl | m'
    · exact not_anchor_pc rfl n3 (offA _ (by decide)) g
    · exact not_anchor_quiet (quiet3 y m') g
    · exact not_anchor_pc rfl n2 (offA _ (by decide)) g
    · exact not_anchor_quiet (quiet2 y m') g
    · exact not_anchor_pc rfl n1 (offA _ (by decide)) g
    · exact not_anchor_quiet (quiet1 y m') g
  obtain ⟨regs3, _⟩ := since_back splitAll S0 S3 fresh3
  have raxS : s.regValue .rax = e3.before.regValue .rax := regs3 .rax (by decide)
  -- Hop 1: `tailRT3`'s anchor, `mov %r11,%rax` at `0x400043`.
  obtain ⟨ha, ea, wa, resta, ia, splitA, invA, decA, selA, anchA, regsA, bytesA, stayA, _⟩ := S0
  obtain ⟨pA, pAm, onA⟩ := anchor_on rfl anchA
  simp only [tailRT3, List.mem_singleton] at pAm
  subst pAm
  have ipA : ea.before.RIP = 0x400043 := pc_of_on onA
  have stepA := PhaseSrc.anchor_step inv splitA decA
  have mA := invA.endpoint.refined.machine
  have movA : ea.after.regValue .rax = ea.before.regValue .r11 :=
    (F400014.row400043.step mA selA ipA stepA).1.writes
  have extA : ea.after.external = ea.before.external :=
    (plain F400014.row400043 mA selA ipA stepA (fun _ => rfl)).2
  have srcA : SourceFacts ha ea.before := src_prefix src splitA
  have raxA : s.regValue .rax = ea.after.regValue .rax := regsA .rax (by decide)
  -- Hop 2: `tailRT2`'s anchor, `mov %rax,%r11` at `0x40002a`.
  obtain ⟨hb, eb, wb, restb, ib, splitB, invB, decB, selB, anchB, regsB, bytesB, stayB, _⟩ :=
    tailRT2_holds invA srcA (PhaseSrc.ctxOf ea.before) (PhaseSrc.here_of selA)
      ⟨⟨0x40002d, 0x400043, [0x400dbe]⟩, by decide,
        on_of_at _ onA (by decide) (by decide) (List.prefix_refl _)⟩
  obtain ⟨pB, pBm, onB⟩ := anchor_on rfl anchB
  simp only [tailRT2, List.mem_singleton] at pBm
  subst pBm
  have ipB : eb.before.RIP = 0x40002a := pc_of_on onB
  have stepB := PhaseSrc.anchor_step invA splitB decB
  have mB := invB.endpoint.refined.machine
  have movB : eb.after.regValue .r11 = eb.before.regValue .rax :=
    (F400014.row40002a.step mB selB ipB stepB).1.writes
  have extB : eb.after.external = eb.before.external :=
    (plain F400014.row40002a mB selB ipB stepB (fun _ => rfl)).2
  have srcB : SourceFacts hb eb.before := src_prefix srcA splitB
  have r11B : ea.before.regValue .r11 = eb.after.regValue .r11 := regsB .r11 (by decide)
  -- Hop 3: `tailRT1`'s anchor, the result store.
  obtain ⟨hc, ec, wc, restc, ic, splitC, invC, decC, selC, anchC, regsC, bytesC, stayC, _⟩ :=
    tailRT1_holds invB srcB (PhaseSrc.ctxOf eb.before) (PhaseSrc.here_of selB)
      ⟨⟨0x400025, 0x40002a, [0x400dbe]⟩, by decide,
        on_of_at _ onB (by decide) (by decide) (List.prefix_refl _)⟩
  have raxB : eb.before.regValue .rax = ec.after.regValue .rax := regsC .rax (by decide)
  have stepC := PhaseSrc.anchor_step invB splitC decC
  have mC := invC.endpoint.refined.machine
  have srcC : SourceFacts hc ec.before := src_prefix srcB splitC
  obtain ⟨pC, pCm, onC⟩ := anchor_on rfl anchC
  simp only [tailRT1, List.mem_cons, List.not_mem_nil, or_false] at pCm
  rcases pCm with rfl | rfl
  · -- `-1` at `0x4057dd`: excluded by the sign at the `test`.
    have ipC : ec.before.RIP = 0x4057dd := pc_of_on onC
    have neg : ec.after.regValue .rax = -1 := (F4011a0P18.row4057dd.step mC selC ipC stepC).1.writes
    have chainEq : e3.before.regValue .rax = -1 := by
      rw [← raxS, raxA, movA, r11B, movB, raxB, neg]
    rw [chainEq] at msb3
    exact absurd msb3 (by decide)
  have ipC : ec.before.RIP = 0x402bd8 := pc_of_on onC
  have extC : ec.after.external = ec.before.external :=
    fast_ext F4011a0P06.row402bd8 mC selC ipC stepC
  -- Hop 4: `tailRL`'s anchor, the not-last exit or the state-3 store.
  obtain ⟨hd, ed, wd, restd, id, splitD, invD, decD, selD, anchD, _, bytesD, stayD, _⟩ :=
    tailRL_holds invC srcC (PhaseSrc.ctxOf ec.before) (PhaseSrc.here_of selC)
      ⟨.at 0x402bd8 chain, by decide, onC⟩
  have stepD := PhaseSrc.anchor_step invC splitD decD
  have mD := invD.endpoint.refined.machine
  have srcD : SourceFacts hd ed.before := src_prefix srcC splitD
  -- The record bytes from `s` back to the anchor's result.
  have keep : ∀ a, Q4a a → Control.gateByte s a = Control.gateByte ed.after a := by
    intro a q
    rw [bytesA a q, gateByte_ext extA, bytesB a q, gateByte_ext extB, bytesC a q,
      gateByte_ext extC, bytesD a q]
  obtain ⟨pD, pDm, onD⟩ := anchor_on rfl anchD
  simp only [tailRL, List.mem_cons, List.not_mem_nil, or_false] at pDm
  rcases pDm with rfl | rfl
  rotate_left
  · -- The state-3 store at `0x4032bb`: excluded by the `cmpb`.
    exfalso
    have ipD : ed.before.RIP = 0x4032bb := pc_of_on onD
    have nD : ed.before.RIP.toNat = 0x4032bb := by rw [ipD]; rfl
    have rbx : ed.before.regValue .rbx = 0x44e040 :=
      Session.Src.rbx_at hd.length (Nat.le_refl _) invD srcD (PhaseSrc.ctxOf ed.before)
        (PhaseSrc.here_of selD)
        ⟨⟨0x403111, 0x4032bb, []⟩, by decide, on_live _ nD (by decide) (by decide) List.nil_prefix⟩
    have three := store_state3 invD selD ipD stepD rbx
    have q : Q4a 0x5510e0 := ⟨(0x5510e0, 0x5510e1), by decide, by decide, by decide⟩
    have atS : Control.gateByte s 0x5510e0 = some 3 := (keep _ q).trans three
    exact not3 ((bytes1 _ q).symm.trans atS)
  -- The not-last exit at `0x403221`: the `jne` was taken (its fall-through is off the row).
  have ipD : ed.before.RIP = 0x403221 := pc_of_on onD
  obtain ⟨_, extD, _, tgtD⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffff9b1) mD selD
    (by rw [ipD]; decide) (by rw [ipD]; decide) (by rw [ipD]; decide +kernel) stepD
  have tgtD' : ed.after.RIP = if condHolds 5 (StatusFlags.ofRFLAGS ed.before.RFLAGS) then
      (JumpForm.jcc32 5 0xfffff9b1).target ed.before.RIP
      else BitVec.add ed.before.RIP (BitVec.ofNat 64 (JumpForm.jcc32 5 0xfffff9b1).length) := tgtD
  rw [ipD] at tgtD'
  have takenD : ed.after.RIP = 0x402bd8 := by
    split at tgtD'
    · rw [tgtD']; decide
    · exfalso
      have fallD : ed.after.RIP = 0x403227 := by rw [tgtD']; decide
      have selD' := selected_ext extD selD
      obtain ⟨last, next, _⟩ := PhaseSrc.reached_link invC.reached splitD
      rcases restd with _ | ⟨b, post⟩
      · have eq := last rfl
        rw [← eq, ipC] at fallD
        exact absurd fallD (by decide)
      · have hb : b.before = ed.after := next b post rfl
        have nb : (PhaseSrc.ctxOf b.before).RIP.toNat = 0x403227 := by
          show b.before.RIP.toNat = 0x403227
          rw [hb, fallD]; rfl
        have on := stayD [] b post rfl (PhaseSrc.ctxOf b.before) (PhaseSrc.here_of (hb ▸ selD'))
          (by rw [nb]; decide)
        exact not_on_all (by decide) nb on
  refine ⟨hd, ed, restd ++ ec :: (restc ++ eb :: (restb ++ ea :: resta)), wd, id, ?_, invD, decD,
    selD, ipD, stepD, takenD, onD.2.2, fun a q => (keep a q).trans (gateByte_ext extD a), ?_⟩
  · rw [splitA, splitB, splitC, splitD]; simp
  · have qD := since_nocall tailRL_off srcC splitD decD stayD
    have qC := since_nocall tailRT1_off srcB splitC decC stayC
    have qB := since_nocall tailRT2_off srcA splitB decB stayB
    have qA := since_nocall tailRT3_off src splitA decA stayA
    intro x mem
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | m' | rfl | m' | rfl | m' | rfl | m'
    · exact qD _ List.mem_cons_self
    · exact qD _ (List.mem_cons_of_mem _ m')
    · exact qC _ List.mem_cons_self
    · exact qC _ (List.mem_cons_of_mem _ m')
    · exact qB _ List.mem_cons_self
    · exact qB _ (List.mem_cons_of_mem _ m')
    · exact qA _ List.mem_cons_self
    · exact qA _ (List.mem_cons_of_mem _ m')

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
