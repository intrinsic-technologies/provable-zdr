import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentMarks
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteFd
import ProvableZdr.Gate.Proof.Machine.Cut.PeerMonitor
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes

/-! # The parent's body read loop

The body half of `ParentReadLoops.read_loops`: a selected ordinary run step that arrives at the
body read loop (`ReleasePC.bodyLoop`) or at its read call (`ReleasePC.bodyRead`) preserves the
parent wire refinement. The header half (`ReleasePC.headerLoop`, `ReleasePC.headerRead`) stays in
`ParentReadLoops`, which uses these two statements.

* The descriptor: `r13` is loaded from the CONFIG word at `0x400cd1` and no instruction of the
  body loop or its read wrapper assigns it (`fdRow`); the archived `session_fd` at that load makes
  its low half 1, and `session_fd` at the source gives the live session descriptor 1.
* The cursor at the read CALL `0x400ceb`: the wire cut `readLoop` at the loop's top `0x400ce2`
  (`topRow`'s anchor) has the pending body, the buffer and the cursor registers. From there to
  the CALL PID 1 makes no syscall, so no edge completes a PID-1 call and the session stays
  (`session_along`); the buffer bytes and `r15`, `rbp`, `rdi` stay (`topRow`); `rsi := rbp` at
  `0x400ce5` (`rsiRow`) and `rdx := r15` at `0x400ce8`.
* The loop's top `0x400ce2` from the loop back `0x400d0e`: the read-section walk at the source has
  the body read so far (`BodyGot`), buffered by the monitor, and `r15`; the taken `jne` makes it
  short of the length. `rbp` comes from `rbp + r15`, which the addition `0x400d08` and the
  subtraction `0x400d0b` keep since the loop's top (`bottom_sum`); PID 1's registers at the
  sources of those two instructions are its context after its previous own step (`frame_ctx`).
* The first entry from `0x400cdf`: the walk at the source has the parsed header with a nonzero
  length the monitor accepts and `rbp = 0x4510c0`. The header is the body read's lead
  (`header_lead`) and nothing of the body is read yet.
* The retry after `-EINTR` from `0x400cf4`: the walk at the source has the body read so far,
  buffered and in the receive buffer; `rbp` and `r14` are the loop top's (`loop_regs`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Census Pid1Entries
  Sub.Kept

namespace ReadBody

/-! ### Rows -/

/-- `r13` from the CONFIG load at `0x400cd1` around the body loop and through its read wrapper. -/
private def fdRow : Row where
  anchors := [.at 0x400cd1]
  live := [⟨0x400cd8, 0x400d0e, []⟩, ⟨0x4000c0, 0x4000d0, [0x400ceb]⟩]
  regs := [.r13]

/-- From the loop's top `0x400ce2` to the read CALL: the cursor registers, `rdi` and the receive
buffer. -/
private def topRow : Row where
  anchors := [.at 0x400ce2]
  live := [⟨0x400ce5, 0x400ce8, []⟩]
  regs := [.r15, .rbp, .rdi]
  bytes := [(0x4510c0, 0x5510d0)]

/-- `rsi := rbp` at `0x400ce5`. -/
private def rsiRow : Row where
  anchors := [.at 0x400ce5]
  live := [.at 0x400ce8]
  regs := [.rsi, .rbp]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fdRow_closed : fdRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem topRow_closed : topRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rsiRow_closed : rsiRow.closed = true := by decide +kernel

private theorem top_calls : ∀ p ∈ topRow.live, CallMisses topRow p := by
  intro p mem
  simp only [topRow, List.mem_singleton] at mem
  subst mem
  exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)

private theorem top_noSys : (topRow.live ++ topRow.anchors).all PhaseSrc.noSys = true := by
  decide +kernel

/-! ### History facts -/

private theorem nonempty_at {h s w} (inv : Invariant installed h s w)
    (pc : s.RIP.toNat = 0x400ce2) : h ≠ [] := by
  cases inv.reached with
  | snoc => simp
  | boot _ loaded =>
    rw [(boot_machine (img := Img.image) rfl loaded).entry] at pc
    exact absurd pc (by decide)

private theorem monAt_snoc (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).session = (observe installed (monAt installed h) e).session := by
  simp [monAt, monitor, List.foldl_append]

/-- Edges on which PID 1 completes no call keep the session. -/
private theorem session_along : ∀ (h1 xs : List Edge),
    (∀ x ∈ xs, ∀ c, x.call = some c → c.tid ≠ pid1) →
    (monAt installed (h1 ++ xs)).session = (monAt installed h1).session
  | h1, [], _ => by simp
  | h1, x :: xs, peer => by
    have one : (monAt installed (h1 ++ [x])).session = (monAt installed h1).session := by
      rw [monAt_snoc]
      exact Cut.observe_peer_session (peer x (by simp))
    have more := session_along (h1 ++ [x]) xs (fun y m => peer y (by simp [m]))
    rw [show h1 ++ x :: xs = (h1 ++ [x]) ++ xs by simp, more, one]

private theorem sysRows_reached : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true := by
  decide +kernel

private theorem reached_of_row {pc nr : Nat} (row : (pc, nr) ∈ Coverage.syscallRows) :
    ReleasePC.reached pc = true :=
  sysRows_reached (pc, nr) row

/-- Since a row's anchor, no edge completes a PID-1 call when no span of the row holds a
SYSCALL: the call's issuing SYSCALL would be at a position of the row. -/
private theorem rest_peer {r : Row} (none : (r.live ++ r.anchors).all PhaseSrc.noSys = true)
    {h s h0 e0 rest} (src : SourceFacts h s) (eq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ x ∈ rest, ∀ c, x.call = some c → c.tid ≠ pid1 := by
  intro x mem c call pid
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  have mi : MachineInv x.before :=
    (past_of_src src (show h = (h0 ++ e0 :: pre) ++ x :: post by rw [eq, split]; simp)).machine
  obtain ⟨task, entry, found, carries, _⟩ := carried_of_call call pid
  have row := PhaseSrc.saved_row mi found carries
  obtain ⟨p, memP, on⟩ := stay pre x post split _ (.inr ⟨task, entry, found, carries, rfl⟩)
    (reached_of_row row)
  exact PhaseSrc.sys_off (List.all_eq_true.mp none p memP) mi found carries on

/-! ### The descriptor -/

private theorem on_session {h : List Edge} {s : KernelState} (lo : 0x400ca5 ≤ s.RIP.toNat)
    (hi : s.RIP.toNat ≤ 0x400d93) :
    ∃ p ∈ sessionRow.live, onSpan h (Machine.ThreadContext.capture s) p := by
  have mem : (⟨0x400ca5, 0x400d93, []⟩ : Span) ∈ sessionRow.live := by
    set_option maxRecDepth 100000 in decide +kernel
  exact ⟨_, mem, lo, hi, List.nil_prefix⟩

/-- In the body loop `r13` holds the session descriptor 1, loaded from the CONFIG word. -/
private theorem fd_one {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (lo : 0x400cd8 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400d0e) :
    ((s.regValue .r13).setWidth 32).toNat = 1 := by
  obtain ⟨pre, e, v, rest, i, split, inv0, dec, on0, anch, regs, _⟩ :=
    Row.holds_regs_src fdRow fdRow_closed (by simp [fdRow]) rfl (by simp [fdRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400cd8, 0x400d0e, []⟩, by simp [fdRow], lo, hi, List.nil_prefix⟩
  rcases anch with ⟨_, p, mem, plo, phi, _⟩ | ⟨_, bad, _⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP = 0x400cd1 := BitVec.eq_of_toNat_eq (Nat.le_antisymm phi plo)
    have reg : s.regValue .r13 = e.after.regValue .r13 := regs .r13 (by simp [fdRow])
    have load : e.after.regValue .r13 = memLoad e.before.external 0x44e010 64 :=
      (F400980P1.row400cd1.step inv0.endpoint.refined.machine on0 pc
        (PhaseSrc.anchor_step inv split dec)).1.writes
    have word := (session_fd inv0 (src_prefix src split) on0
      (on_session (by rw [pc]; decide) (by rw [pc]; decide))).1
    rw [reg, load]
    exact word
  · simp [fdRow] at bad

/-! ### PID 1's context between its own steps -/

private theorem inv_split {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

/-- An own step of PID 1. -/
private def Own (x : Edge) : Prop := ∃ j, x.decision = .run j ∧ Control.selected x.before

private theorem first_split (P : Edge → Prop) : ∀ (l : List Edge), (∃ x ∈ l, P x) →
    ∃ pre x post, l = pre ++ x :: post ∧ P x ∧ ∀ y ∈ pre, ¬ P y
  | [], ⟨_, m, _⟩ => absurd m List.not_mem_nil
  | y :: l, ex => by
    by_cases py : P y
    · exact ⟨[], y, l, rfl, py, by simp⟩
    · obtain ⟨x, m, px⟩ := ex
      have m' : x ∈ l := by
        rcases List.mem_cons.mp m with rfl | m'
        · exact absurd px py
        · exact m'
      obtain ⟨pre, z, post, eq, pz, none⟩ := first_split P l ⟨x, m', px⟩
      refine ⟨y :: pre, z, post, by rw [eq]; rfl, pz, ?_⟩
      intro v vm
      rcases List.mem_cons.mp vm with rfl | vm
      · exact py
      · exact none v vm

/-- Along edges on which PID 1 makes no own step, a visible context of PID 1 at the end was
visible after `e0`, and PID 1 carries no call, when it carried none after `e0`. -/
private theorem visible_back {h0 : List Edge} {e0 : Edge}
    (free : ∀ task entry, e0.after.external.task? pid1 = some task →
      ¬ Coverage.Carries task.phase entry) :
    ∀ {h s}, Reached installed h s → ∀ {w}, Invariant installed h s w → SourceFacts h s →
    ∀ rest, h = h0 ++ e0 :: rest → (∀ x ∈ rest, ¬ Own x) →
    (∀ ctx, Control.scrubContext s = some ctx → Control.scrubContext e0.after = some ctx) ∧
    (∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry) := by
  intro h s reached
  induction reached with
  | boot _ _ =>
    intro w inv src rest eq
    exact absurd eq (by simp)
  | snoc reached' step ih =>
    rename_i h' s' d u es
    intro w inv src rest eq noOwn
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
    · obtain ⟨_, ee⟩ := List.append_inj' eq rfl
      simp only [List.cons.injEq, and_true] at ee
      subst ee
      exact ⟨fun ctx shown => shown, free⟩
    · rw [List.concat_eq_append] at eq noOwn
      obtain ⟨hh, ee⟩ := List.append_inj'
        (eq.trans (show h0 ++ e0 :: (rest' ++ [x]) = (h0 ++ e0 :: rest') ++ [x] by simp)) rfl
      simp only [List.cons.injEq, and_true] at ee
      subst ee
      have split : h' ++ [⟨s', d, u, es⟩] = h' ++ ⟨s', d, u, es⟩ :: [] := rfl
      obtain ⟨w', inv'⟩ := inv_split inv split
      have src' : SourceFacts h' s' := src_prefix src split
      have ihr := ih inv' src' rest' hh (fun y m => noOwn y (by simp [m]))
      have notOwn : ∀ i, d = .run i → ¬ Control.selected s' := fun i hd sel =>
        noOwn ⟨s', d, u, es⟩ (by simp) ⟨i, hd, sel⟩
      obtain ⟨frame, _⟩ :=
        Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv' src'.machine step notOwn
      refine ⟨fun ctx shown => ?_, fun task entry found carries => ?_⟩
      · rcases frame.visible ctx shown with prev | ⟨old, entry, v, was, carries, _⟩
        · exact ihr.1 ctx prev
        · exact (ihr.2 old entry was carries).elim
      · obtain ⟨old, was, c⟩ := frame.carries task entry found carries
        exact ihr.2 old entry was c

/-- PID 1's context at a selected source `t` at the row's live PC `q`, since the row's anchor
step `e0`, is its context after `e0`: an own step at `q` leaves the row for `q'`, and one at the
anchor `a` is an anchor step. -/
private theorem frame_ctx {r : Row} {q a q' : Nat} (live : r.live = [.at q]) (anchors : r.anchors = [.at a])
    (off : q' ≠ q ∧ q' ≠ a) (rq' : ReleasePC.reached q' = true) (ra : ReleasePC.reached a = true)
    (next : ∀ {g w'} {x : Edge}, Invariant installed g x.before w' → Control.selected x.before →
      x.before.RIP.toNat = q → ∀ j, x.decision = .run j →
      Engine.step P x.before x.decision = .next x.after x.events →
      Control.selected x.after ∧ x.after.RIP.toNat = q')
    {t h0 e0 rest w} (inv : Invariant installed (h0 ++ e0 :: rest) t w)
    (src : SourceFacts (h0 ++ e0 :: rest) t) (selT : Control.selected t) (pcT : t.RIP.toNat = q)
    (sel0 : Control.selected e0.after) (reached0 : ReleasePC.reached e0.after.RIP.toNat = true)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (no : ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j → Control.selected x.before →
      ¬ r.Anchored (h0 ++ e0 :: pre) x) :
    Machine.ThreadContext.capture t = Machine.ThreadContext.capture e0.after := by
  have shown0 : Control.scrubContext e0.after = some (Machine.ThreadContext.capture e0.after) :=
    Control.activeContext sel0.1 sel0.2
  have free : ∀ task entry, e0.after.external.task? pid1 = some task →
      ¬ Coverage.Carries task.phase entry := fun _ _ found => not_carries_of_shown shown0 found
  have noOwn : ∀ x ∈ rest, ¬ Own x := by
    intro x0 m0 own0
    obtain ⟨pre, x, post, split, ⟨j, dj, selx⟩, clean⟩ := first_split Own rest ⟨x0, m0, own0⟩
    have hsplit : h0 ++ e0 :: rest = (h0 ++ e0 :: pre) ++ x :: post := by rw [split]; simp
    obtain ⟨wx, invx⟩ := inv_split inv hsplit
    have srcx := src_prefix src hsplit
    have vb := visible_back free invx.reached invx srcx pre rfl clean
    have same : Machine.ThreadContext.capture x.before = Machine.ThreadContext.capture e0.after :=
      Option.some.inj ((vb.1 _ (Control.activeContext selx.1 selx.2)).symm.trans shown0)
    have ripX : x.before.RIP = e0.after.RIP := congrArg Machine.ThreadContext.RIP same
    have after : Engine.step P x.before x.decision = .next x.after x.events ∧
        ((post = [] ∧ x.after = t) ∨ ∃ y post', post = y :: post' ∧ x.after = y.before) := by
      rcases post with _ | ⟨y, post'⟩
      · have one := Cut.reached_snoc (g := h0 ++ e0 :: pre) (x := x)
          (by rw [← show h0 ++ e0 :: rest = (h0 ++ e0 :: pre) ++ [x] by rw [split]; simp]
              exact inv.reached)
        exact ⟨one.1, .inl ⟨rfl, one.2⟩⟩
      · obtain ⟨wy, invy⟩ := inv_split inv
          (show h0 ++ e0 :: rest = ((h0 ++ e0 :: pre) ++ [x]) ++ y :: post' by rw [split]; simp)
        have one := Cut.reached_snoc invy.reached
        exact ⟨one.1, .inr ⟨y, post', rfl, one.2⟩⟩
    have reachedX : ReleasePC.reached (Machine.ThreadContext.capture x.before).RIP.toNat = true := by
      change ReleasePC.reached x.before.RIP.toNat = true
      rw [ripX]
      exact reached0
    obtain ⟨p, pm, plo, phi, _⟩ := stay pre x post split _ (here_capture selx) reachedX
    rw [live, anchors] at pm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl
    · have pcx : x.before.RIP.toNat = q := Nat.le_antisymm phi plo
      obtain ⟨selA, ripA⟩ := next invx selx pcx j dj after.1
      rcases after.2 with ⟨_, eqT⟩ | ⟨y, post', rfl, eqY⟩
      · rw [eqT] at ripA
        exact off.1 (ripA.symm.trans pcT)
      · have selY : Control.selected y.before := eqY ▸ selA
        have ripY : (Machine.ThreadContext.capture y.before).RIP.toNat = q' := by
          change y.before.RIP.toNat = q'
          rw [← eqY]
          exact ripA
        obtain ⟨p', pm', plo', phi', _⟩ := stay (pre ++ [x]) y post' (by rw [split]; simp) _
          (here_capture selY) (by rw [ripY]; exact rq')
        rw [live, anchors] at pm'
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at pm'
        rcases pm' with rfl | rfl
        · exact off.1 (ripY.symm.trans (Nat.le_antisymm phi' plo'))
        · exact off.2 (ripY.symm.trans (Nat.le_antisymm phi' plo'))
    · refine no pre x post j split dj selx (.inl ⟨?_, .at a, by simp [anchors], plo, phi,
        List.nil_prefix⟩)
      have pcx : x.before.RIP.toNat = a := Nat.le_antisymm phi plo
      rw [pcx]
      exact ra
  have vb := visible_back free inv.reached inv src rest rfl noOwn
  exact Option.some.inj ((vb.1 _ (Control.activeContext selT.1 selT.2)).symm.trans shown0)


/-! ### The loop's bottom

`rbp` advances at `0x400d08` and `r15` drops at `0x400d0b` by the same count `rax`, so from the
loop's top `rbp + r15` stays. No row keeps a register through the instruction that assigns it, so
the register values at the sources of `0x400d08` and `0x400d0b` come from PID 1's context after its
previous own step (`frame_ctx`). -/

/-- The loop's top `0x400ce2` through the read call to the bound check `0x400d02`. -/
private def loopRow : Row where
  anchors := [.at 0x400ce2]
  live := [⟨0x400ce5, 0x400d02, []⟩, ⟨0x4000c0, 0x4000d0, [0x400ceb]⟩]
  regs := [.rbp, .r15, .r14]

/-- The addition `0x400d08` right after the bound check. -/
private def addRow : Row where
  anchors := [.at 0x400d02]
  live := [.at 0x400d08]

/-- The subtraction `0x400d0b` right after the addition. -/
private def subRow : Row where
  anchors := [.at 0x400d08]
  live := [.at 0x400d0b]

/-- The loop's bottom `0x400d0e` after the subtraction. -/
private def bottomRow : Row where
  anchors := [.at 0x400d0b]
  live := [.at 0x400d0e]
  regs := [.rbp, .r15, .r14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem loopRow_closed : loopRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem addRow_closed : addRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem subRow_closed : subRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bottomRow_closed : bottomRow.closed = true := by decide +kernel

/-- PID 1's own step at the addition `0x400d08` stays selected and moves to `0x400d0b`. -/
private theorem next_add {g w'} {x : Edge} (invx : Invariant installed g x.before w')
    (selx : Control.selected x.before) (pcx : x.before.RIP.toNat = 0x400d08) (j : StepInputs)
    (dj : x.decision = .run j) (stepx : Engine.step P x.before x.decision = .next x.after x.events) :
    Control.selected x.after ∧ x.after.RIP.toNat = 0x400d0b := by
  rw [dj] at stepx
  have pc : x.before.RIP = 0x400d08 := BitVec.eq_of_toNat_eq pcx
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400d08 invx.endpoint.refined.machine selx pc
    stepx (fun _ => rfl)
  have rip : x.after.RIP = 0x400d0b := eff.rip
  exact ⟨by unfold Control.selected; rw [ext]; exact selx, by rw [rip]; rfl⟩

/-- PID 1's own step at the subtraction `0x400d0b` stays selected and moves to `0x400d0e`. -/
private theorem next_sub {g w'} {x : Edge} (invx : Invariant installed g x.before w')
    (selx : Control.selected x.before) (pcx : x.before.RIP.toNat = 0x400d0b) (j : StepInputs)
    (dj : x.decision = .run j) (stepx : Engine.step P x.before x.decision = .next x.after x.events) :
    Control.selected x.after ∧ x.after.RIP.toNat = 0x400d0e := by
  rw [dj] at stepx
  have pc : x.before.RIP = 0x400d0b := BitVec.eq_of_toNat_eq pcx
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400d0b invx.endpoint.refined.machine selx pc
    stepx (fun _ => rfl)
  have rip : x.after.RIP = 0x400d0e := eff.rip
  exact ⟨by unfold Control.selected; rw [ext]; exact selx, by rw [rip]; rfl⟩

private theorem anchor_pc {r : Row} {a : Nat} (anchors : r.anchors = [.at a]) {h0 : List Edge}
    {e0 : Edge} (anch : r.Anchored h0 e0) (none : r.returns = []) : e0.before.RIP.toNat = a := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, bad, _⟩
  · rw [anchors] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_antisymm hi lo
  · rw [none] at bad
    exact absurd bad List.not_mem_nil

private theorem cancel_add_sub (x y a : BitVec 64) : x + a + (y - a) = x + y := by bv_omega

set_option maxRecDepth 100000 in
/-- In the body loop from `0x400ce5` to `0x400d02`, `rbp`, `r15` and `r14` are those of the loop's
top, where the wire cut gives the buffer offset `0x4510c0 + c` of the `c` bytes read so far, the
`n - c` bytes still missing and the walk the length `n`. -/
private theorem loop_regs {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (lo : 0x400ce5 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400d02) :
    ∃ n c : Nat, n < 2^32 ∧ c < n ∧ s.regValue .r14 = BitVec.ofNat 64 n ∧
      (s.regValue .rbp).toNat = 0x4510c0 + c ∧ (s.regValue .r15).toNat = n - c := by
  -- the loop's top `0x400ce2`
  obtain ⟨hM, eM, wM, restM, iM, splitM, invM, decM, selM, anchM, regsM, _⟩ :=
    Row.holds_regs_src loopRow loopRow_closed (by simp [loopRow]) rfl (by simp [loopRow])
      inv src _ (here_capture sel)
      ⟨⟨0x400ce5, 0x400d02, []⟩, by simp [loopRow], lo, hi, List.nil_prefix⟩
  have ipM : eM.before.RIP.toNat = 0x400ce2 := anchor_pc rfl anchM rfl
  have pcM : eM.before.RIP = 0x400ce2 := BitVec.eq_of_toNat_eq ipM
  obtain ⟨effM, _⟩ := Pid1Entries.plain F400980P1.row400ce2 invM.endpoint.refined.machine selM
    pcM (PhaseSrc.anchor_step inv splitM decM) (fun _ => rfl)
  have rbpM : eM.after.regValue .rbp = eM.before.regValue .rbp :=
    effM.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  have r15M : eM.after.regValue .r15 = eM.before.regValue .r15 :=
    effM.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  have r14M : eM.after.regValue .r14 = eM.before.regValue .r14 :=
    effM.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  have rbpS : s.regValue .rbp = eM.after.regValue .rbp := regsM .rbp (by simp [loopRow])
  have r15S : s.regValue .r15 = eM.after.regValue .r15 := regsM .r15 (by simp [loopRow])
  have r14S : s.regValue .r14 = eM.after.regValue .r14 := regsM .r14 (by simp [loopRow])
  -- the wire cut at the loop's top
  obtain ⟨p, base, cM, chM, ppc, cursor, _, baseEq, regsP, _⟩ :=
    (invM.endpoint.refined.wire (nonempty_at invM ipM)).readLoop false selM (by rw [ipM]; decide)
  cases p with
  | header => exact absurd ppc (by decide)
  | body tM nM =>
  change base = 0x4510c0 at baseEq
  subst baseEq
  obtain ⟨_, rbpA, r15A⟩ := regsP
  have rbpA' : (eM.before.regValue .rbp).toNat = 0x4510c0 + cM.size := rbpA
  have r15A' : (eM.before.regValue .r15).toNat = nM - cM.size := r15A
  obtain ⟨_, smallM⟩ := cursor.header tM nM rfl
  have shortM : cM.size < nM := cursor.remaining
  -- the walk at the loop's top: `r14` holds the length
  have srcM := src_prefix src splitM
  obtain ⟨_, walkM, _⟩ := read_trace invM srcM
  have visM := walkM.visible _ (Control.activeContext selM.1 selM.2)
  change Vis eM.before.RIP.toNat _ _ _ at visM
  rw [ipM] at visM
  unfold Vis at visM
  rw [show locTable.lookup 0x400ce2 = some .bodyTop from by decide +kernel] at visM
  obtain ⟨_, _, _, trail, clause⟩ := visM
  obtain ⟨t', n', c', buf', _, small', _, _, r14', _⟩ :=
    bodyTop_pending invM selM pcM trail.site trail.since.receiving clause
  have pend' : (monAt installed hM).session.pending = (ReadPart.body t' n').lead ++ c' := by
    rw [buf'.1]
  have nEq : n' = nM := by
    have same := congrArg lenOf (pend'.symm.trans cursor.pending)
    rwa [lenOf_lead_append t' small', lenOf_lead_append tM smallM] at same
  have r14T : eM.before.regValue .r14 = BitVec.ofNat 64 nM := by
    rw [← nEq]; exact r14'
  refine ⟨nM, cM.size, smallM, shortM, ?_, ?_, ?_⟩
  · rw [r14S, r14M, r14T]
  · rw [rbpS, rbpM]
    exact rbpA'
  · rw [r15S, r15M]
    exact r15A'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- At the loop's bottom `0x400d0e`, `rbp + r15` is the buffer's address plus the length `r14`
has held since the loop's top. -/
private theorem bottom_sum {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (at_ : s.RIP.toNat = 0x400d0e) :
    ∃ n, n < 2^32 ∧ s.regValue .r14 = BitVec.ofNat 64 n ∧
      (s.regValue .rbp + s.regValue .r15).toNat = 0x4510c0 + n := by
  -- the subtraction `0x400d0b`
  obtain ⟨hX, eX, wX, restX, iX, splitX, invX, decX, selX, anchX, regsX, _⟩ :=
    Row.holds_regs_src bottomRow bottomRow_closed (by simp [bottomRow]) rfl (by simp [bottomRow])
      inv src _ (here_capture sel)
      ⟨.at 0x400d0e, by simp [bottomRow], (show 0x400d0e ≤ s.RIP.toNat by omega),
        (show s.RIP.toNat ≤ 0x400d0e by omega), List.nil_prefix⟩
  have ipX : eX.before.RIP.toNat = 0x400d0b := anchor_pc rfl anchX rfl
  have pcX : eX.before.RIP = 0x400d0b := BitVec.eq_of_toNat_eq ipX
  obtain ⟨effX, _⟩ := Pid1Entries.plain F400980P1.row400d0b invX.endpoint.refined.machine selX pcX
    (PhaseSrc.anchor_step inv splitX decX) (fun _ => rfl)
  have subX : eX.after.regValue .r15 = eX.before.regValue .r15 - eX.before.regValue .rax :=
    effX.writes
  have rbpX : eX.after.regValue .rbp = eX.before.regValue .rbp :=
    effX.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  have r14X : eX.after.regValue .r14 = eX.before.regValue .r14 :=
    effX.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  have sRbp : s.regValue .rbp = eX.after.regValue .rbp := regsX .rbp (by simp [bottomRow])
  have sR15 : s.regValue .r15 = eX.after.regValue .r15 := regsX .r15 (by simp [bottomRow])
  have sR14 : s.regValue .r14 = eX.after.regValue .r14 := regsX .r14 (by simp [bottomRow])
  have srcX := src_prefix src splitX
  -- the addition `0x400d08`
  obtain ⟨hY, eY, wY, restY, iY, splitY, invY, decY, selY, anchY, _, _, stayY, noY⟩ :=
    Row.holds_regs_src subRow subRow_closed (by simp [subRow]) rfl (by simp [subRow])
      invX srcX _ (here_capture selX)
      ⟨.at 0x400d0b, by simp [subRow], (show 0x400d0b ≤ eX.before.RIP.toNat by omega),
        (show eX.before.RIP.toNat ≤ 0x400d0b by omega), List.nil_prefix⟩
  have ipY : eY.before.RIP.toNat = 0x400d08 := anchor_pc rfl anchY rfl
  have pcY : eY.before.RIP = 0x400d08 := BitVec.eq_of_toNat_eq ipY
  obtain ⟨effY, extY⟩ := Pid1Entries.plain F400980P1.row400d08 invY.endpoint.refined.machine selY
    pcY (PhaseSrc.anchor_step invX splitY decY) (fun _ => rfl)
  have addY : eY.after.regValue .rbp = eY.before.regValue .rbp + eY.before.regValue .rax :=
    effY.writes
  have raxY : eY.after.regValue .rax = eY.before.regValue .rax :=
    effY.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have r15Y : eY.after.regValue .r15 = eY.before.regValue .r15 :=
    effY.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  have r14Y : eY.after.regValue .r14 = eY.before.regValue .r14 :=
    effY.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  have ripY : eY.after.RIP = 0x400d0b := effY.rip
  have selYa : Control.selected eY.after := by unfold Control.selected; rw [extY]; exact selY
  have invX' : Invariant installed (hY ++ eY :: restY) eX.before wX := splitY ▸ invX
  have srcX' : SourceFacts (hY ++ eY :: restY) eX.before := splitY ▸ srcX
  have frameY := frame_ctx (r := subRow) (q' := 0x400d0e) rfl rfl ⟨by decide, by decide⟩
    (by decide +kernel) (by decide +kernel) next_sub invX' srcX' selX ipX selYa
    (by rw [ripY]; decide +kernel) stayY noY
  have fY : ∀ r, eX.before.regValue r = eY.after.regValue r := fun r =>
    congrArg (fun c : Machine.ThreadContext => c.get r) frameY
  have srcY := src_prefix srcX splitY
  -- the bound check `0x400d02`
  obtain ⟨hZ, eZ, wZ, restZ, iZ, splitZ, invZ, decZ, selZ, anchZ, _, _, stayZ, noZ⟩ :=
    Row.holds_regs_src addRow addRow_closed (by simp [addRow]) rfl (by simp [addRow])
      invY srcY _ (here_capture selY)
      ⟨.at 0x400d08, by simp [addRow], (show 0x400d08 ≤ eY.before.RIP.toNat by omega),
        (show eY.before.RIP.toNat ≤ 0x400d08 by omega), List.nil_prefix⟩
  have ipZ : eZ.before.RIP.toNat = 0x400d02 := anchor_pc rfl anchZ rfl
  have pcZ : eZ.before.RIP = 0x400d02 := BitVec.eq_of_toNat_eq ipZ
  obtain ⟨_, extZ, gprZ, ripZ⟩ := Receive.jumpForm_step_exact (.jcc32 2 0xfffffc9e)
    invZ.endpoint.refined.machine selZ (by rw [ipZ]; decide) (by rw [ipZ]; decide)
    (by rw [pcZ]; decide +kernel) (PhaseSrc.anchor_step invY splitZ decZ)
  have kZ : ∀ r, eZ.after.regValue r = eZ.before.regValue r := fun r => by
    simp only [X86.State.regValue, gprZ]
  have selZa : Control.selected eZ.after := by unfold Control.selected; rw [extZ]; exact selZ
  have ripZ' : eZ.after.RIP = if condHolds 2 (StatusFlags.ofRFLAGS eZ.before.RFLAGS) = true
      then JumpForm.target eZ.before.RIP (.jcc32 2 0xfffffc9e)
      else BitVec.add eZ.before.RIP (BitVec.ofNat 64 (JumpForm.jcc32 2 0xfffffc9e).length) := ripZ
  have reachedZ : ReleasePC.reached eZ.after.RIP.toNat = true := by
    rw [ripZ', pcZ]
    split <;> decide +kernel
  have invY' : Invariant installed (hZ ++ eZ :: restZ) eY.before wY := splitZ ▸ invY
  have srcY' : SourceFacts (hZ ++ eZ :: restZ) eY.before := splitZ ▸ srcY
  have frameZ := frame_ctx (r := addRow) (q' := 0x400d0b) rfl rfl ⟨by decide, by decide⟩
    (by decide +kernel) (by decide +kernel) next_add invY' srcY' selY ipY selZa reachedZ stayZ noZ
  have fZ : ∀ r, eY.before.regValue r = eZ.after.regValue r := fun r =>
    congrArg (fun c : Machine.ThreadContext => c.get r) frameZ
  have srcZ := src_prefix srcY splitZ
  -- the loop's top `0x400ce2`
  obtain ⟨nM, cM, smallM, shortM, r14Z, rbpZ, r15Z⟩ :=
    loop_regs invZ srcZ selZ (by omega) (by omega)
  refine ⟨nM, smallM, ?_, ?_⟩
  · rw [sR14, r14X, fY, r14Y, fZ, kZ, r14Z]
  · simp only [sRbp, sR15, rbpX, subX, fY, addY, raxY, r15Y, fZ, kZ]
    rw [cancel_add_sub, BitVec.toNat_add, rbpZ, r15Z]
    have two : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have small32 : nM < 4294967296 := smallM
    rw [two]
    omega

set_option maxRecDepth 100000 in
/-- The loop back at `0x400d0e`. -/
private theorem body_loop_next {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.bodyLoop)
    (at_ : s.RIP.toNat = 0x400d0e) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have pc : s.RIP = 0x400d0e := BitVec.eq_of_toNat_eq at_
  obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 5 0xd2)
    inv.endpoint.refined.machine sel (by rw [at_]; decide) (by rw [at_]; decide)
    (by rw [pc]; decide +kernel) run
  have keep : ∀ r, u.regValue r = s.regValue r := fun r => by
    simp only [X86.State.regValue, gpr]
  have rip' : u.RIP = if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
      then JumpForm.target s.RIP (.jcc8 5 0xd2)
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc8 5 0xd2).length) := rip
  have taken : Taken 5 (Machine.ThreadContext.capture s) := by
    by_cases c : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
    · exact c
    · exfalso
      rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at rip'
      have fall : u.RIP.toNat = 0x400d10 := by rw [rip', pc]; decide +kernel
      have ip : u.RIP.toNat = 0x400ce2 := target
      rw [fall] at ip
      exact absurd ip (by decide)
  -- the walk at the source
  obtain ⟨_, walk, _⟩ := read_trace inv src
  have vis := walk.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat _ _ _ at vis
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400d0e = some .bodyNext from by decide +kernel] at vis
  obtain ⟨h0, s0, w0, trail, ⟨t, n, data, ok, small, _, _, r14, r15, fed, bytes⟩, iff⟩ := vis
  have r15ne := iff.mp taken
  have r15' : (s.regValue .r15).toNat + data.size = n := r15
  have short : data.size < n := by
    have nz : (s.regValue .r15).toNat ≠ 0 := fun z =>
      r15ne (BitVec.eq_of_toNat_eq (by exact z))
    omega
  have buf := buffered_of_fed trail.since.receiving ok small short fed
  -- the session and the cursor
  have sessU : (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session = (monAt installed h).session := by
    refine session_along h [⟨s,.run i,u,es⟩] (fun x m c call => ?_)
    rw [List.mem_singleton] at m
    subst m
    exact absurd rfl (ReadParts.call_not_run call i)
  have bufU : bytesAt u 0x4510c0 data := by
    simpa only [bytesAt, memory, ext] using bytes
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u (.body t n) 0x4510c0 data := by
    refine ⟨by rw [sessU, buf.1], short, bufU, fun t' n' eq => ?_⟩
    cases eq
    rw [sessU, buf.1]
    exact ⟨ok, small⟩
  -- the descriptor and the cursor registers
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel (on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have r13U : ((u.regValue .r13).setWidth 32).toNat = ch.fd := by rw [keep, fdS, one]
  have r15U : (u.regValue .r15).toNat = n - data.size := by rw [keep]; omega
  obtain ⟨nS, smallS, r14S, sum⟩ := bottom_sum inv src sel at_
  have nEq : nS = n := by
    have e : BitVec.ofNat 64 nS = BitVec.ofNat 64 n := r14S.symm.trans r14
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le smallS (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by decide))] at this
  have rbpU : (u.regValue .rbp).toNat = 0x4510c0 + data.size := by
    rw [keep]
    rw [BitVec.toNat_add] at sum
    have lt := (s.regValue .rbp).isLt
    have two : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have small32 : n < 4294967296 := small
    rw [two] at sum lt
    omega
  -- the other fields are vacuous at `0x400ce2`
  have ip : u.RIP.toNat = 0x400ce2 := target
  have facts : Pid1Entries.quietPC 0x400ce2 = true ∧ 0x400ce2 ∉ ReleasePC.frameWrites ∧
      0x400ce2 ∉ ReleasePC.readWrapper ∧ 0x400ce2 ∉ ReleasePC.writeWrapper ∧
      0x400ce2 ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
      0x400ce2 ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ 0x400ce2 < ReleasePC.recordScrub := by
    decide
  obtain ⟨unmarked, frames, read, write, ret, sent, below⟩ := facts
  have none := Pid1Entries.enterSite_none_of_quiet (u := u) (by rw [ip]; exact unmarked)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  constructor
  · intro header _ hit
    cases header
    · refine ⟨.body t n, 0x4510c0, data, ch, rfl, cursorU, liveU, rfl, ?_, ?_⟩
      · change _ ∧ _ ∧ _
        exact ⟨r13U, rbpU, r15U⟩
      · intro bad
        rw [ip] at bad
        change (0x400ce2 : Nat) = ReleasePC.bodyRead at bad
        exact absurd bad (by decide)
    · rw [ip] at hit
      exact absurd hit (by decide)
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ hit; rw [ip] at hit; exact (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ _ hit; rw [ip] at hit; exact (read hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (write hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (ret hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (sent hit).elim
  · intro _ lo _; rw [ip] at lo; exact (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

/-- Copy of `Receive.bytesAt_empty` (`Contracts/Receive/LoadSym.lean`), which is outside this
file's imports. -/
private theorem bytesAt_empty {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (addr : Nat) : bytesAt s addr ByteArray.empty := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact Receive.bytesAt_of_observed_bytes ht hsp (fun i => Fin.elim0 i)

/-- The eight header bytes are the body read's lead. -/
private theorem header_lead {hdr : ByteArray} (size : hdr.size = 8) (magic : HeaderMagic hdr) :
    hdr = (ReadPart.body (kindOf hdr) (lenOf hdr)).lead ++ ByteArray.empty := by
  obtain ⟨a0, a1, a2, tag, d, e, f, g, rfl⟩ := eight_bytes hdr size
  obtain ⟨a, b, c⟩ := magic
  change a0 = 0x5a at a
  change a1 = 0x47 at b
  change a2 = 0x31 at c
  subst a0; subst a1; subst a2
  have len : lenOf ⟨#[0x5a, 0x47, 0x31, tag, d, e, f, g]⟩ =
      256 * (256 * (256 * d.toNat + e.toNat) + f.toNat) + g.toNat := by
    change Hpke.fromBE ⟨#[d, e, f, g]⟩ = _
    exact fromBE_four d e f g
  have kind : kindOf ⟨#[0x5a, 0x47, 0x31, tag, d, e, f, g]⟩ = tag := rfl
  rw [ByteArray.append_empty, lead_eq, len, kind]
  have hd := d.toNat_lt
  have he := e.toNat_lt
  have hf := f.toNat_lt
  have hg := g.toNat_lt
  have q3 : UInt8.ofNat ((256 * (256 * (256 * d.toNat + e.toNat) + f.toNat) + g.toNat) /
      16777216 % 256) = d := by
    apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  have q2 : UInt8.ofNat ((256 * (256 * (256 * d.toNat + e.toNat) + f.toNat) + g.toNat) /
      65536 % 256) = e := by
    apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  have q1 : UInt8.ofNat ((256 * (256 * (256 * d.toNat + e.toNat) + f.toNat) + g.toNat) /
      256 % 256) = f := by
    apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  have q0 : UInt8.ofNat ((256 * (256 * (256 * d.toNat + e.toNat) + f.toNat) + g.toNat) %
      256) = g := by
    apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  rw [q3, q2, q1, q0]

set_option maxRecDepth 100000 in
/-- The first entry from `0x400cdf`: the walk at `0x400cdf` has the parsed header with a nonzero
length the monitor accepts and `rbp = 0x4510c0`; the step is `r15 := r14`. The header is the
body read's lead, buffered by the monitor, and nothing of the body is read yet. -/
private theorem body_loop_entry {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.bodyLoop)
    (at_ : s.RIP.toNat = 0x400cdf) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have pc : s.RIP = 0x400cdf := BitVec.eq_of_toNat_eq at_
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400cdf inv.endpoint.refined.machine sel pc
    run (fun _ => rfl)
  have r15U : u.regValue .r15 = s.regValue .r14 := eff.writes
  have rbpK : u.regValue .rbp = s.regValue .rbp :=
    eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  have r13K : u.regValue .r13 = s.regValue .r13 :=
    eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  -- the walk at the source
  obtain ⟨_, walk, _⟩ := read_trace inv src
  have vis := walk.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat _ _ _ at vis
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400cdf = some .bodyBase from by decide +kernel] at vis
  obtain ⟨h0, s0, w0, trail, ⟨hdr, p, nz, ok, rbpS⟩⟩ := vis
  change s.regValue .rbp = 0x4510c0 at rbpS
  have r14S : s.regValue .r14 = BitVec.ofNat 64 (lenOf hdr) := p.r14
  have small : lenOf hdr < 2 ^ 32 := fromBE_lt (word_size p.size)
  have fed : Fed h0 h ((ReadPart.body (kindOf hdr) (lenOf hdr)).lead ++ ByteArray.empty) :=
    header_lead p.size p.magic ▸ p.fed
  have short : ByteArray.empty.size < lenOf hdr := Nat.pos_of_ne_zero nz
  have buf := buffered_of_fed trail.since.receiving ok small short fed
  -- the session and the cursor
  have sessU : (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session = (monAt installed h).session := by
    refine session_along h [⟨s,.run i,u,es⟩] (fun x m c call => ?_)
    rw [List.mem_singleton] at m
    subst m
    exact absurd rfl (ReadParts.call_not_run call i)
  have bufU : bytesAt u 0x4510c0 ByteArray.empty := by
    simpa only [bytesAt, memory, ext] using
      bytesAt_empty inv.endpoint.refined.machine sel 0x4510c0
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u
      (.body (kindOf hdr) (lenOf hdr)) 0x4510c0 ByteArray.empty := by
    refine ⟨by rw [sessU, buf.1], short, bufU, fun t' n' eq => ?_⟩
    cases eq
    rw [sessU, buf.1]
    exact ⟨ok, small⟩
  -- the descriptor and the cursor registers
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel (on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have r13U : ((u.regValue .r13).setWidth 32).toNat = ch.fd := by rw [r13K, fdS, one]
  have r15U' : (u.regValue .r15).toNat = lenOf hdr - ByteArray.empty.size := by
    rw [r15U, r14S, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have rbpU : (u.regValue .rbp).toNat = 0x4510c0 + ByteArray.empty.size := by
    rw [rbpK, rbpS]
    rfl
  -- the other fields are vacuous at `0x400ce2`
  have ip : u.RIP.toNat = 0x400ce2 := target
  have facts : Pid1Entries.quietPC 0x400ce2 = true ∧ 0x400ce2 ∉ ReleasePC.frameWrites ∧
      0x400ce2 ∉ ReleasePC.readWrapper ∧ 0x400ce2 ∉ ReleasePC.writeWrapper ∧
      0x400ce2 ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
      0x400ce2 ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ 0x400ce2 < ReleasePC.recordScrub := by
    decide
  obtain ⟨unmarked, frames, read, write, ret, sent, below⟩ := facts
  have none := Pid1Entries.enterSite_none_of_quiet (u := u) (by rw [ip]; exact unmarked)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  constructor
  · intro header _ hit
    cases header
    · refine ⟨.body (kindOf hdr) (lenOf hdr), 0x4510c0, ByteArray.empty, ch, rfl, cursorU, liveU,
        rfl, ?_, ?_⟩
      · change _ ∧ _ ∧ _
        exact ⟨r13U, rbpU, r15U'⟩
      · intro bad
        rw [ip] at bad
        change (0x400ce2 : Nat) = ReleasePC.bodyRead at bad
        exact absurd bad (by decide)
    · rw [ip] at hit
      exact absurd hit (by decide)
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ hit; rw [ip] at hit; exact (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ _ hit; rw [ip] at hit; exact (read hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (write hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (ret hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (sent hit).elim
  · intro _ lo _; rw [ip] at lo; exact (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

set_option maxRecDepth 100000 in
/-- The retry after `-EINTR` at `0x400cf4`: the walk at the source has the body read so far,
buffered by the monitor and in the receive buffer, and `r15`; `rbp` and `r14` are those of the
loop's top (`loop_regs`), so `rbp` is the buffer's address plus the bytes read so far. -/
private theorem body_loop_eintr {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.bodyLoop)
    (at_ : s.RIP.toNat = 0x400cf4) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have pc : s.RIP = 0x400cf4 := BitVec.eq_of_toNat_eq at_
  obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 4 0xec)
    inv.endpoint.refined.machine sel (by rw [at_]; decide) (by rw [at_]; decide)
    (by rw [pc]; decide +kernel) run
  have keep : ∀ r, u.regValue r = s.regValue r := fun r => by
    simp only [X86.State.regValue, gpr]
  have rip' : u.RIP = if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
      then JumpForm.target s.RIP (.jcc8 4 0xec)
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc8 4 0xec).length) := rip
  have taken : Taken 4 (Machine.ThreadContext.capture s) := by
    by_cases c : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
    · exact c
    · exfalso
      rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at rip'
      have fall : u.RIP.toNat = 0x400cf6 := by rw [rip', pc]; decide +kernel
      have ip : u.RIP.toNat = 0x400ce2 := target
      rw [fall] at ip
      exact absurd ip (by decide)
  -- the walk at the source
  obtain ⟨_, walk, _⟩ := read_trace inv src
  have vis := walk.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat _ _ _ at vis
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400cf4 = some .bodyEintr from by decide +kernel] at vis
  obtain ⟨h0, s0, w0, trail, ⟨t, n, copied, ok, small, short, _, r14, r15, eintr, _⟩, minus⟩ := vis
  obtain ⟨buf, held⟩ := eintr (minus taken)
  have r14' : s.regValue .r14 = BitVec.ofNat 64 n := r14
  have r15' : (s.regValue .r15).toNat + copied.size = n := r15
  -- `rbp` from the loop's top
  obtain ⟨nM, cM, smallM, shortM, r14M, rbpM, r15M⟩ := loop_regs inv src sel (by omega) (by omega)
  have nEq : nM = n := by
    have e := congrArg BitVec.toNat (r14M.symm.trans r14')
    simp only [BitVec.toNat_ofNat] at e
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le smallM (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by decide))] at e
  have cEq : cM = copied.size := by omega
  -- the session and the cursor
  have sessU : (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session = (monAt installed h).session := by
    refine session_along h [⟨s,.run i,u,es⟩] (fun x m c call => ?_)
    rw [List.mem_singleton] at m
    subst m
    exact absurd rfl (ReadParts.call_not_run call i)
  have bytes : bytesAt s 0x4510c0 copied := by
    by_cases pos : 0 < copied.size
    · exact held pos
    · have empty : copied = ByteArray.empty :=
        ByteArray.ext (Array.eq_empty_of_size_eq_zero (by
          change copied.size = 0
          omega))
      rw [empty]
      exact bytesAt_empty inv.endpoint.refined.machine sel 0x4510c0
  have bufU : bytesAt u 0x4510c0 copied := by
    simpa only [bytesAt, memory, ext] using bytes
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u (.body t n) 0x4510c0 copied := by
    refine ⟨by rw [sessU, buf.1], short, bufU, fun t' n' eq => ?_⟩
    cases eq
    rw [sessU, buf.1]
    exact ⟨ok, small⟩
  -- the descriptor and the cursor registers
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel (on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have r13U : ((u.regValue .r13).setWidth 32).toNat = ch.fd := by rw [keep, fdS, one]
  have r15U : (u.regValue .r15).toNat = n - copied.size := by rw [keep]; omega
  have rbpU : (u.regValue .rbp).toNat = 0x4510c0 + copied.size := by rw [keep, rbpM, cEq]
  -- the other fields are vacuous at `0x400ce2`
  have ip : u.RIP.toNat = 0x400ce2 := target
  have facts : Pid1Entries.quietPC 0x400ce2 = true ∧ 0x400ce2 ∉ ReleasePC.frameWrites ∧
      0x400ce2 ∉ ReleasePC.readWrapper ∧ 0x400ce2 ∉ ReleasePC.writeWrapper ∧
      0x400ce2 ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
      0x400ce2 ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ 0x400ce2 < ReleasePC.recordScrub := by
    decide
  obtain ⟨unmarked, frames, read, write, ret, sent, below⟩ := facts
  have none := Pid1Entries.enterSite_none_of_quiet (u := u) (by rw [ip]; exact unmarked)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  constructor
  · intro header _ hit
    cases header
    · refine ⟨.body t n, 0x4510c0, copied, ch, rfl, cursorU, liveU, rfl, ?_, ?_⟩
      · change _ ∧ _ ∧ _
        exact ⟨r13U, rbpU, r15U⟩
      · intro bad
        rw [ip] at bad
        change (0x400ce2 : Nat) = ReleasePC.bodyRead at bad
        exact absurd bad (by decide)
    · rw [ip] at hit
      exact absurd hit (by decide)
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ hit; rw [ip] at hit; exact (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ _ hit; rw [ip] at hit; exact (read hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (write hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (ret hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (sent hit).elim
  · intro _ lo _; rw [ip] at lo; exact (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

end ReadBody

open ReadBody

/-- A selected ordinary run step arriving at the body read loop preserves the parent wire
refinement. The loop's top has three sources: the first entry `0x400cdf`, the retry after
`-EINTR` `0x400cf4` and the loop back `0x400d0e`. -/
theorem read_loops_body_loop {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (ordinary : s.RIP ∉ CallSetup.syscallPCs)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.bodyLoop) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400cdf, 0x400cf4, 0x400d0e] [ReleasePC.bodyLoop] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on
    (List.mem_singleton.mpr target)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at from_
  rcases from_ with at_ | at_ | at_
  · exact body_loop_entry inv src hist sel run quiet on target at_
  · exact body_loop_eintr inv src hist sel run quiet on target at_
  · exact body_loop_next inv src hist sel run quiet on target at_

set_option maxHeartbeats 1000000 in
/-- A selected ordinary run step arriving at the body read call preserves the parent wire
refinement. -/
theorem read_loops_body_read {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (ordinary : s.RIP ∉ CallSetup.syscallPCs)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.bodyRead) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  -- the step `0x400ce8`: `rdx := r15`
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400ce8] [ReleasePC.bodyRead] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on
    (List.mem_singleton.mpr target)
  have at_ : s.RIP.toNat = 0x400ce8 := List.mem_singleton.mp from_
  have pc : s.RIP = 0x400ce8 := BitVec.eq_of_toNat_eq at_
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400ce8 inv.endpoint.refined.machine sel pc
    run (fun _ => rfl)
  have rdx : u.regValue .rdx = s.regValue .r15 := eff.writes
  have rdi : u.regValue .rdi = s.regValue .rdi := eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
  have rsi : u.regValue .rsi = s.regValue .rsi := eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  have rbp : u.regValue .rbp = s.regValue .rbp := eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  have r13 : u.regValue .r13 = s.regValue .r13 := eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  have r15 : u.regValue .r15 = s.regValue .r15 := eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  -- the loop's top: the anchor of `topRow`
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec0, sel0, anch0, regs0, bytes0, stay0, _⟩ :=
    Row.holds_src topRow topRow_closed (by simp [topRow]) top_calls (by simp [topRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400ce5, 0x400ce8, []⟩, by simp [topRow], (show 0x400ce5 ≤ s.RIP.toNat by omega),
        (show s.RIP.toNat ≤ 0x400ce8 by omega), List.nil_prefix⟩
  have top : ∃ p ∈ topRow.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch0 with ⟨_, a⟩ | ⟨_, bad, _⟩
    · exact a
    · simp [topRow] at bad
  obtain ⟨p0, mem0, lo0, hi0, _⟩ := top
  obtain rfl := List.mem_singleton.mp mem0
  have pc0 : e0.before.RIP = 0x400ce2 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi0 lo0)
  have ip0 : e0.before.RIP.toNat = 0x400ce2 := by rw [pc0]; rfl
  obtain ⟨eff0, ext0⟩ := Pid1Entries.plain F400980P1.row400ce2 inv0.endpoint.refined.machine sel0
    pc0 (PhaseSrc.anchor_step inv split dec0) (fun _ => rfl)
  have rdi0 : e0.after.regValue .rdi = e0.before.regValue .r13 := eff0.writes
  have rbp0 : e0.after.regValue .rbp = e0.before.regValue .rbp :=
    eff0.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  have r150 : e0.after.regValue .r15 = e0.before.regValue .r15 :=
    eff0.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  have rbpS : s.regValue .rbp = e0.after.regValue .rbp := regs0 .rbp (by simp [topRow])
  have r15S : s.regValue .r15 = e0.after.regValue .r15 := regs0 .r15 (by simp [topRow])
  have rdiS : s.regValue .rdi = e0.after.regValue .rdi := regs0 .rdi (by simp [topRow])
  -- `rsi := rbp` at `0x400ce5`
  obtain ⟨h2, e2, w2, rest2, i2, split2, inv2, dec2, sel2, anch2, regs2, _⟩ :=
    Row.holds_regs_src rsiRow rsiRow_closed (by simp [rsiRow]) rfl (by simp [rsiRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨.at 0x400ce8, by simp [rsiRow], (show 0x400ce8 ≤ s.RIP.toNat by omega),
        (show s.RIP.toNat ≤ 0x400ce8 by omega), List.nil_prefix⟩
  have arg : ∃ p ∈ rsiRow.anchors, onSpan h2 (Machine.ThreadContext.capture e2.before) p := by
    rcases anch2 with ⟨_, a⟩ | ⟨_, bad, _⟩
    · exact a
    · simp [rsiRow] at bad
  obtain ⟨p2, mem2, lo2, hi2, _⟩ := arg
  obtain rfl := List.mem_singleton.mp mem2
  have pc2 : e2.before.RIP = 0x400ce5 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi2 lo2)
  obtain ⟨eff2, _⟩ := Pid1Entries.plain F400980P1.row400ce5 inv2.endpoint.refined.machine sel2
    pc2 (PhaseSrc.anchor_step inv split2 dec2) (fun _ => rfl)
  have rsi2 : s.regValue .rsi = e2.after.regValue .rsi := regs2 .rsi (by simp [rsiRow])
  have rbp2 : s.regValue .rbp = e2.after.regValue .rbp := regs2 .rbp (by simp [rsiRow])
  have wr2 : e2.after.regValue .rsi = e2.before.regValue .rbp := eff2.writes
  have k2 : e2.after.regValue .rbp = e2.before.regValue .rbp :=
    eff2.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  have rsiS : s.regValue .rsi = s.regValue .rbp := by rw [rsi2, rbp2, wr2, k2]
  -- the wire cut at the loop's top
  obtain ⟨p, base, copied, ch0, ppc, cursor, _, baseEq, regsP, _⟩ :=
    (inv0.endpoint.refined.wire (nonempty_at inv0 ip0)).readLoop false sel0 (by rw [ip0]; decide)
  cases p with
  | header => exact absurd ppc (by decide)
  | body t n =>
  change base = 0x4510c0 at baseEq
  subst baseEq
  obtain ⟨_, rbpA, r15A⟩ := regsP
  have rbpA' : (e0.before.regValue .rbp).toNat = 0x4510c0 + copied.size := rbpA
  have r15A' : (e0.before.regValue .r15).toNat = n - copied.size := r15A
  -- the session is the anchor's
  have sess : (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session = (monAt installed h0).session := by
    have peer : ∀ x ∈ e0 :: (rest ++ [⟨s,.run i,u,es⟩]), ∀ c, x.call = some c → c.tid ≠ pid1 := by
      intro x mem c call
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | old | rfl
      · exact absurd dec0 (ReadParts.call_not_run call i0)
      · exact rest_peer top_noSys src split stay0 x old c call
      · exact absurd rfl (ReadParts.call_not_run call i)
    rw [show h ++ [⟨s,.run i,u,es⟩] = h0 ++ e0 :: (rest ++ [⟨s,.run i,u,es⟩]) by rw [split]; simp]
    exact session_along h0 _ peer
  -- the buffer
  have bound := ReadParts.lengthOk_bound (cursor.header t n rfl).1
  have short : copied.size < n := cursor.remaining
  have buf0 : bytesAt e0.after 0x4510c0 copied := by
    simpa only [bytesAt, memory, ext0] using cursor.buffer
  obtain ⟨tk, found, _⟩ := src.machine.pid1.pid1Process.task
  have anchor : (Control.gateByte s 0x451040).isSome = true :=
    inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  have bufS : bytesAt s 0x4510c0 copied :=
    ReadParts.bytesAt_keep buf0 ⟨_, anchor⟩ fun j lt => bytes0 _
      ⟨(0x4510c0, 0x5510d0), by simp [topRow], show (0x4510c0 : Nat) ≤ 0x4510c0 + j by omega,
        show 0x4510c0 + j < (0x5510d0 : Nat) by omega⟩
  have bufU : bytesAt u 0x4510c0 copied := by
    simpa only [bytesAt, memory, ext] using bufS
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u (.body t n) 0x4510c0 copied :=
    ⟨by rw [sess]; exact cursor.pending, cursor.remaining, bufU, by rw [sess]; exact cursor.header⟩
  -- the descriptor
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel (on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have fd0 := fd_one inv0 (src_prefix src split) sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)
  have r13U : ((u.regValue .r13).setWidth 32).toNat = ch.fd := by rw [r13, fdS, one]
  have rbpU : (u.regValue .rbp).toNat = 0x4510c0 + copied.size := by rw [rbp, rbpS, rbp0]; exact rbpA'
  have r15U : (u.regValue .r15).toNat = n - copied.size := by rw [r15, r15S, r150]; exact r15A'
  have rdiU : ((u.regValue .rdi).setWidth 32).toNat = ch.fd := by rw [rdi, rdiS, rdi0, fd0, one]
  have rsiU : (u.regValue .rsi).toNat = 0x4510c0 + copied.size := by
    rw [rsi, rsiS, rbpS, rbp0]; exact rbpA'
  have rdxU : (u.regValue .rdx).toNat = n - copied.size := by rw [rdx, r15S, r150]; exact r15A'
  -- the other fields are vacuous at `0x400ceb`
  have ip : u.RIP.toNat = 0x400ceb := target
  have facts : Pid1Entries.quietPC 0x400ceb = true ∧ 0x400ceb ∉ ReleasePC.frameWrites ∧
      0x400ceb ∉ ReleasePC.readWrapper ∧ 0x400ceb ∉ ReleasePC.writeWrapper ∧
      0x400ceb ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
      0x400ceb ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ 0x400ceb < ReleasePC.recordScrub := by
    decide
  obtain ⟨unmarked, frames, read, write, ret, sent, below⟩ := facts
  have none := Pid1Entries.enterSite_none_of_quiet (u := u) (by rw [ip]; exact unmarked)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  constructor
  · intro header _ hit
    cases header
    · refine ⟨.body t n, 0x4510c0, copied, ch, rfl, cursorU, liveU, rfl, ?_, ?_⟩
      · change _ ∧ _ ∧ _
        exact ⟨r13U, rbpU, r15U⟩
      · intro _
        exact ⟨rdiU, rsiU, rdxU⟩
    · rw [ip] at hit
      exact absurd hit (by decide)
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ hit; rw [ip] at hit; exact (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ _ hit; rw [ip] at hit; exact (read hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (write hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (ret hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (sent hit).elim
  · intro _ lo _; rw [ip] at lo; exact (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
