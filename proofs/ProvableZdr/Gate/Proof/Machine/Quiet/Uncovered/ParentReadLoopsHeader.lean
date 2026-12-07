import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentMarks
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteFd
import ProvableZdr.Gate.Proof.Machine.Cut.PeerMonitor
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # The parent's header read loop

The header half of `ParentReadLoops.read_loops`: a selected ordinary run step that arrives at the
header read loop (`ReleasePC.headerLoop = 0x400b70`) or at its read call
(`ReleasePC.headerRead = 0x400b79`) preserves the parent wire refinement.

```
0x400b6f  nop                      ; HeaderPrep: fd in r15, r12 = rsp + 8, r13 = 8
0x400b70  mov rdi, r15             ; the loop's top
0x400b73  mov rsi, r12
0x400b76  mov rdx, r13
0x400b79  call read                ; the header read call
0x400b7e  cmp rax, -4
0x400b82  je 0x400b70              ; retry after -EINTR
0x400b84  test rax, rax
0x400b87  jle fail
0x400b8d  cmp r13, rax
0x400b90  jb fail
0x400b96  add r12, rax
0x400b99  sub r13, rax
0x400b9c  jne 0x400b70             ; the loop back
```

* The descriptor: `r15` is assigned neither in the header setup and loop nor in the read wrapper
  (`fdRow`). It comes from the boot ingress `0x400b56`, where the activation's live descriptor is
  1 (`activation_fd`, `activation_number`), or from the record loop's reload `0x40113f` of the
  CONFIG word, whose low half is 1 (`session_fd`).
* `RSP` is `0x44bfa0` throughout (`rsp_main`), so the header buffer is `0x44bfa8`.
* The read CALL `0x400b79` from `0x400b76`: the wire cut `readLoop` at the loop's top `0x400b70`
  (`topRow`'s anchor) has the cursor, the buffer bytes, `r12` and `r13`; PID 1 makes no syscall
  until the CALL, so the session stays; `rsi := r12` at `0x400b73` (`rsiRow`), `rdx := r13`.
* `r12 + r13 = 0x44bfb0` from the loop's top through the bound check `0x400b90` (`loop_regs`) and
  through the addition `0x400b96` and the subtraction `0x400b99` (`bottom_sum`, by `frame_ctx`).
* The loop back `0x400b9c`: the walk's `hdrNext` clause has the header bytes read so far, fed to
  the monitor and in the buffer; the taken `jne` makes them short of 8, so the monitor buffers
  them (`partial_header`).
* The retry after `-EINTR` `0x400b82`: the walk's `hdrEintr` clause has the buffered bytes, and
  its `HeaderRet` keeps them in the header buffer on `-EINTR`.

The helpers `session_along`, `rest_peer`, `inv_split`, `first_split`, `visible_back`, `frame_ctx`
and `anchor_pc` are COPIES of the private helpers of `ParentReadLoopsBody`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Census Pid1Entries
  Sub.Kept

namespace ReadHeader

/-! ### History facts (copied from `ParentReadLoopsBody`) -/

private theorem nonempty_at {h s w} (inv : Invariant installed h s w)
    (pc : s.RIP.toNat = 0x400b70) : h ≠ [] := by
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

/-! ### PID 1's context between its own steps (copied from `ParentReadLoopsBody`) -/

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
private theorem frame_ctx {r : Row} {q a q' : Nat} (live : r.live = [.at q])
    (anchors : r.anchors = [.at a])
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

private theorem anchor_pc {r : Row} {a : Nat} (anchors : r.anchors = [.at a]) {h0 : List Edge}
    {e0 : Edge} (anch : r.Anchored h0 e0) (none : r.returns = []) : e0.before.RIP.toNat = a := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, bad, _⟩
  · rw [anchors] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_antisymm hi lo
  · rw [none] at bad
    exact absurd bad List.not_mem_nil

private theorem cancel_add_sub (x y a : BitVec 64) : x + a + (y - a) = x + y := by bv_omega

/-! ### The stack pointer -/

/-- `RSP` is `0x44bfa0` at a selected PID 1 where the stack table says so. -/
private theorem rsp_main {h s} (src : SourceFacts h s) (sel : Control.selected s) {pc : Nat}
    (ip : s.RIP.toNat = pc) (e : Sub.Pid1Stack.rspIn pc = (0x44bfa0, 0x44bfa0)) :
    (s.regValue .rsp).toNat = 0x44bfa0 := by
  have r := Sub.Pid1Stack.rsp_in_of_selected (parts_of_src src).frames.2.1 sel
  rw [ip, e] at r
  exact Nat.le_antisymm r.2 r.1

/-! ### The descriptor -/

set_option maxRecDepth 100000 in
private theorem header_on_session : (⟨0x400b5d, 0x400be6, []⟩ : Span) ∈ sessionRow.live := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem reload_on_session : (⟨0x400e7a, 0x401146, []⟩ : Span) ∈ sessionRow.live := by
  decide +kernel

private theorem on_session {h : List Edge} {s : KernelState} {lo hi : Nat}
    (mem : (⟨lo, hi, []⟩ : Span) ∈ sessionRow.live) (l : lo ≤ s.RIP.toNat) (r : s.RIP.toNat ≤ hi) :
    ∃ p ∈ sessionRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
  ⟨_, mem, l, r, List.nil_prefix⟩

/-- `r15` from the boot ingress `0x400b56` or the record loop's reload `0x40113f`, over the header
setup, the header loop and the header read's wrapper. -/
private def fdRow : Row where
  anchors := [.at 0x400b56, .at 0x40113f]
  live := [⟨0x400b5d, 0x400b9c, []⟩, ⟨0x4000c0, 0x4000d0, [0x400b79]⟩, .at 0x401146]
  regs := [.r15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fdRow_closed : fdRow.closed = true := by decide +kernel

/-- In the header setup and loop `r15` holds the session descriptor 1. -/
private theorem fd_one {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (lo : 0x400b5d ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400b9c) :
    ((s.regValue .r15).setWidth 32).toNat = 1 := by
  obtain ⟨pre, e, v, rest, i, split, inv0, dec, on0, anch, regs, _⟩ :=
    Row.holds_regs_src fdRow fdRow_closed (by simp [fdRow]) rfl (by simp [fdRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400b5d, 0x400b9c, []⟩, by simp [fdRow], lo, hi, List.nil_prefix⟩
  have reg : s.regValue .r15 = e.after.regValue .r15 := regs .r15 (by simp [fdRow])
  rcases anch with ⟨_, p, mem, plo, phi, _⟩ | ⟨_, bad, _⟩
  · simp only [fdRow, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · -- the boot ingress: the activation's live descriptor is 1
      have pc : e.before.RIP = 0x400b56 := BitVec.eq_of_toNat_eq (Nat.le_antisymm phi plo)
      have eff := (F400980P0.row400b56.step inv0.endpoint.refined.machine on0 pc
        (PhaseSrc.anchor_step inv split dec)).1
      have keep : e.after.regValue .r15 = e.before.regValue .r15 :=
        eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
      obtain ⟨ch, live, _, fd, _⟩ := activation_fd inv src split dec on0 pc
      have source0 := src_prefix src split
      have agree : Sub.Pid1FdSources.SourceAgreement := fun ix sx =>
        Sub.Pid1Table.ledgerAgrees_of_history ix sx.prefixMachine
      have one := activation_number (agree inv0 source0)
        (Sub.Pid1FdSources.sessionInit_slots_of_agreement agree inv0 source0 on0
          (congrArg BitVec.toNat pc)) live
      rw [reg, keep, fd, one]
    · -- the record loop's reload of the CONFIG word
      have pc : e.before.RIP = 0x40113f := BitVec.eq_of_toNat_eq (Nat.le_antisymm phi plo)
      have load : e.after.regValue .r15 = memLoad e.before.external 0x44e010 64 :=
        (F400980P2.row40113f.step inv0.endpoint.refined.machine on0 pc
          (PhaseSrc.anchor_step inv split dec)).1.writes
      rw [reg, load]
      exact (session_fd inv0 (src_prefix src split) on0
        (on_session reload_on_session (by rw [pc]; decide) (by rw [pc]; decide))).1
  · simp [fdRow] at bad

/-! ### The cursor registers -/

/-- From the loop's top `0x400b70` through the read call to the bound check `0x400b90`. -/
private def loopRow : Row where
  anchors := [.at 0x400b70]
  live := [⟨0x400b73, 0x400b90, []⟩, ⟨0x4000c0, 0x4000d0, [0x400b79]⟩]
  regs := [.r12, .r13]

/-- The addition `0x400b96` right after the bound check. -/
private def addRow : Row where
  anchors := [.at 0x400b90]
  live := [.at 0x400b96]

/-- The subtraction `0x400b99` right after the addition. -/
private def subRow : Row where
  anchors := [.at 0x400b96]
  live := [.at 0x400b99]

/-- The loop back `0x400b9c` after the subtraction. -/
private def bottomRow : Row where
  anchors := [.at 0x400b99]
  live := [.at 0x400b9c]
  regs := [.r12, .r13]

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

/-- From the loop's top through the bound check, `r12` points `k` bytes into the header buffer
and `r13` counts the `8 - k` bytes still missing. -/
private theorem loop_regs {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t) (lo : 0x400b73 ≤ t.RIP.toNat) (hi : t.RIP.toNat ≤ 0x400b90) :
    ∃ k, k < 8 ∧ (t.regValue .r12).toNat = 0x44bfa8 + k ∧ (t.regValue .r13).toNat = 8 - k := by
  obtain ⟨hM, eM, wM, restM, iM, splitM, invM, decM, selM, anchM, regsM, _⟩ :=
    Row.holds_regs_src loopRow loopRow_closed (by simp [loopRow]) rfl (by simp [loopRow]) inv src _
      (here_capture sel) ⟨⟨0x400b73, 0x400b90, []⟩, by simp [loopRow], lo, hi, List.nil_prefix⟩
  have ipM : eM.before.RIP.toNat = 0x400b70 := anchor_pc rfl anchM rfl
  have pcM : eM.before.RIP = 0x400b70 := BitVec.eq_of_toNat_eq ipM
  obtain ⟨effM, _⟩ := Pid1Entries.plain F400980P0.row400b70 invM.endpoint.refined.machine selM
    pcM (PhaseSrc.anchor_step inv splitM decM) (fun _ => rfl)
  have r12M : eM.after.regValue .r12 = eM.before.regValue .r12 :=
    effM.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have r13M : eM.after.regValue .r13 = eM.before.regValue .r13 :=
    effM.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  have r12T : t.regValue .r12 = eM.after.regValue .r12 := regsM .r12 (by simp [loopRow])
  have r13T : t.regValue .r13 = eM.after.regValue .r13 := regsM .r13 (by simp [loopRow])
  obtain ⟨p, base, cM, _, ppc, cursor, _, baseEq, regsP, _⟩ :=
    (invM.endpoint.refined.wire (nonempty_at invM ipM)).readLoop true selM (by rw [ipM]; decide)
  cases p with
  | body _ _ => exact absurd (show ReleasePC.bodyRead = ReleasePC.headerRead from ppc) (by decide)
  | header =>
  have rspM := rsp_main (src_prefix src splitM) selM ipM (by decide)
  have baseV : base = 0x44bfa8 := by
    change base = (eM.before.regValue .rsp).toNat + 8 at baseEq
    rw [baseEq, rspM]
  subst baseV
  obtain ⟨_, r12A, r13A⟩ := regsP
  have short : cM.size < 8 := cursor.remaining
  refine ⟨cM.size, short, ?_, ?_⟩
  · rw [r12T, r12M]; exact r12A
  · rw [r13T, r13M]; exact r13A

/-- PID 1's own step at the addition `0x400b96` stays selected and moves to `0x400b99`. -/
private theorem next_add {g w'} {x : Edge} (invx : Invariant installed g x.before w')
    (selx : Control.selected x.before) (pcx : x.before.RIP.toNat = 0x400b96) (j : StepInputs)
    (dj : x.decision = .run j) (stepx : Engine.step P x.before x.decision = .next x.after x.events) :
    Control.selected x.after ∧ x.after.RIP.toNat = 0x400b99 := by
  rw [dj] at stepx
  have pc : x.before.RIP = 0x400b96 := BitVec.eq_of_toNat_eq pcx
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P0.row400b96 invx.endpoint.refined.machine selx pc
    stepx (fun _ => rfl)
  have rip : x.after.RIP = 0x400b99 := eff.rip
  exact ⟨by unfold Control.selected; rw [ext]; exact selx, by rw [rip]; rfl⟩

/-- PID 1's own step at the subtraction `0x400b99` stays selected and moves to `0x400b9c`. -/
private theorem next_sub {g w'} {x : Edge} (invx : Invariant installed g x.before w')
    (selx : Control.selected x.before) (pcx : x.before.RIP.toNat = 0x400b99) (j : StepInputs)
    (dj : x.decision = .run j) (stepx : Engine.step P x.before x.decision = .next x.after x.events) :
    Control.selected x.after ∧ x.after.RIP.toNat = 0x400b9c := by
  rw [dj] at stepx
  have pc : x.before.RIP = 0x400b99 := BitVec.eq_of_toNat_eq pcx
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P0.row400b99 invx.endpoint.refined.machine selx pc
    stepx (fun _ => rfl)
  have rip : x.after.RIP = 0x400b9c := eff.rip
  exact ⟨by unfold Control.selected; rw [ext]; exact selx, by rw [rip]; rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- At the loop back `0x400b9c`, `r12 + r13` is the end of the header buffer: the addition
`0x400b96` and the subtraction `0x400b99` keep the sum the loop's top set. -/
private theorem bottom_sum {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (at_ : s.RIP.toNat = 0x400b9c) :
    (s.regValue .r12 + s.regValue .r13).toNat = 0x44bfb0 := by
  -- the subtraction `0x400b99`
  obtain ⟨hX, eX, wX, restX, iX, splitX, invX, decX, selX, anchX, regsX, _⟩ :=
    Row.holds_regs_src bottomRow bottomRow_closed (by simp [bottomRow]) rfl (by simp [bottomRow])
      inv src _ (here_capture sel)
      ⟨.at 0x400b9c, by simp [bottomRow], (show 0x400b9c ≤ s.RIP.toNat by omega),
        (show s.RIP.toNat ≤ 0x400b9c by omega), List.nil_prefix⟩
  have ipX : eX.before.RIP.toNat = 0x400b99 := anchor_pc rfl anchX rfl
  have pcX : eX.before.RIP = 0x400b99 := BitVec.eq_of_toNat_eq ipX
  obtain ⟨effX, _⟩ := Pid1Entries.plain F400980P0.row400b99 invX.endpoint.refined.machine selX pcX
    (PhaseSrc.anchor_step inv splitX decX) (fun _ => rfl)
  have subX : eX.after.regValue .r13 = eX.before.regValue .r13 - eX.before.regValue .rax :=
    effX.writes
  have r12X : eX.after.regValue .r12 = eX.before.regValue .r12 :=
    effX.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have sR12 : s.regValue .r12 = eX.after.regValue .r12 := regsX .r12 (by simp [bottomRow])
  have sR13 : s.regValue .r13 = eX.after.regValue .r13 := regsX .r13 (by simp [bottomRow])
  have srcX := src_prefix src splitX
  -- the addition `0x400b96`
  obtain ⟨hY, eY, wY, restY, iY, splitY, invY, decY, selY, anchY, _, _, stayY, noY⟩ :=
    Row.holds_regs_src subRow subRow_closed (by simp [subRow]) rfl (by simp [subRow])
      invX srcX _ (here_capture selX)
      ⟨.at 0x400b99, by simp [subRow], (show 0x400b99 ≤ eX.before.RIP.toNat by omega),
        (show eX.before.RIP.toNat ≤ 0x400b99 by omega), List.nil_prefix⟩
  have ipY : eY.before.RIP.toNat = 0x400b96 := anchor_pc rfl anchY rfl
  have pcY : eY.before.RIP = 0x400b96 := BitVec.eq_of_toNat_eq ipY
  obtain ⟨effY, extY⟩ := Pid1Entries.plain F400980P0.row400b96 invY.endpoint.refined.machine selY
    pcY (PhaseSrc.anchor_step invX splitY decY) (fun _ => rfl)
  have addY : eY.after.regValue .r12 = eY.before.regValue .r12 + eY.before.regValue .rax :=
    effY.writes
  have raxY : eY.after.regValue .rax = eY.before.regValue .rax :=
    effY.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have r13Y : eY.after.regValue .r13 = eY.before.regValue .r13 :=
    effY.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  have ripY : eY.after.RIP = 0x400b99 := effY.rip
  have selYa : Control.selected eY.after := by unfold Control.selected; rw [extY]; exact selY
  have invX' : Invariant installed (hY ++ eY :: restY) eX.before wX := splitY ▸ invX
  have srcX' : SourceFacts (hY ++ eY :: restY) eX.before := splitY ▸ srcX
  have frameY := frame_ctx (r := subRow) (q' := 0x400b9c) rfl rfl ⟨by decide, by decide⟩
    (by decide +kernel) (by decide +kernel) next_sub invX' srcX' selX ipX selYa
    (by rw [ripY]; decide +kernel) stayY noY
  have fY : ∀ r, eX.before.regValue r = eY.after.regValue r := fun r =>
    congrArg (fun c : Machine.ThreadContext => c.get r) frameY
  have srcY := src_prefix srcX splitY
  -- the bound check `0x400b90`
  obtain ⟨hZ, eZ, wZ, restZ, iZ, splitZ, invZ, decZ, selZ, anchZ, _, _, stayZ, noZ⟩ :=
    Row.holds_regs_src addRow addRow_closed (by simp [addRow]) rfl (by simp [addRow])
      invY srcY _ (here_capture selY)
      ⟨.at 0x400b96, by simp [addRow], (show 0x400b96 ≤ eY.before.RIP.toNat by omega),
        (show eY.before.RIP.toNat ≤ 0x400b96 by omega), List.nil_prefix⟩
  have ipZ : eZ.before.RIP.toNat = 0x400b90 := anchor_pc rfl anchZ rfl
  have pcZ : eZ.before.RIP = 0x400b90 := BitVec.eq_of_toNat_eq ipZ
  obtain ⟨_, extZ, gprZ, ripZ⟩ := Receive.jumpForm_step_exact (.jcc32 2 0xfffffe10)
    invZ.endpoint.refined.machine selZ (by rw [ipZ]; decide) (by rw [ipZ]; decide)
    (by rw [pcZ]; decide +kernel) (PhaseSrc.anchor_step invY splitZ decZ)
  have kZ : ∀ r, eZ.after.regValue r = eZ.before.regValue r := fun r => by
    simp only [X86.State.regValue, gprZ]
  have selZa : Control.selected eZ.after := by unfold Control.selected; rw [extZ]; exact selZ
  have ripZ' : eZ.after.RIP = if condHolds 2 (StatusFlags.ofRFLAGS eZ.before.RFLAGS) = true
      then JumpForm.target eZ.before.RIP (.jcc32 2 0xfffffe10)
      else BitVec.add eZ.before.RIP (BitVec.ofNat 64 (JumpForm.jcc32 2 0xfffffe10).length) := ripZ
  have reachedZ : ReleasePC.reached eZ.after.RIP.toNat = true := by
    rw [ripZ', pcZ]
    split <;> decide +kernel
  have invY' : Invariant installed (hZ ++ eZ :: restZ) eY.before wY := splitZ ▸ invY
  have srcY' : SourceFacts (hZ ++ eZ :: restZ) eY.before := splitZ ▸ srcY
  have frameZ := frame_ctx (r := addRow) (q' := 0x400b99) rfl rfl ⟨by decide, by decide⟩
    (by decide +kernel) (by decide +kernel) next_add invY' srcY' selY ipY selZa reachedZ stayZ noZ
  have fZ : ∀ r, eY.before.regValue r = eZ.after.regValue r := fun r =>
    congrArg (fun c : Machine.ThreadContext => c.get r) frameZ
  have srcZ := src_prefix srcY splitZ
  -- the loop's top
  obtain ⟨k, small, r12Z, r13Z⟩ := loop_regs invZ srcZ selZ (by omega) (by omega)
  simp only [sR12, sR13, r12X, subX, fY, addY, raxY, r13Y, fZ, kZ]
  rw [cancel_add_sub, BitVec.toNat_add, r12Z, r13Z]
  have two : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [two]
  omega

/-! ### The arrivals -/

/-- No bytes lie anywhere in PID 1's memory (a copy of `KfSigkill.bytesAt_empty`). -/
private theorem bytes_empty {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (addr : Nat) : bytesAt s addr ByteArray.empty := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact Receive.bytesAt_of_observed_bytes ht hsp (fun i => Fin.elim0 i)


/-- The fields of the refinement other than `readLoop`, `record` and `attested` are vacuous at
the loop's top `0x400b70`. -/
private theorem top_facts : Pid1Entries.quietPC 0x400b70 = true ∧ 0x400b70 ∉ ReleasePC.frameWrites ∧
    0x400b70 ∉ ReleasePC.readWrapper ∧ 0x400b70 ∉ ReleasePC.writeWrapper ∧
    0x400b70 ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
    0x400b70 ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ 0x400b70 < ReleasePC.recordScrub := by
  decide

/-- The refinement at the loop's top from the cursor, the descriptor and the registers. -/
private theorem at_top {h s w i u es} (inv : Invariant installed h s w) (hist : h ≠ [])
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u)
    (ip : u.RIP.toNat = 0x400b70) (ext : u.external = s.external) {copied : ByteArray}
    {ch : SessionFd}
    (cursor : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u .header 0x44bfa8 copied)
    (live : ch.live installed u) (rsp : (u.regValue .rsp).toNat = 0x44bfa0)
    (r15 : ((u.regValue .r15).setWidth 32).toNat = ch.fd)
    (r12 : (u.regValue .r12).toNat = 0x44bfa8 + copied.size)
    (r13 : (u.regValue .r13).toNat = 8 - copied.size) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨unmarked, frames, read, write, ret, sent, below⟩ := top_facts
  have none := Pid1Entries.enterSite_none_of_quiet (u := u) (by rw [ip]; exact unmarked)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  have baseU : (0x44bfa8 : Nat) = (u.regValue .rsp).toNat + 8 := by rw [rsp]
  constructor
  · intro header _ hit
    cases header
    · rw [ip] at hit
      exact absurd hit (by decide)
    · refine ⟨.header, 0x44bfa8, copied, ch, rfl, cursor, live, baseU, ?_, ?_⟩
      · change _ ∧ _ ∧ _
        exact ⟨r15, r12, r13⟩
      · intro bad
        rw [ip] at bad
        change (0x400b70 : Nat) = ReleasePC.headerRead at bad
        exact absurd bad (by decide)
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ hit; rw [ip] at hit; exact (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ _ hit; rw [ip] at hit; exact (read hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (write hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (ret hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (sent hit).elim
  · intro _ lo _; rw [ip] at lo; exact (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

/-- The run step keeps the session: it completes no call. -/
private theorem session_run {h s i u es} :
    (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session = (monAt installed h).session := by
  refine session_along h [⟨s,.run i,u,es⟩] (fun x m c call => ?_)
  rw [List.mem_singleton] at m
  subst m
  exact absurd rfl (ReadParts.call_not_run call i)

set_option maxRecDepth 100000 in
/-- The retry after `-EINTR` at `0x400b82`. -/
theorem header_loop_eintr {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.headerLoop)
    (at_ : s.RIP.toNat = 0x400b82) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have pc : s.RIP = 0x400b82 := BitVec.eq_of_toNat_eq at_
  obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 4 0xec)
    inv.endpoint.refined.machine sel (by rw [at_]; decide) (by rw [at_]; decide)
    (by rw [pc]; decide +kernel) run
  have keep : ∀ r, u.regValue r = s.regValue r := fun r => by
    simp only [X86.State.regValue, gpr]
  have rip' : u.RIP = if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
      then JumpForm.target s.RIP (.jcc8 4 0xec)
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc8 4 0xec).length) := rip
  have ip : u.RIP.toNat = 0x400b70 := target
  have taken : Taken 4 (Machine.ThreadContext.capture s) := by
    by_cases c : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
    · exact c
    · exfalso
      rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at rip'
      have fall : u.RIP.toNat = 0x400b84 := by rw [rip', pc]; decide +kernel
      rw [fall] at ip
      exact absurd ip (by decide)
  -- the walk at the source
  obtain ⟨_, walk, _⟩ := read_trace inv src
  have vis := walk.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat _ _ _ at vis
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400b82 = some .hdrEintr from by decide +kernel] at vis
  obtain ⟨_, _, _, _, ⟨A, short, sum, eintr, _⟩, minus⟩ := vis
  have rax : (s.regValue .rax).toInt = -4 := minus taken
  obtain ⟨buffered, held⟩ := eintr rax
  have pend : (monAt installed h).session.pending = A := by rw [buffered.1]
  have sum' : (s.regValue .r13).toNat + A.size = 8 := sum
  -- the cursor: the walk keeps the buffered bytes in the header buffer
  have bytes : bytesAt s 0x44bfa8 A := by
    by_cases z : A.size = 0
    · rw [ByteArray.size_eq_zero_iff.mp z]
      exact bytes_empty inv.endpoint.refined.machine sel _
    · exact held (Nat.pos_of_ne_zero z)
  have bufU : bytesAt u 0x44bfa8 A := by
    simpa only [bytesAt, memory, ext] using bytes
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u .header 0x44bfa8 A := by
    refine ⟨?_, short, bufU, fun _ _ eq => nomatch eq⟩
    rw [session_run, pend]
    change A = ByteArray.empty ++ A
    rw [ByteArray.empty_append]
  -- the descriptor and the registers
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel
    (on_session header_on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have rspU : (u.regValue .rsp).toNat = 0x44bfa0 := by
    rw [keep]; exact rsp_main src sel at_ (by decide)
  obtain ⟨k, small, r12S, r13S⟩ := loop_regs inv src sel (by omega) (by omega)
  exact at_top inv hist quiet on ip ext cursorU liveU rspU (by rw [keep, fdS, one])
    (by rw [keep]; omega) (by rw [keep]; omega)

set_option maxRecDepth 100000 in
/-- The loop back at `0x400b9c`. -/
theorem header_loop_next {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.headerLoop)
    (at_ : s.RIP.toNat = 0x400b9c) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have pc : s.RIP = 0x400b9c := BitVec.eq_of_toNat_eq at_
  obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 5 0xd2)
    inv.endpoint.refined.machine sel (by rw [at_]; decide) (by rw [at_]; decide)
    (by rw [pc]; decide +kernel) run
  have keep : ∀ r, u.regValue r = s.regValue r := fun r => by
    simp only [X86.State.regValue, gpr]
  have rip' : u.RIP = if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
      then JumpForm.target s.RIP (.jcc8 5 0xd2)
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc8 5 0xd2).length) := rip
  have ip : u.RIP.toNat = 0x400b70 := target
  have taken : Taken 5 (Machine.ThreadContext.capture s) := by
    by_cases c : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
    · exact c
    · exfalso
      rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at rip'
      have fall : u.RIP.toNat = 0x400b9e := by rw [rip', pc]; decide +kernel
      rw [fall] at ip
      exact absurd ip (by decide)
  -- the walk at the source
  obtain ⟨_, walk, _⟩ := read_trace inv src
  have vis := walk.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat _ _ _ at vis
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400b9c = some .hdrNext from by decide +kernel] at vis
  obtain ⟨h0, _, _, trail, ⟨A, _, sum, fed, bytes, iff⟩⟩ := vis
  have r13ne := iff.mp taken
  have sum' : (s.regValue .r13).toNat + A.size = 8 := sum
  have short : A.size < 8 := by
    have nz : (s.regValue .r13).toNat ≠ 0 := fun z =>
      r13ne (BitVec.eq_of_toNat_eq (by exact z))
    omega
  -- the monitor buffers the short header
  have part := Contracts.Wire.partial_header
    (s := {(monAt installed h0).session with pending := .empty}) trail.since.receiving A
    (by change (ByteArray.empty ++ A).size < 8; rw [ByteArray.empty_append]; exact short)
  have pend : (monAt installed h).session.pending = A := by
    rw [fed.1, part]
    change ByteArray.empty ++ A = A
    rw [ByteArray.empty_append]
  -- the cursor
  have bufU : bytesAt u 0x44bfa8 A := by
    simpa only [bytesAt, memory, ext] using bytes
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u .header 0x44bfa8 A := by
    refine ⟨?_, short, bufU, fun _ _ eq => nomatch eq⟩
    rw [session_run, pend]
    change A = ByteArray.empty ++ A
    rw [ByteArray.empty_append]
  -- the descriptor and the registers
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel
    (on_session header_on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have rspU : (u.regValue .rsp).toNat = 0x44bfa0 := by
    rw [keep]; exact rsp_main src sel at_ (by decide)
  have sumS := bottom_sum inv src sel at_
  have r12U : (u.regValue .r12).toNat = 0x44bfa8 + A.size := by
    rw [keep]
    rw [BitVec.toNat_add] at sumS
    have lt := (s.regValue .r12).isLt
    have two : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [two] at sumS lt
    omega
  exact at_top inv hist quiet on ip ext cursorU liveU rspU (by rw [keep, fdS, one]) r12U
    (by rw [keep]; omega)

/-! ### The read call -/

/-- From the loop's top `0x400b70` to the read CALL: the cursor registers, `rdi` and the header
buffer. -/
private def topRow : Row where
  anchors := [.at 0x400b70]
  live := [⟨0x400b73, 0x400b76, []⟩]
  regs := [.r12, .r13, .rdi]
  bytes := [(0x44bfa8, 0x44bfb0)]

/-- `rsi := r12` at `0x400b73`. -/
private def rsiRow : Row where
  anchors := [.at 0x400b73]
  live := [.at 0x400b76]
  regs := [.rsi, .r12]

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

/-- The fields of the refinement other than `readLoop`, `record` and `attested` are vacuous at
the read CALL `0x400b79`. -/
private theorem call_facts : Pid1Entries.quietPC 0x400b79 = true ∧
    0x400b79 ∉ ReleasePC.frameWrites ∧
    0x400b79 ∉ ReleasePC.readWrapper ∧ 0x400b79 ∉ ReleasePC.writeWrapper ∧
    0x400b79 ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
    0x400b79 ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ 0x400b79 < ReleasePC.recordScrub := by
  decide

set_option maxHeartbeats 1000000 in
/-- The read CALL from `0x400b76`: `rdx := r13`. -/
theorem header_read {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.headerRead)
    (at_ : s.RIP.toNat = 0x400b76) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have pc : s.RIP = 0x400b76 := BitVec.eq_of_toNat_eq at_
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P0.row400b76 inv.endpoint.refined.machine sel pc
    run (fun _ => rfl)
  have rdx : u.regValue .rdx = s.regValue .r13 := eff.writes
  have rdi : u.regValue .rdi = s.regValue .rdi :=
    eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
  have rsi : u.regValue .rsi = s.regValue .rsi :=
    eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  have rsp : u.regValue .rsp = s.regValue .rsp :=
    eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
  have r12 : u.regValue .r12 = s.regValue .r12 :=
    eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have r13 : u.regValue .r13 = s.regValue .r13 :=
    eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  have r15 : u.regValue .r15 = s.regValue .r15 :=
    eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  -- the loop's top: the anchor of `topRow`
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec0, sel0, anch0, regs0, bytes0, stay0, _⟩ :=
    Row.holds_src topRow topRow_closed (by simp [topRow]) top_calls (by simp [topRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400b73, 0x400b76, []⟩, by simp [topRow], (show 0x400b73 ≤ s.RIP.toNat by omega),
        (show s.RIP.toNat ≤ 0x400b76 by omega), List.nil_prefix⟩
  have ip0 : e0.before.RIP.toNat = 0x400b70 := anchor_pc rfl anch0 rfl
  have pc0 : e0.before.RIP = 0x400b70 := BitVec.eq_of_toNat_eq ip0
  obtain ⟨eff0, ext0⟩ := Pid1Entries.plain F400980P0.row400b70 inv0.endpoint.refined.machine sel0
    pc0 (PhaseSrc.anchor_step inv split dec0) (fun _ => rfl)
  have rdi0 : e0.after.regValue .rdi = e0.before.regValue .r15 := eff0.writes
  have r120 : e0.after.regValue .r12 = e0.before.regValue .r12 :=
    eff0.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have r130 : e0.after.regValue .r13 = e0.before.regValue .r13 :=
    eff0.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  have r12S : s.regValue .r12 = e0.after.regValue .r12 := regs0 .r12 (by simp [topRow])
  have r13S : s.regValue .r13 = e0.after.regValue .r13 := regs0 .r13 (by simp [topRow])
  have rdiS : s.regValue .rdi = e0.after.regValue .rdi := regs0 .rdi (by simp [topRow])
  -- `rsi := r12` at `0x400b73`
  obtain ⟨h2, e2, w2, rest2, i2, split2, inv2, dec2, sel2, anch2, regs2, _⟩ :=
    Row.holds_regs_src rsiRow rsiRow_closed (by simp [rsiRow]) rfl (by simp [rsiRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨.at 0x400b76, by simp [rsiRow], (show 0x400b76 ≤ s.RIP.toNat by omega),
        (show s.RIP.toNat ≤ 0x400b76 by omega), List.nil_prefix⟩
  have ip2 : e2.before.RIP.toNat = 0x400b73 := anchor_pc rfl anch2 rfl
  have pc2 : e2.before.RIP = 0x400b73 := BitVec.eq_of_toNat_eq ip2
  obtain ⟨eff2, _⟩ := Pid1Entries.plain F400980P0.row400b73 inv2.endpoint.refined.machine sel2
    pc2 (PhaseSrc.anchor_step inv split2 dec2) (fun _ => rfl)
  have rsi2 : s.regValue .rsi = e2.after.regValue .rsi := regs2 .rsi (by simp [rsiRow])
  have r122 : s.regValue .r12 = e2.after.regValue .r12 := regs2 .r12 (by simp [rsiRow])
  have wr2 : e2.after.regValue .rsi = e2.before.regValue .r12 := eff2.writes
  have k2 : e2.after.regValue .r12 = e2.before.regValue .r12 :=
    eff2.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have rsiS : s.regValue .rsi = s.regValue .r12 := by rw [rsi2, r122, wr2, k2]
  -- the wire cut at the loop's top
  obtain ⟨p, base, copied, _, ppc, cursor, _, baseEq, regsP, _⟩ :=
    (inv0.endpoint.refined.wire (nonempty_at inv0 ip0)).readLoop true sel0 (by rw [ip0]; decide)
  cases p with
  | body _ _ => exact absurd (show ReleasePC.bodyRead = ReleasePC.headerRead from ppc) (by decide)
  | header =>
  have src0 := src_prefix src split
  have rsp0 := rsp_main src0 sel0 ip0 (by decide)
  have baseV : base = 0x44bfa8 := by
    change base = (e0.before.regValue .rsp).toNat + 8 at baseEq
    rw [baseEq, rsp0]
  subst baseV
  obtain ⟨_, r12A, r13A⟩ := regsP
  have r12A' : (e0.before.regValue .r12).toNat = 0x44bfa8 + copied.size := r12A
  have r13A' : (e0.before.regValue .r13).toNat = 8 - copied.size := r13A
  -- the session is the anchor's
  have sess : (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session =
      (monAt installed h0).session := by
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
  have short : copied.size < 8 := cursor.remaining
  have buf0 : bytesAt e0.after 0x44bfa8 copied := by
    simpa only [bytesAt, memory, ext0] using cursor.buffer
  obtain ⟨tk, found, _⟩ := src.machine.pid1.pid1Process.task
  have anchor : (Control.gateByte s 0x451040).isSome = true :=
    inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  have bufS : bytesAt s 0x44bfa8 copied :=
    ReadParts.bytesAt_keep buf0 ⟨_, anchor⟩ fun j lt => bytes0 _
      ⟨(0x44bfa8, 0x44bfb0), by simp [topRow], show (0x44bfa8 : Nat) ≤ 0x44bfa8 + j by omega,
        show 0x44bfa8 + j < (0x44bfb0 : Nat) by omega⟩
  have bufU : bytesAt u 0x44bfa8 copied := by
    simpa only [bytesAt, memory, ext] using bufS
  have cursorU : ReadCursor installed (h ++ [⟨s,.run i,u,es⟩]) u .header 0x44bfa8 copied :=
    ⟨by rw [sess]; exact cursor.pending, cursor.remaining, bufU, fun _ _ eq => nomatch eq⟩
  -- the descriptor
  obtain ⟨_, ch, one, liveS, _⟩ := session_fd inv src sel
    (on_session header_on_session (by omega) (by omega))
  have liveU := KfSigkill.ConfigFd.live_run (parts_of_src src) liveS run
  have fdS := fd_one inv src sel (by omega) (by omega)
  have fd0 := fd_one inv0 src0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)
  have rspU : (u.regValue .rsp).toNat = 0x44bfa0 := by
    rw [rsp]; exact rsp_main src sel at_ (by decide)
  have r15U : ((u.regValue .r15).setWidth 32).toNat = ch.fd := by rw [r15, fdS, one]
  have r12U : (u.regValue .r12).toNat = 0x44bfa8 + copied.size := by
    rw [r12, r12S, r120]; exact r12A'
  have r13U : (u.regValue .r13).toNat = 8 - copied.size := by rw [r13, r13S, r130]; exact r13A'
  have rdiU : ((u.regValue .rdi).setWidth 32).toNat = ch.fd := by rw [rdi, rdiS, rdi0, fd0, one]
  have rsiU : (u.regValue .rsi).toNat = 0x44bfa8 + copied.size := by
    rw [rsi, rsiS, r12S, r120]; exact r12A'
  have rdxU : (u.regValue .rdx).toNat = 8 - copied.size := by rw [rdx, r13S, r130]; exact r13A'
  -- the other fields are vacuous at `0x400b79`
  have ip : u.RIP.toNat = 0x400b79 := target
  obtain ⟨unmarked, frames, read, write, ret, sent, below⟩ := call_facts
  have none := Pid1Entries.enterSite_none_of_quiet (u := u) (by rw [ip]; exact unmarked)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  have baseU : (0x44bfa8 : Nat) = (u.regValue .rsp).toNat + 8 := by rw [rspU]
  constructor
  · intro header _ hit
    cases header
    · rw [ip] at hit
      exact absurd hit (by decide)
    · refine ⟨.header, 0x44bfa8, copied, ch, rfl, cursorU, liveU, baseU, ?_, ?_⟩
      · change _ ∧ _ ∧ _
        exact ⟨r15U, r12U, r13U⟩
      · intro _
        exact ⟨rdiU, rsiU, rdxU⟩
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ hit; rw [ip] at hit; exact (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · intro _ _ hit; rw [ip] at hit; exact (read hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (write hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (ret hit).elim
  · intro _ _ hit; rw [ip] at hit; exact (sent hit).elim
  · intro _ lo _; rw [ip] at lo; exact (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

end ReadHeader

open ReadHeader

/-- A selected ordinary run step arriving at the header read loop preserves the parent wire
refinement. The loop's top has three sources: the first entry `0x400b6f`, the retry after
`-EINTR` `0x400b82` and the loop back `0x400b9c`. -/
theorem read_loops_header_loop {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (ordinary : s.RIP ∉ CallSetup.syscallPCs)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.headerLoop) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400b6f, 0x400b82, 0x400b9c] [ReleasePC.headerLoop]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on
    (List.mem_singleton.mpr target)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at from_
  rcases from_ with at_ | at_ | at_
  · exact header_entry inv src hist sel (BitVec.eq_of_toNat_eq at_) run quiet
  · exact header_loop_eintr inv src hist sel run quiet on target at_
  · exact header_loop_next inv src hist sel run quiet on target at_

/-- A selected ordinary run step arriving at the header read call preserves the parent wire
refinement. Its one source is `0x400b76`. -/
theorem read_loops_header_read {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (ordinary : s.RIP ∉ CallSetup.syscallPCs)
    (on : Control.selected u) (target : u.RIP.toNat = ReleasePC.headerRead) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400b76] [ReleasePC.headerRead] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on
    (List.mem_singleton.mpr target)
  exact header_read inv src hist sel run quiet on target (List.mem_singleton.mp from_)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
