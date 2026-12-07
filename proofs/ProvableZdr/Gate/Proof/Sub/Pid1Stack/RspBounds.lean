import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspTable
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Census.LiveCryptoDF

/-! # PID 1's stack-pointer bounds

`Pid1RspBounds h s`: PID 1's visible context and every saved syscall entry keep `RSP` inside the
generated interval of their RIP (`rspRange`), and the frame under `gate_phase`'s frame (the
stack saved in `%r12` at `0x400016`) has slot `0x44bf98`. With `Pid1ParkedFacts` and the top-slot
chain (`Chain.lean`) it forms the combined record field `Pid1Frames` (`Rsp.lean`).

Step: a selected gate instruction follows its census row (`All.stepSpec_of_reached`,
`allEntries_rspOk`); a RET restores the caller's `RSP` at its CALL, bounded by the archived
field at that CALL (`frame_source`); a crypto return likewise; `mov rsp, r12` at `0x400025`
restores `g.slot - 8` for the pivot frame `g`; other edges keep the visible context or complete
a saved entry (`Census.nonPid1Frame_step`).

Consequence (`frame_slot_bounds`): every live frame's slot lies in the gate's BSS stack, which
replaces `Coverage.OtherGatePushBounds` for live frames. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

namespace Sub.Pid1Stack

/-- `RSP` of a context lies in the interval of its RIP (if the table has one). -/
def RspOk (ctx : Machine.ThreadContext) : Prop :=
  ∀ lo hi, rspRange ctx.RIP.toNat = some (lo, hi) →
    lo ≤ (ctx.get .rsp).toNat ∧ (ctx.get .rsp).toNat ≤ hi

/-- At the pivot PCs `0x400020` and `0x400025` the top frame is the pivot frame. -/
def PivotTop (cs : List CallFrame) (ctx : Machine.ThreadContext) : Prop :=
  notPivot ctx.RIP.toNat = false → ∀ g tail, cs = g :: tail → g.slot = 0x44bf98

/-- The frame under every `gate_phase` frame is the pivot frame. -/
def PivotPairs (cs : List CallFrame) : Prop :=
  ∀ above f g below, cs = above ++ f :: g :: below → f.continuation = 0x400025 →
    g.slot = 0x44bf98

/-- PID 1's stack-pointer bounds. -/
structure Pid1RspBounds (h : List Edge) (s : KernelState) : Prop where
  visible : ∀ ctx, Control.scrubContext s = some ctx → RspOk ctx ∧ PivotTop (callStack h) ctx
  syscalls : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    ∀ v, RspOk (entry.complete v)
  pivots : PivotPairs (callStack h)

/-! ## Interval arithmetic -/

theorem rspIn_bounds {pc x : Nat} (lt : x < 2 ^ 64)
    (ok : ∀ lo hi, rspRange pc = some (lo, hi) → lo ≤ x ∧ x ≤ hi) :
    (rspIn pc).1 ≤ x ∧ x ≤ (rspIn pc).2 := by
  unfold rspIn
  cases r : rspRange pc with
  | none => exact ⟨Nat.zero_le _, by show x ≤ 2 ^ 64 - 1; omega⟩
  | some p => exact ok p.1 p.2 r

theorem rspIn_ctx {ctx : Machine.ThreadContext} (ok : RspOk ctx) :
    (rspIn ctx.RIP.toNat).1 ≤ (ctx.get .rsp).toNat ∧ (ctx.get .rsp).toNat ≤ (rspIn ctx.RIP.toNat).2 :=
  rspIn_bounds (ctx.get .rsp).isLt ok

theorem within_sound {v : Nat × Nat} {pc x : Nat} (w : within v pc = true)
    (b : v.1 ≤ x ∧ x ≤ v.2) : ∀ lo hi, rspRange pc = some (lo, hi) → lo ≤ x ∧ x ≤ hi := by
  intro lo hi r
  unfold within at w
  rw [r] at w
  simp only [Bool.and_eq_true, decide_eq_true_eq] at w
  omega

theorem lands_sound {o : Option (Nat × Nat)} {n : Nat} (l : lands o n = true) :
    ∃ v, o = some v ∧ within v n = true := by
  cases o with
  | none => cases l
  | some v => exact ⟨v, rfl, l⟩

theorem shift_sound {v w : Nat × Nat} {d x : Nat} (o : shift v d = some w)
    (b : v.1 ≤ x ∧ x ≤ v.2) (ltX : x < 2 ^ 64) (ltD : d < 2 ^ 64) :
    w.1 ≤ (x + d) % 2 ^ 64 ∧ (x + d) % 2 ^ 64 ≤ w.2 := by
  unfold shift at o
  by_cases c1 : v.2 + d < 2 ^ 64
  · rw [if_pos c1] at o
    obtain rfl := Option.some.inj o
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · rw [if_neg c1] at o
    by_cases c2 : 2 ^ 64 ≤ v.1 + d
    · rw [if_pos c2] at o
      obtain rfl := Option.some.inj o
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [if_neg c2] at o
      cases o

theorem outOf_sound {pc : Nat} {se : StackEffect} {s u : KernelState} {i es} {v : Nat × Nat}
    (o : outOf pc se = some v)
    (inS : (rspIn pc).1 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ (rspIn pc).2)
    (holds : se.Holds s u i es) (r12 : se = .fromR12 → s.regValue .r12 = 0x44bf90) :
    v.1 ≤ (stackPtr u).toNat ∧ (stackPtr u).toNat ≤ v.2 := by
  cases se with
  | keep =>
    simp only [outOf] at o
    cases o
    rw [holds.1]
    exact inS
  | add d =>
    simp only [outOf] at o
    rw [holds.1, BitVec.toNat_add]
    exact shift_sound o inS (stackPtr s).isLt d.isLt
  | setConst c =>
    simp only [outOf] at o
    cases o
    rw [holds.1]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | retireConst c =>
    simp only [outOf] at o
    cases o
    rw [holds.1]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | fromR12 =>
    simp only [outOf] at o
    split at o
    · cases o
      rw [holds.1, r12 rfl]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases o
  | callPush len =>
    simp only [outOf] at o
    have eq : (stackPtr s - 8).toNat = ((stackPtr s).toNat + (2 ^ 64 - 8)) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, Nat.add_comm]
      rfl
    rw [holds.1, eq]
    exact shift_sound o inS (stackPtr s).isLt (by decide)
  | retPop =>
    simp only [outOf] at o
    cases o

/-! ## Frames -/

theorem reached_edge_step {m : Model} {h s} (r : Reached m h s) {e : Edge} (mem : e ∈ h) :
    Engine.step P e.before e.decision = .next e.after e.events := by
  induction r with
  | boot => simp at mem
  | snoc _ step ih =>
    rcases List.mem_append.mp mem with old | new
    · exact ih old
    · simp only [List.mem_singleton] at new
      subst new
      exact step

theorem stackChange_call {s u : KernelState} {i es n} (sel : Control.selected s)
    (ord : Ordinary pid1 s i u) (len : gateCallLength s.RIP.toNat = some n) :
    stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, n⟩ := by
  have ne : s.RIP.toNat ≠ 0x400083 := fun eq => by
    rw [eq, gateCallLength_400083] at len
    cases len
  simp only [stackChange]
  rw [if_pos ⟨sel, ord⟩]
  simp [ne, len]

theorem reached_of_call {pc n : Nat} (len : gateCallLength pc = some n) :
    ReleasePC.reached pc = true := by
  unfold gateCallLength at len
  cases r : ReleasePC.reached pc with
  | true => rfl
  | false => simp [r, guard, failure, bind, Option.bind] at len

/-- The CALL of a live frame: its row is a checked CALL row and its source `RSP` lies in the
source interval, by the archived field at the CALL. -/
theorem frame_source {h s w} (inv : Invariant installed h s w)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    {f : CallFrame} (member : f ∈ callStack h) :
    callRowOk f.edge.before.RIP.toNat f.length = true ∧
      (rspIn f.edge.before.RIP.toNat).1 ≤ (stackPtr f.edge.before).toNat ∧
      (stackPtr f.edge.before).toNat ≤ (rspIn f.edge.before.RIP.toNat).2 := by
  obtain ⟨origin, i, dec, sel, ord, len⟩ := callStack_origin member
  obtain ⟨pre, tail, split⟩ := List.append_of_mem origin
  obtain ⟨v, src⟩ := inv.prefix pre.length f.edge (by simp [split])
  have before : Invariant installed pre f.edge.before v := by simpa [split] using src
  have step := reached_edge_step inv.reached origin
  rw [dec] at step
  obtain ⟨kind, mem, spec⟩ := All.stepSpec_of_reached (reached_of_call len)
  have ok := List.all_eq_true.mp allEntries_rspOk _ mem
  have bounds : (rspIn f.edge.before.RIP.toNat).1 ≤ (stackPtr f.edge.before).toNat ∧
      (stackPtr f.edge.before).toNat ≤ (rspIn f.edge.before.RIP.toNat).2 :=
    rspIn_ctx (((arch split).visible _ (Control.activeContext sel.1 sel.2)).1)
  refine ⟨?_, bounds⟩
  have pushed := stackChange_call (es := f.edge.events) sel ord len
  cases kind with
  | sys =>
    simp only [entryRspOk, Bool.and_eq_true] at ok
    have keeps := ok.2
    simp only [gateKeepsFrames, Bool.and_eq_true, Option.isNone_iff_eq_none] at keeps
    rw [keeps.1.2] at len
    cases len
  | ord se np =>
    have holds := (spec before sel rfl step).2.1
    simp only [entryRspOk, Bool.and_eq_true] at ok
    have seGood := ok.1
    cases se with
    | callPush n =>
      rw [holds.2] at pushed
      cases pushed
      simp only [seOk, Bool.and_eq_true] at seGood
      exact seGood.1
    | keep | add _ | setConst _ | fromR12 =>
      rw [holds.2] at pushed
      cases pushed
    | retireConst _ =>
      rw [holds.2] at pushed
      cases pushed
    | retPop =>
      rw [holds.2] at pushed
      cases pushed

/-- Every live frame's slot lies in the gate's BSS stack. -/
theorem frame_slot_bounds {h s w} (inv : Invariant installed h s w)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    {f : CallFrame} (member : f ∈ callStack h) :
    0x408000 ≤ f.slot.toNat ∧ f.slot.toNat + 8 ≤ 0x554728 := by
  obtain ⟨row, lo, hi⟩ := frame_source inv arch member
  simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq] at row
  have eq : (stackPtr f.edge.before - 8).toNat =
      ((stackPtr f.edge.before).toNat + (2 ^ 64 - 8)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
    rfl
  change 0x408000 ≤ (stackPtr f.edge.before - 8).toNat ∧
    (stackPtr f.edge.before - 8).toNat + 8 ≤ 0x554728
  rw [eq]
  omega

/-- A RET's target: the caller's `RSP` at the continuation of its CALL. -/
theorem frame_return {h s w} (inv : Invariant installed h s w)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    {f : CallFrame} (member : f ∈ callStack h) :
    (∀ lo hi, rspRange f.continuation.toNat = some (lo, hi) →
        lo ≤ (f.slot + 8).toNat ∧ (f.slot + 8).toNat ≤ hi) ∧
      (notPivot f.continuation.toNat = false → f.continuation = 0x400025) := by
  obtain ⟨row, bounds⟩ := frame_source inv arch member
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin member
  obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds (reached_of_call len)
  simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq] at row
  obtain ⟨⟨⟨⟨⟨small, _⟩, _⟩, inside⟩, not20⟩, _⟩ := row
  have cont : f.continuation.toNat = f.edge.before.RIP.toNat + f.length := by
    unfold CallFrame.continuation
    rw [show ∀ (a b : BitVec 64), BitVec.add a b = a + b from fun _ _ => rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := f.length) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have slot : f.slot + 8 = stackPtr f.edge.before := by
    change stackPtr f.edge.before - 8 + 8 = _
    exact BitVec.sub_add_cancel _ _
  refine ⟨?_, fun np => ?_⟩
  · rw [slot, cont]
    exact within_sound inside bounds
  · by_cases e25 : f.edge.before.RIP.toNat + f.length = 0x400025
    · exact BitVec.eq_of_toNat_eq (by rw [cont, e25]; rfl)
    · exfalso
      simp [notPivot, cont, not20, e25] at np

/-! ## Alignment facts at the pivot PCs and at RET rows -/

theorem pivot_below {f : CallFrame} {tail : List CallFrame}
    (wf : CallStackWellFormed (f :: tail)) (cont : f.continuation = 0x400025) :
    ∃ g t', tail = g :: t' := by
  unfold CallStackWellFormed at wf
  rw [cont, show (0x400025 : BitVec 64).toNat = 0x400025 from rfl, FrameTable.frameOf_400025] at wf
  obtain ⟨_, _, ⟨g, t', eq, _⟩, _⟩ := wf
  exact ⟨g, t', eq⟩

theorem ret_top {cs : List CallFrame} {ctx : Machine.ThreadContext} (al : AlignedAt cs ctx)
    (good : FrameTable.frameOf ctx.RIP.toNat = .rel 0 .main ∨
      FrameTable.frameOf ctx.RIP.toNat = .rel 0 .shared ∨
      FrameTable.frameOf ctx.RIP.toNat = .phaseEpi 0) :
    ∃ f tail, cs = f :: tail ∧ ctx.get .rsp = f.slot ∧ CallStackWellFormed cs := by
  unfold AlignedAt at al
  rcases good with g | g | g <;> rw [g] at al <;> dsimp only [AlignedAtSpec] at al
  · obtain ⟨f, tail, hcs, hrsp, _, _, _, wf⟩ := al
    exact ⟨f, tail, hcs, by rw [hrsp]; simp, wf⟩
  · obtain ⟨f, tail, hcs, hrsp, _, _, _, wf⟩ := al
    exact ⟨f, tail, hcs, by rw [hrsp]; simp, wf⟩
  · obtain ⟨f, g, tail, hcs, _, _, _, _, hrsp, _, wf⟩ := al
    exact ⟨f, g :: tail, hcs, by rw [hrsp]; simp, wf⟩

theorem slot_of_sub {x y : BitVec 64} (eq : x = y - 8) (val : x.toNat = 0x44bf90) :
    y = 0x44bf98 := by
  have : x = 0x44bf90 := BitVec.eq_of_toNat_eq (by rw [val]; rfl)
  rw [this] at eq
  have := congrArg (· + 8) eq
  simp only [BitVec.sub_add_cancel] at this
  rw [← this]
  rfl

/-! ## Boot -/

theorem phase_user {p : Task.Phase} (h : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | cases h

theorem Pid1RspBounds.boot {b s} (loaded : sBoot installed gateElf b = some s) :
    Pid1RspBounds [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  refine ⟨fun ctx shown => ?_, fun task entry found carries => ?_, ?_⟩
  · cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
    have rip : (Machine.ThreadContext.capture s).RIP.toNat = 0x400000 := by
      change s.RIP.toNat = _
      rw [bm.entry]
      rfl
    refine ⟨fun lo hi r => ?_, fun pivot => ?_⟩
    · rw [rip, rspRange_400000] at r
      cases r
    · rw [rip] at pivot
      cases pivot
  · cases Option.some.inj (htask.symm.trans found)
    rw [huser] at carries
    rcases carries with c | ⟨_, c⟩ | ⟨_, c⟩ <;> cases c
  · intro above f g below eq
    simp [callStack] at eq

/-! ## Step -/

theorem noCarries_of_selected {u : KernelState} (sel : Control.selected u) {task entry}
    (found : u.external.task? pid1 = some task) : ¬ Coverage.Carries task.phase entry := by
  have hu : task.phase.isUser = true := by simpa [found] using sel.2
  have huser : task.phase = .user := phase_user hu
  intro c
  rcases c with c | ⟨_, c⟩ | ⟨_, c⟩ <;> (rw [huser] at c; cases c)

/-- Pairs survive dropping the top frame. -/
theorem pivotPairs_tail {f : CallFrame} {cs : List CallFrame} (pairs : PivotPairs (f :: cs)) :
    PivotPairs cs := fun above g k below eq cont =>
  pairs (f :: above) g k below (by rw [eq]; rfl) cont

theorem add_toNat {pc : BitVec 64} {n : Nat} (lt : pc.toNat + n < 2 ^ 64) :
    (BitVec.add pc (BitVec.ofNat 64 n)).toNat = pc.toNat + n := by
  rw [show ∀ (a b : BitVec 64), BitVec.add a b = a + b from fun _ _ => rfl, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt lt]

/-- The record from facts about the new call stack. -/
theorem Pid1RspBounds.of_stack {cs : List Edge} {u : KernelState} {stack : List CallFrame}
    (eq : callStack cs = stack)
    (visible : ∀ ctx, Control.scrubContext u = some ctx → RspOk ctx ∧ PivotTop stack ctx)
    (syscalls : ∀ task entry, u.external.task? pid1 = some task →
      Coverage.Carries task.phase entry → ∀ v, RspOk (entry.complete v))
    (pivots : PivotPairs stack) : Pid1RspBounds cs u := by
  subst eq
  exact ⟨visible, syscalls, pivots⟩

/-- The target record of a selected target. -/
theorem of_selected {cs : List Edge} {u : KernelState} {stack : List CallFrame}
    (sel : Control.selected u) (eq : callStack cs = stack)
    (ok : RspOk (Machine.ThreadContext.capture u))
    (top : PivotTop stack (Machine.ThreadContext.capture u))
    (pairs : PivotPairs stack) : Pid1RspBounds cs u :=
  .of_stack eq (fun ctx shown => by
      cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
      exact ⟨ok, top⟩)
    (fun _ _ found carries => (noCarries_of_selected sel found carries).elim) pairs

/-- At `0x400019` the top frame is the pivot frame: `RSP = f.slot - 8` (`r12Ready`) and the
interval of `0x400019` is the single point `0x44bf90`. -/
theorem top_at_400019 {cs : List CallFrame} {s : KernelState}
    (al : AlignedAt cs (Machine.ThreadContext.capture s)) (ok : RspOk (Machine.ThreadContext.capture s))
    (pc : s.RIP.toNat = 0x400019) : ∀ g tail, cs = g :: tail → g.slot = 0x44bf98 := by
  intro g tail eq
  unfold AlignedAt at al
  change AlignedAtSpec (FrameTable.frameOf s.RIP.toNat) cs _ at al
  rw [pc, frameOf_400019] at al
  dsimp only [AlignedAtSpec] at al
  obtain ⟨f, tail', hcs, _, _, hrsp, _, _⟩ := al
  rw [eq] at hcs
  cases hcs
  have r := ok 0x44bf90 0x44bf90 (by change rspRange s.RIP.toNat = _; rw [pc]; exact rspRange_400019)
  exact slot_of_sub hrsp (by omega)

/-- `mov rsp, r12` at `0x400025`: `%r12` holds the pivot frame's `slot - 8`. -/
theorem r12_at_400025 {cs : List CallFrame} {s : KernelState}
    (al : AlignedAt cs (Machine.ThreadContext.capture s))
    (top : PivotTop cs (Machine.ThreadContext.capture s)) (pc : s.RIP.toNat = 0x400025) :
    s.regValue .r12 = 0x44bf90 := by
  unfold AlignedAt at al
  change AlignedAtSpec (FrameTable.frameOf s.RIP.toNat) cs _ at al
  rw [pc, FrameTable.frameOf_400025] at al
  dsimp only [AlignedAtSpec] at al
  obtain ⟨f, tail, hcs, _, _, _, hr12, _⟩ := al
  have slot := top (by change notPivot s.RIP.toNat = false; rw [pc]; rfl) f tail hcs
  change s.regValue .r12 = _ at hr12
  rw [hr12, slot]
  rfl

/-- A selected gate row other than RET. -/
theorem ord_target {h s w i u es} {se : StackEffect} (inv : Invariant installed h s w)
    (mi : MachineInv s) (ss : StackAndSwitch h s) (live : LiveFrames h s) (old : Pid1RspBounds h s) (active : Control.selected s)
    (hiPC : s.RIP.toNat < 0x407000) (holds : se.Holds s u i es) (selU : Control.selected u)
    (seGood : seOk s.RIP.toNat se = true)
    (succ : succOk s.RIP.toNat (outOf s.RIP.toNat se) u.RIP.toNat = true) :
    Pid1RspBounds (h ++ [⟨s, .run i, u, es⟩]) u := by
  have shownS := Control.activeContext active.1 active.2
  obtain ⟨okS, topS⟩ := old.visible _ shownS
  have al := ss.visible _ shownS
  have inS := rspIn_ctx okS
  simp only [succOk, Bool.and_eq_true] at succ
  obtain ⟨landsOk, pivOk⟩ := succ
  obtain ⟨v, ov, wv⟩ := lands_sound landsOk
  have r12 : se = .fromR12 → s.regValue .r12 = 0x44bf90 := by
    intro hse
    subst hse
    simp only [outOf] at ov
    split at ov
    · rename_i pc
      exact r12_at_400025 al topS (beq_iff_eq.mp pc)
    · cases ov
  have bound := outOf_sound ov inS holds r12
  have okU : RspOk (Machine.ThreadContext.capture u) := fun lo hi r => within_sound wv bound lo hi r
  have at19 : notPivot u.RIP.toNat = false → s.RIP.toNat = 0x400019 ∧ se = .setConst 0x448000 := by
    intro np
    simp only [pivotSucc, np, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at pivOk
    simp only [seOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at seGood
    exact ⟨pivOk.1, seGood.2.resolve_left (fun ne => ne pivOk.1)⟩
  apply of_selected selU rfl okU
  · intro np
    obtain ⟨pc, rfl⟩ := at19 np
    rw [callStack_snoc, holds.2]
    exact top_at_400019 al okS pc
  · cases se with
    | keep | add _ | setConst _ | fromR12 =>
      rw [callStack_snoc, holds.2]
      exact old.pivots
    | retireConst _ =>
      rw [callStack_snoc, holds.2]
      intro above f g below eq
      cases above <;> cases eq
    | retPop =>
      simp only [outOf] at ov
      cases ov
    | callPush len =>
      rw [callStack_snoc, holds.2]
      intro above f g below eq cont
      cases above with
      | nil =>
        obtain ⟨hf, hcs⟩ := List.cons.inj (show
          (⟨⟨s, .run i, u, es⟩, len⟩ : CallFrame) :: callStack h = f :: g :: below from eq)
        simp only [seOk, callRowOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
          Bool.or_eq_true, beq_iff_eq] at seGood
        obtain ⟨⟨⟨⟨⟨⟨small, _⟩, _⟩, _⟩, _⟩, only25⟩, _⟩ := seGood
        have c : s.RIP.toNat + len = 0x400025 := by
          have := congrArg BitVec.toNat cont
          rw [← hf] at this
          unfold CallFrame.continuation at this
          rw [add_toNat (pc := s.RIP) (n := len) (by omega)] at this
          exact this
        have pc20 : s.RIP.toNat = 0x400020 := only25.resolve_left (fun ne => ne c)
        exact topS (by change notPivot s.RIP.toNat = false; rw [pc20]; rfl) g below hcs
      | cons x above =>
        exact old.pivots above f g below (List.cons.inj (show
          (⟨⟨s, .run i, u, es⟩, len⟩ : CallFrame) :: callStack h = x :: (above ++ f :: g :: below)
          from eq)).2 cont

/-- A selected gate RET: the target is the caller's continuation with the caller's `RSP`. -/
theorem ret_target {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s) (ss : StackAndSwitch h s) (live : LiveFrames h s)
    (old : Pid1RspBounds h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    (active : Control.selected s) (holds : StackEffect.retPop.Holds s u i es)
    (next : NextPC.ret.Holds s u) (selU : Control.selected u)
    (good : FrameTable.frameOf s.RIP.toNat = .rel 0 .main ∨
      FrameTable.frameOf s.RIP.toNat = .rel 0 .shared ∨
      FrameTable.frameOf s.RIP.toNat = .phaseEpi 0) :
    Pid1RspBounds (h ++ [⟨s, .run i, u, es⟩]) u := by
  have shownS := Control.activeContext active.1 active.2
  have al := ss.visible _ shownS
  obtain ⟨f, tail, hcs, hrsp, wf⟩ := ret_top al good
  have hrsp' : stackPtr s = f.slot := hrsp
  have mem : f ∈ callStack h := hcs ▸ List.mem_cons_self
  have top : stackTop s = f.continuation := (live f mem).stackTop_eq active hrsp'
  have rip : u.RIP = f.continuation := next.2.trans top
  have rsp : stackPtr u = f.slot + 8 := by rw [holds.1, hrsp']
  have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
    rw [callStack_snoc, holds.2, hcs]
    rfl
  obtain ⟨bound, pivotInfo⟩ := frame_return inv arch mem
  apply of_selected selU csU
  · intro lo hi r
    change rspRange u.RIP.toNat = _ at r
    change lo ≤ (stackPtr u).toNat ∧ (stackPtr u).toNat ≤ hi
    rw [rip] at r
    rw [rsp]
    exact bound lo hi r
  · intro np g t' ht
    change notPivot u.RIP.toNat = false at np
    rw [rip] at np
    have cont := pivotInfo np
    obtain ⟨g', t'', below⟩ := pivot_below (hcs ▸ wf) cont
    rw [below] at ht
    rw [← (List.cons.inj ht).1]
    exact old.pivots [] f g' t'' (by rw [hcs, below]; rfl) cont
  · exact pivotPairs_tail (hcs ▸ old.pivots)

/-- A selected step inside a live crypto call: outside the gate text, or the return to the
gate's continuation with the caller's `RSP`. -/
theorem crypto_target {h s w i u es} (inv : Invariant installed h s w) (old : Pid1RspBounds h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    Pid1RspBounds (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨_, _, selU, stack⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
  rcases stack with ⟨_, outside, keep⟩ | ⟨pre, e, suffix, im, ret, split, call, cs, cont, slot8,
    urip, ursp, _, lo, hi, pop⟩
  · have none : rspRange u.RIP.toNat = none := by
      unfold rspRange
      rw [if_neg (by omega)]
    apply of_selected selU rfl
    · intro lo hi r
      change rspRange u.RIP.toNat = _ at r
      rw [none] at r
      cases r
    · intro np
      change notPivot u.RIP.toNat = false at np
      simp only [notPivot, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at np
      omega
    · rw [callStack_snoc, keep]
      exact old.pivots
  · have mem : (⟨e, 5⟩ : CallFrame) ∈ callStack h := by rw [cs]; exact List.mem_cons_self
    obtain ⟨bound, _⟩ := frame_return inv arch mem
    have ripN : u.RIP.toNat = ret := by
      rw [urip]
      exact (BitVec.toNat_ofNat ret 64).trans (Nat.mod_eq_of_lt (by omega))
    have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack pre := by
      rw [callStack_snoc, pop, cs]
      rfl
    apply of_selected selU csU
    · intro lo' hi' r
      change rspRange u.RIP.toNat = _ at r
      change lo' ≤ (u.regValue .rsp).toNat ∧ (u.regValue .rsp).toNat ≤ hi'
      rw [urip, ← cont] at r
      rw [ursp, ← slot8]
      exact bound lo' hi' r
    · intro np
      change notPivot u.RIP.toNat = false at np
      rw [ripN] at np
      simp only [notPivot, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at np
      omega
    · exact pivotPairs_tail (cs ▸ old.pivots)

/-- An edge that is not a selected PID-1 run keeps the visible context or completes a saved
entry, and keeps the call stack. -/
theorem nonOwn_target {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s) (ss : StackAndSwitch h s) (live : LiveFrames h s)
    (old : Pid1RspBounds h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    Pid1RspBounds (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  refine .of_stack csEq (fun ctx shown => ?_) (fun task entry found carries => ?_) old.pivots
  · rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
    · exact old.visible ctx prev
    · refine ⟨old.syscalls oldT entry was carries v, fun np => ?_⟩
      obtain ⟨pc, rip, regs, _, _⟩ := measured_of_carries mi was carries
      have rip' : (entry.complete v).RIP = BitVec.add pc 2 :=
        (Census.syscallComplete_rip entry v).trans rip
      obtain ⟨eq, _, _⟩ := retPoint_row regs.site
      have memRows : pc.toNat ∈ Coverage.syscallRows.map Prod.fst := by
        rw [Coverage.syscallRows_pcs]
        exact List.mem_map.mpr ⟨pc, regs.site, rfl⟩
      have fine := List.all_eq_true.mp syscallRows_notPivot _ memRows
      rw [rip', eq, fine] at np
      cases np
  · obtain ⟨oldT, was, c⟩ := frame.carries task entry found carries
    exact old.syscalls oldT entry was c

/-- A selected gate instruction, by its census row. -/
theorem gate_target {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s) (ss : StackAndSwitch h s) (live : LiveFrames h s)
    (old : Pid1RspBounds h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    Pid1RspBounds (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds reached
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have ok := List.all_eq_true.mp allEntries_rspOk _ mem
  have frOk := List.all_eq_true.mp FrameTable.allEntries_frameOk _ mem
  have shownS := Control.activeContext active.1 active.2
  have inS := rspIn_ctx (old.visible _ shownS).1
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, issued, rspE, _⟩ := spec
    simp only [entryRspOk, Bool.and_eq_true] at ok
    obtain ⟨⟨inside, _⟩, keeps⟩ := ok
    have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) keeps]
      rfl
    have scrubNone : Control.scrubContext u = none := by
      simp [Control.scrubContext, found, phase, bind, Option.bind]
    refine .of_stack csEq (fun ctx shown => by rw [scrubNone] at shown; cases shown)
      (fun t e' f' c' v => ?_) old.pivots
    cases Option.some.inj (found.symm.trans f')
    rw [phase] at c'
    rcases c' with eq | ⟨_, bad⟩ | ⟨_, bad⟩
    · cases eq
      intro lo hi r
      have ret2 : (entry.complete v).RIP.toNat = s.RIP.toNat + 2 := by
        rw [Census.syscallComplete_rip, issued.ret]
        exact add_toNat (pc := s.RIP) (n := 2) (by omega)
      rw [ret2] at r
      rw [Census.syscallComplete_rsp, rspE]
      exact within_sound inside inS lo hi r
    · cases bad
    · cases bad
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have selU : Control.selected u :=
      ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    cases np with
    | ret =>
      simp only [FrameTable.entryFrameOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at frOk
      have good : FrameTable.frameOf s.RIP.toNat = .rel 0 .main ∨
          FrameTable.frameOf s.RIP.toNat = .rel 0 .shared ∨
          FrameTable.frameOf s.RIP.toNat = .phaseEpi 0 := by
        rcases frOk.2 with (m | sh) | ⟨_, e⟩
        · exact .inl m
        · exact .inr (.inl sh)
        · exact .inr (.inr e)
      have se_ret : se = .retPop := frOk.1
      subst se_ret
      exact ret_target inv mi ss live old arch active holds next selU good
    | fall n =>
      simp only [entryRspOk, Bool.and_eq_true] at ok
      exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [next.1]; exact ok.2)
    | branch t fo =>
      simp only [entryRspOk, Bool.and_eq_true] at ok
      obtain ⟨_, _, _, _, dest⟩ := next
      cases fo with
      | none =>
        rcases dest with d | ⟨f, bad, _⟩
        · exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [d]; exact ok.2)
        · cases bad
      | some fl =>
        simp only [Bool.and_eq_true] at ok
        rcases dest with d | ⟨f, same, d, _⟩
        · exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [d]; exact ok.2.1)
        · cases same
          exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [d]; exact ok.2.2)
    | callDirect t =>
      simp only [entryRspOk, Bool.and_eq_true] at ok
      exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [next.1]; exact ok.2)
    | callIndirect t =>
      simp only [entryRspOk, Bool.and_eq_true] at ok
      exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [next.1]; exact ok.2)
    | rep fl =>
      simp only [entryRspOk, Bool.and_eq_true] at ok
      rcases next.2.2.2 with d | d
      · exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [d]; exact ok.2.1)
      · exact ord_target inv mi ss live old active hiPC holds selU ok.1 (by rw [d]; exact ok.2.2)
    | switch j =>
      simp only [entryRspOk, Bool.and_eq_true] at ok
      obtain ⟨hripJ, hbound⟩ := next
      have hlt : (j.index s).toNat < j.count := ss.switch.bound active j hripJ
      have htgt : u.RIP = rodataTarget (j.offset + 8 * (j.index s).toNat) := (hbound hlt).1
      exact ord_target inv mi ss live old active hiPC holds selU ok.1
        (by rw [htgt]; exact List.all_eq_true.mp ok.2 _ (List.mem_range.mpr hlt))

/-- `Pid1RspBounds` across every accepted edge, from the source tuple, the source fact and the
archived facts at the earlier states. -/
theorem pid1RspBounds_step {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (ss : StackAndSwitch h s) (live : LiveFrames h s) (old : Pid1RspBounds h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    (step : Engine.step P s d = .next u es) :
    Pid1RspBounds (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · exact gate_target inv mi ss live old arch active gate step
    · exact crypto_target inv old arch liveC active step
  · exact nonOwn_target inv mi ss live old step (fun i hd sel => own ⟨i, hd, sel⟩)

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
