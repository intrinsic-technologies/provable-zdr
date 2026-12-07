import ProvableZdr.Gate.Proof.Sub.PhaseWindows.PrepRow
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.PrepCloses
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkNumbers
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeOrigins
import ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
import ProvableZdr.Gate.Census.Rows.F4011a0P09

/-!
# From the output `pipe2` to the clock header, PID 1 is in the prepare code (`OutputToClock`)

`outputToClock_of` proves `Sub.ExecIsolation.OutputToClock` (`ExecIsolation/PrepCloses.lean`).

The state `push.before` is at the clock header 0x4036db, on the top span of `prepRow`
(`PrepRow.lean`), whose chain `[0x400020, 0x400eca]` comes from the launch frames
(`chain_at_clock`). So `prepRow` holds there: its last anchor step `e0` is at the launch header
0x400eb5, and PID 1 has stayed on the row since.

* `e0` is before the output `pipe2` `o`. It is not `o`, which reports a call while `e0` runs PID 1.
  It is not after `o`: at `e0` the active attempt is attempt `i` (the monitor only activates a new
  attempt), it holds at least the two pipes that `o` recorded (pipes never shrink), and an attempt
  active at the launch header holds none (premise `LaunchFresh`).
* So every header PID 1 stands on from `e0` to `e` is on `prepRow`, which has two header PCs: the
  launch header 0x400eb5 and the clock header 0x4036db (`hdr_on_row`).
* A clock header before `e` is impossible: from there a run step goes to 0x400310, off the row,
  and any other step keeps PID 1 alone at 0x4036db (`walk`), so `e.before` would be a header.
* If `e.before` is the clock header, PID 1 is alone and selected there, and `e` reports no call
  (`call_none_at_clock`). Otherwise the last header up to `e.before` is the launch header.

`outputToClock_of` takes as explicit hypotheses:
* the shared facts `parts`, `coverage`, `machine`, `liveFrames`, `retAligned` (the premises of
  `launchFresh_ofK`, plugged in by `outputToClock`);
* explicit premise `LaunchFresh` (`launchFresh_ofK`, `Launch/StartO1.lean`, has this statement).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch Sub.ChildAssembly

/-- Explicit premise (`launchFresh_ofK` in
`Launch/StartO1.lean` has this statement): an attempt active at the launch header holds no
pipes. -/
def LaunchFresh : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {i : Nat} {q : Spec.Gate.Attempt},
    Invariant installed h s w → Control.selected s → s.RIP = 0x400eb5 →
    Active h i q → q.pipes = #[] ∧ q.inputClosed = false

/-! ## `prepRow` from explicit parts -/

theorem prepRow_holds_of (parts : ∀ {h s w}, Invariant installed h s w → Parts h s)
    {h s w} (inv : Invariant installed h s w) : prepRow.Holds h s :=
  Row.holds_of_regs prepRow prepRow_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv
    (parts inv) (fun split => by
      obtain ⟨_, old⟩ := inv_split inv split
      exact parts old)

/-! ## The chain at the clock header -/

/-- The only calls that return to 0x400025 and 0x400ecf are at 0x400020 and 0x400eca. -/
theorem clock_cont : (successors.all fun p =>
    match p.2 with
    | .call _ c => (c != 0x400025 || p.1 == 0x400020) && (c != 0x400ecf || p.1 == 0x400eca)
    | _ => true) = true := by decide +kernel

/-- Adapted from `Sub/ChildAssembly/PostForkNumbers.lean:218-224` (`PostFork.launch_frames`), with
the main-proof premises explicit. -/
theorem launch_frames_of (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {h s w p} (inv : Invariant installed h s w) (atP : parentAt s p)
    (zone : inReplyRegion p = true) :
    [0x400025, 0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) :=
  reply_region_frames (Census.switchBounds_of_coverage coverage Receive.pid1VisibleKept_closed
      machine) machine Receive.pid1VisibleKept_closed liveFrames retAligned
    (reply_branch_caller_frames coverage machine Receive.pid1VisibleKept_closed) inv atP zone

/-- At the clock header the two outer frames are the launch's calls. -/
theorem chain_at_clock {h s w} (inv : Invariant installed h s w)
    (frames : [0x400025, 0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat)) :
    [0x400020, 0x400eca] <+: callSites h := by
  unfold callSites
  match hcs : callStack h, frames with
  | f0 :: f1 :: tail, frames =>
    simp only [List.map_cons, List.cons_prefix_cons] at frames ⊢
    have mem0 : f0 ∈ callStack h := by rw [hcs]; simp
    have mem1 : f1 ∈ callStack h := by rw [hcs]; simp
    obtain ⟨t0, _, flow0⟩ := frame_flow inv mem0
    obtain ⟨_, _, _, cont0⟩ := frame_fn inv mem0
    obtain ⟨t1, _, flow1⟩ := frame_flow inv mem1
    obtain ⟨_, _, _, cont1⟩ := frame_fn inv mem1
    have c0 : Sub.Pid1Stack.callPC f0 + f0.length = 0x400025 := cont0.symm.trans frames.1.symm
    have c1 : Sub.Pid1Stack.callPC f1 + f1.length = 0x400ecf := cont1.symm.trans frames.2.1.symm
    rw [c0] at flow0
    rw [c1] at flow1
    have k0 := List.all_eq_true.mp clock_cont _ flow0
    have k1 := List.all_eq_true.mp clock_cont _ flow1
    simp at k0 k1
    exact ⟨k0.symm, k1.symm, List.nil_prefix⟩
  | [], frames => simp at frames
  | [_], frames => simp at frames

/-! ## Headers on `prepRow` -/

/-- Every PC at which `enterSite` reports a site. -/
def headerAll : List Nat := [0x40105c, 0x40114b, 0x400b5d, 0x400d32, 0x400d56, 0x400fb8,
  0x400da8, 0x400e30, 0x401319, 0x400e89, 0x400eb5, 0x4037a5, 0x403a61, 0x4036db, 0x403af3,
  0x40659f, 0x400ecf, 0x400083, 0x40398d]

theorem enterSite_rip {s : KernelState} (hE : (enterSite s).isSome = true) :
    s.RIP.toNat ∈ headerAll := by
  unfold enterSite at hE
  split at hE
  · simp at hE
  split at hE
  · rename_i fail
    simp only [ReleasePC.failHeaders, List.mem_cons, List.not_mem_nil, or_false] at fail
    simp only [headerAll, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · split at hE <;> first
      | (simp at hE; done)
      | (simp only [headerAll, List.mem_cons, List.not_mem_nil, or_false]; omega)

/-- The header PCs on `prepRow` are the launch header and the clock header. -/
theorem hdr_on_row : ∀ n ∈ headerAll, ReleasePC.reached n = true ∧
    ∀ p ∈ prepRow.live ++ prepRow.anchors, p.lo ≤ n → n ≤ p.hi → n = 0x400eb5 ∨ n = 0x4036db := by
  decide +kernel

/-- The clock helper 0x400310 is off `prepRow`. -/
theorem off_400310 : ReleasePC.reached (0x400310 : BitVec 64).toNat = true ∧
    ∀ p ∈ prepRow.live ++ prepRow.anchors,
      ¬ (p.lo ≤ (0x400310 : BitVec 64).toNat ∧ (0x400310 : BitVec 64).toNat ≤ p.hi) := by
  decide +kernel

/-! ## Monitor monotonicity -/

/-- Adapted from `Pid1Prov/ForkPipeOrigins.lean:21-26` (`historyStep`, private there). -/
private theorem historyStep {h s w e} (inv : Invariant installed (h ++ [e]) s w) :
    Proof.Launch.StepEvo e (monAt installed h) (observe installed (monAt installed h) e) := by
  have step := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
    ProvableZdr.Gate.Proof.Launch.stepEvo_at)
    installed (h ++ [e]) inv.endpoint.monitor
    (fun j lt => Proof.Launch.send82Quiet_of_invariant inv j (Nat.le_of_lt lt))
    (k := h.length) (e := e) (by simp)
  simpa using step

/-- The monitor only grows: attempts are kept, a newly active attempt is a new one, and an
attempt's pipes never shrink. -/
structure Mono (a b : Monitor) : Prop where
  size : a.attempts.size ≤ b.attempts.size
  active : ∀ j, b.active = some j → a.active = some j ∨ a.attempts.size ≤ j
  pipes : ∀ (j : Nat) (r : Spec.Gate.Attempt), a.attempts[j]? = some r →
    ∃ r' : Spec.Gate.Attempt, b.attempts[j]? = some r' ∧ r.pipes.size ≤ r'.pipes.size

theorem Mono.refl (a : Monitor) : Mono a a :=
  ⟨Nat.le_refl _, fun _ act => .inl act, fun _ r found => ⟨r, found, Nat.le_refl _⟩⟩

theorem Mono.trans {a b c : Monitor} (ab : Mono a b) (bc : Mono b c) : Mono a c := by
  refine ⟨Nat.le_trans ab.size bc.size, fun j act => ?_, fun j r found => ?_⟩
  · rcases bc.active j act with act' | big
    · exact ab.active j act'
    · exact .inr (Nat.le_trans ab.size big)
  · obtain ⟨r', found', le'⟩ := ab.pipes j r found
    obtain ⟨r'', found'', le''⟩ := bc.pipes j r' found'
    exact ⟨r'', found'', Nat.le_trans le' le''⟩

theorem Mono.of_evo {e : Edge} {a b : Monitor} (ev : Proof.Launch.StepEvo e a b) : Mono a b := by
  refine ⟨ev.size_le, ev.active_new, fun j r found => ?_⟩
  have lt : j < a.attempts.size := (Array.getElem?_eq_some_iff.mp found).1
  by_cases act : a.active = some j
  · obtain ⟨r', at', _, _, _, _, _, _, _, _, ch⟩ := ev.active_evo j r act found
    refine ⟨r', at', ?_⟩
    rcases ch with eq | ⟨_, _, _, _, _, _, _, _, eq⟩
    · exact Nat.le_of_eq (by rw [eq])
    · rw [eq, Array.size_push]
      omega
  · exact ⟨r, (ev.inactive_eq j act lt).trans found, Nat.le_refl _⟩

theorem mono_split {h s w} (inv : Invariant installed h s w) :
    ∀ {A B : List Edge}, h = A ++ B → Mono (monAt installed A) (monAt installed h) := by
  have reached := inv.reached
  induction reached generalizing w with
  | boot _ _ =>
    intro A B split
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp split.symm
    exact Mono.refl _
  | @snoc h s d u es _ _ ih =>
    intro A B split
    let e : Edge := ⟨s, d, u, es⟩
    obtain ⟨v, oldInv⟩ : ∃ v, Invariant installed h s v := by
      obtain ⟨v, arch⟩ := inv.prefix h.length e (by simp [e])
      exact ⟨v, by simpa [e] using arch⟩
    -- Adapted from `Sub/Pid1OpenSites/Launch/Observe.lean:29-32` (`monAt_snoc`).
    have snoc : monAt installed (h ++ [e]) =
        {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
      simp [monAt, monitor, List.foldl_append]
    have step : Mono (monAt installed h) (monAt installed (h ++ [e])) := by
      rw [snoc]
      have ev := Mono.of_evo (historyStep inv)
      exact ⟨ev.size, ev.active, ev.pipes⟩
    rcases List.eq_nil_or_concat B with rfl | ⟨B', x, rfl⟩
    · rw [List.append_nil] at split
      rw [← split]
      exact Mono.refl _
    · obtain ⟨hA, _⟩ := List.append_inj' (by simpa using split : h ++ [e] = (A ++ B') ++ [x]) rfl
      exact (ih oldInv hA).trans step

/-! ## Steps at the clock header -/

theorem link {H T : List Edge} {x y : Edge} {s w} (inv : Invariant installed (H ++ x :: y :: T) s w) :
    Engine.step P x.before x.decision = .next x.after x.events ∧ y.before = x.after := by
  obtain ⟨step, path⟩ := last_segment inv.reached
  refine ⟨step, ?_⟩
  cases path
  rfl

/-- PID 1 is alone at the clock header (`solo_of_clock_entry`, private in
`Contracts/Launch/DeadlinesForward.lean`). -/
theorem solo_at_clock {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (rip : s.RIP = 0x4036db) : Solo pid1 s :=
  (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
    ProvableZdr.Gate.Proof.Launch.solo_of_clock_entry) inv sel rip

/-- At the clock header PID 1 is alone, so an edge from there reports no call. -/
theorem call_none_at_clock (machine : Receive.ReachedMachineInv) {H T : List Edge} {e : Edge} {s w}
    (inv : Invariant installed (H ++ e :: T) s w) (sel : Control.selected e.before)
    (rip : e.before.RIP = 0x4036db) : e.call = none := by
  obtain ⟨step, _⟩ := last_segment inv.reached
  obtain ⟨_, invE⟩ := inv_split inv (pre := H) (x := e) (tail := T) rfl
  have solo := solo_at_clock invE sel rip
  rcases e with ⟨es, ed, eu, ees⟩
  by_cases run : ∃ i, ed = .run i
  · obtain ⟨i, rfl⟩ := run
    rfl
  · exact (Proof.Launch.nonrun_solo_silent_prep (machine invE) solo
      (fun i eq => run ⟨i, eq⟩) step).2.1

/-- From the clock header PID 1 either runs to 0x400310 or stays at the clock header. -/
theorem stuck_step (machine : Receive.ReachedMachineInv) {H T : List Edge} {x y : Edge} {s w}
    (inv : Invariant installed (H ++ x :: y :: T) s w) (sel : Control.selected x.before)
    (rip : x.before.RIP = 0x4036db) (off : ¬ (Control.selected y.before ∧ y.before.RIP = 0x400310)) :
    Control.selected y.before ∧ y.before.RIP = 0x4036db := by
  obtain ⟨step, hy⟩ := link inv
  obtain ⟨_, invX⟩ := inv_split inv (pre := H) (x := x) (tail := y :: T) rfl
  rw [hy]
  rw [hy] at off
  rcases x with ⟨xs, xd, xu, xes⟩
  change Engine.step P xs xd = .next xu xes at step
  change Control.selected xs at sel
  change xs.RIP = 0x4036db at rip
  change ¬ (Control.selected xu ∧ xu.RIP = 0x400310) at off
  change Control.selected xu ∧ xu.RIP = 0x4036db
  by_cases run : ∃ i, xd = .run i
  · obtain ⟨i, rfl⟩ := run
    obtain ⟨row, _, dst, _⟩ := F4011a0P09.step4036db invX sel rip step
    have selU : Control.selected xu := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
    exact absurd ⟨selU, by change xu.RIP = 0x400310 at dst; exact dst⟩ off
  · have solo := solo_at_clock invX sel rip
    obtain ⟨view, _, _⟩ := Proof.Launch.nonrun_solo_silent_prep (machine invX) solo
      (fun i eq => run ⟨i, eq⟩) step
    exact ⟨Proof.Launch.selected_of_solo_prep (Proof.Launch.solo_of_quietView view solo),
      view.view.cpu ▸ rip⟩

/-- Off 0x400310, PID 1 stays at the clock header. -/
theorem walk (machine : Receive.ReachedMachineInv) :
    ∀ (L : List Edge) {H T : List Edge} {x e : Edge} {s w},
    Invariant installed (H ++ x :: (L ++ e :: T)) s w → Control.selected x.before →
    x.before.RIP = 0x4036db →
    (∀ y ∈ L ++ [e], ¬ (Control.selected y.before ∧ y.before.RIP = 0x400310)) →
    Control.selected e.before ∧ e.before.RIP = 0x4036db
  | [], _, _, _, e, _, _, inv, sel, rip, off =>
    stuck_step machine (by simpa using inv) sel rip (off e (by simp))
  | y :: L, H, T, x, e, _, _, inv, sel, rip, off => by
    obtain ⟨sy, ry⟩ := stuck_step machine (y := y) (T := L ++ e :: T) (by simpa using inv) sel rip
      (off y (by simp))
    exact walk machine L (H := H ++ [x]) (x := y) (by simpa using inv) sy ry
      (fun z m => off z (List.mem_cons_of_mem _ m))

/-! ## The window -/

theorem outputToClock_of (parts : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (fresh : LaunchFresh) : Sub.ExecIsolation.OutputToClock := by
  intro h s w call pre past rest mid o e push i q id inv _ _ hsplit alloc act selP ripP
  obtain ⟨old, c, _, _, _, _, _, callO, _, _, _, afterQ, afterAt, afterPipes⟩ := alloc.record
  -- the history up to `push`
  have hP : h = (pre ++ o :: (past ++ e :: rest)) ++ push :: mid := by rw [hsplit]; simp
  obtain ⟨_, invP⟩ := inv_split inv hP
  have since := prepRow_holds_of parts invP _ (here_capture selP)
    ⟨⟨0x4036a8, 0x4036db, [0x400020, 0x400eca]⟩, by simp [prepRow],
      by change 0x4036a8 ≤ push.before.RIP.toNat; rw [ripP]; decide,
      by change push.before.RIP.toNat ≤ 0x4036db; rw [ripP]; decide,
      chain_at_clock invP (launch_frames_of coverage machine liveFrames retAligned invP
        ⟨_, Control.activeContext selP.1 selP.2, ripP⟩ (by decide))⟩
  obtain ⟨h0, e0, w0, rest0, j, eqH, inv0, run0, sel0, anch0, _, _, stay, _⟩ := since
  -- the anchor step is at the launch header
  have at0 : e0.before.RIP.toNat = 0x400eb5 := by
    rcases anch0 with ⟨_, p, mp, lo, hi, _⟩ | ⟨p, mp, _⟩
    · simp only [prepRow, List.mem_singleton] at mp
      subst mp
      exact Nat.le_antisymm hi lo
    · simp [prepRow] at mp
  have rip0 : e0.before.RIP = 0x400eb5 := BitVec.eq_of_toNat_eq (by rw [at0]; rfl)
  have hdr0 : (enterSite e0.before).isSome = true :=
    PostFork.header_isSome sel0 at0 (by decide)
  have e0call : e0.call = none := by
    unfold Edge.call
    rw [run0]
    rfl
  have hfull : h = (h0 ++ e0 :: rest0) ++ push :: mid := by rw [hP, eqH]
  -- `e0` is not `o`
  have notO : e0 ≠ o := fun eq => by rw [eq, callO] at e0call; cases e0call
  rcases List.append_eq_append_iff.mp eqH with ⟨a', hh0, ht⟩ | ⟨c', hpre, ht⟩
  · -- `e0` at or after `o`
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ht
      exact absurd ht.1.symm notO
    | cons y Y =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨hy, _⟩ := ht
      rw [← hy] at hh0
      exfalso
      have m1 : Mono (monAt installed (pre ++ [o])) (monAt installed h0) :=
        mono_split inv0 (A := pre ++ [o]) (B := Y) (by simp [hh0])
      have m2 : Mono (monAt installed h0) (monAt installed h) :=
        mono_split inv (A := h0) (B := e0 :: (rest0 ++ push :: mid)) (by simp [hfull])
      obtain ⟨q0, q0at, le⟩ := m1.pipes i afterQ afterAt
      have ltA : i < (monAt installed (pre ++ [o])).attempts.size :=
        (Array.getElem?_eq_some_iff.mp afterAt).1
      have act0 : (monAt installed h0).active = some i := by
        rcases m2.active i act with a | big
        · exact a
        · have := m1.size
          omega
      have empty := (fresh inv0 sel0 rip0 ⟨act0, q0at⟩).1
      rw [empty, afterPipes, Array.size_push] at le
      simp at le
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ht
      exact absurd ht.1 notO
    | cons y X =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨hy, hrest0⟩ := ht
      rw [← hy] at hpre
      -- main case: `pre = h0 ++ e0 :: X`
      have hH : pre ++ o :: past = h0 ++ e0 :: (X ++ o :: past) := by simp [hpre]
      have hR : rest0 = (X ++ o :: past) ++ e :: rest := by rw [hrest0]; simp
      obtain ⟨M, hM0⟩ : ∃ M, X ++ o :: past = M := ⟨_, rfl⟩
      rw [hM0] at hH hR
      have hdrPC : ∀ A z B, rest0 = A ++ z :: B → (enterSite z.before).isSome = true →
          z.before.RIP = 0x400eb5 ∨ z.before.RIP = 0x4036db := by
        intro A z B sp hz
        obtain ⟨reach, onrow⟩ := hdr_on_row _ (enterSite_rip hz)
        obtain ⟨p, mp, lo, hi, _⟩ := stay A z B sp _ (here_capture (PostFork.selected_of_enterSite hz))
          reach
        rcases onrow p mp lo hi with r | r
        · exact .inl (BitVec.eq_of_toNat_eq (by rw [r]; rfl))
        · exact .inr (BitVec.eq_of_toNat_eq (by rw [r]; rfl))
      have offRow : ∀ A z B, rest0 = A ++ z :: B →
          ¬ (Control.selected z.before ∧ z.before.RIP = 0x400310) := by
        rintro A z B sp ⟨sz, rz⟩
        obtain ⟨p, mp, lo, hi, _⟩ := stay A z B sp _ (here_capture sz)
          (by change ReleasePC.reached z.before.RIP.toNat = true; rw [rz]; exact off_400310.1)
        change p.lo ≤ z.before.RIP.toNat at lo
        change z.before.RIP.toNat ≤ p.hi at hi
        rw [rz] at lo hi
        exact off_400310.2 p mp ⟨lo, hi⟩
      have memR : ∀ z, z ∈ rest0 → ∃ A B, rest0 = A ++ z :: B := fun _ m => List.append_of_mem m
      by_cases hE : (enterSite e.before).isSome = true
      · rcases hdrPC _ e _ hR hE with r | r
        · left
          unfold Prepare headerAt
          simp only [hE, ↓reduceIte, r]
        · right
          exact call_none_at_clock machine (H := pre ++ o :: past) (T := rest ++ push :: mid)
            (by rw [hsplit] at inv; simpa using inv) (PostFork.selected_of_enterSite hE) r
      · left
        have hE' : (enterSite e.before).isSome = false := by simpa using hE
        unfold Prepare headerAt
        rw [hH]
        simp only [hE', Bool.false_eq_true, ite_false, List.foldl_append, List.foldl_cons]
        change M.foldl PostFork.hdrF (PostFork.hdrF (h0.foldl PostFork.hdrF none) e0) =
          some 0x400eb5
        have first : PostFork.hdrF (h0.foldl PostFork.hdrF none) e0 = some 0x400eb5 := by
          simp only [PostFork.hdrF, hdr0, ite_true, rip0]
        rw [first]
        rcases PostFork.fold_last M (some 0x400eb5) with eq | ⟨x, memx, hx, eq⟩
        · exact eq
        · obtain ⟨A, B, sp⟩ := memR x (by rw [hR]; simp [memx])
          rcases hdrPC A x B sp hx with r | r
          · rw [eq, r]
          · exfalso
            obtain ⟨P1, P2, hM⟩ := List.append_of_mem memx
            have invW : Invariant installed ((h0 ++ e0 :: P1) ++ x :: (P2 ++ e :: (rest ++ push :: mid)))
                s w := by
              rw [hfull, hR, hM] at inv
              simpa using inv
            have offW : ∀ z ∈ P2 ++ [e], ¬ (Control.selected z.before ∧ z.before.RIP = 0x400310) := by
              intro z mz
              obtain ⟨A', B', sp'⟩ := memR z (by
                rw [hR, hM]
                rcases List.mem_append.mp mz with m | m
                · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
                · rw [List.mem_singleton.mp m]
                  exact List.mem_append_right _ List.mem_cons_self)
              exact offRow A' z B' sp'
            obtain ⟨selE, ripE⟩ := walk machine P2 invW (PostFork.selected_of_enterSite hx) r offW
            exact hE (PostFork.header_isSome selE (by rw [ripE]) (by decide))

/-- `outputToClock_of` instantiated with the shared gate facts. -/
theorem outputToClock (fresh : LaunchFresh) : Sub.ExecIsolation.OutputToClock :=
  outputToClock_of parts_of_inv Coverage.gateTransferCoverage_local
    (fun inv => reached_machineInv inv) ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn
    fresh

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
