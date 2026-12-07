import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillStep
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FirstExec
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedStep
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

/-! # The child is live at its accepted exec (`ExecLive`)

The child's attempt splits at its fork: before the fork the child has no task, the fork edge is
PID 1's `clone`, and after it every edge is a `KillStep`. A `KillStep` keeps a *marked* child
marked (not exiting, wake set, SIGKILL queued in its group), marks the child where its group exit
is committed while it is not exiting, and marks it at PID 1's `kill` of the live child.

At the accepted exec the child is the selected task in the syscall phase, so G1 (`gateQuiet`) says
its shared-signal wake is clear: it is not marked. So no edge of the attempt is a kill of the live
child, and the child's group exit is not committed. The deadline cut is then empty, and the exec
keeps the group live.

The per-edge `KillStep` reads the source invariant and the held facts of each archived edge
(`Invariant.prefix`, `SourceFacts.past`), so the proof stays inside the history induction that
consumes `ExecLive` (`Extra.EngineReplay.replayStep`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive

/-- Exec frame premise: an accepted exec of a child whose
group exit is not committed and which has no signal pending leaves its group live. (The leader
status is open at the source by `Frame.Publication.Rows.initial`.) -/
def ExecKeep : Prop :=
  ∀ {h s w answers u es tid}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    groupExitOf s.external tid = none →
    (∀ t, s.external.task? tid = some t → t.signalPending = false) →
    Extra.EngineReplay.Unkilled u tid

/-- `ExecLive` with the source facts of the exec edge (the form `replayStep` can supply). -/
def ExecLiveSrc : Prop :=
  ∀ {h s w answers u es tid i q}, Invariant installed h s w → SourceFacts h s → MachineInv s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid →
    Extra.EngineReplay.Unkilled u tid ∧
      deadlinePrefix tid (attemptEdges (history h) q ++ [⟨s,.reply answers,u,es⟩]) = none

/-! ## The deadline cut of a list whose kills all hit a dead child -/

/-- Copy of `ProcFrames.success_at_takeWhile` (private there). -/
private theorem success_at_takeWhile' {α} (test : α → Bool) (xs : List α) {x : α}
    (atCut : xs[(xs.takeWhile fun e => !test e).length]? = some x) : test x = true := by
  induction xs with
  | nil => simp at atCut
  | cons y ys ih =>
    cases yes : test y
    · exact ih (by simpa [List.takeWhile_cons, yes] using atCut)
    · simp [yes] at atCut
      exact atCut ▸ yes

/-- If every successful kill of `tid` on the list finds the child dead, the list has no cut. -/
theorem deadlinePrefix_none_of_dead {tid : Tid} {L : List Edge}
    (dead : ∀ x ∈ L, KillCall tid x = true → Alive tid x.before = false) :
    deadlinePrefix tid L = none := by
  unfold deadlinePrefix
  dsimp only
  generalize beforeEq : L.takeWhile (fun e => !KillCall tid e) = before
  cases hd : (L.drop before.length).head? with
  | none => simp [hd]
  | some send =>
    have atCut : L[before.length]? = some send := by rwa [List.head?_drop] at hd
    have mem : send ∈ L := List.mem_of_getElem? atCut
    have hit : KillCall tid send = true := success_at_takeWhile' (KillCall tid) L (beforeEq ▸ atCut)
    simp [hd, dead send mem hit, guard]

/-! ## The walk after the fork -/

/-- Along a walk of kill steps: the group exit stays uncommitted unless the child is marked, and a
kill of the live child leaves it marked at the end. -/
theorem marks_along {r t p start} :
    ∀ {tail ph s'}, Extra.ChildTrack.Walk r t p start tail ph s' → (∀ y ∈ tail, KillStep y t) →
      (groupExitOf start.external t = none ∨ Marked start.external t) →
      (groupExitOf s'.external t = none ∨ Marked s'.external t) ∧
        (∀ x ∈ tail, KillCall t x = true → Alive t x.before = true → Marked s'.external t) := by
  intro tail ph s' walk
  induction walk with
  | born _ => exact fun _ init => ⟨init, fun _ mem => by simp at mem⟩
  | @step tail a b e _ _ _ _ ih =>
    intro frames init
    have old := ih (fun y inside => frames y (List.mem_append_left _ inside)) init
    have edge := frames e (by simp)
    refine ⟨?_, ?_⟩
    · rcases old.1 with none_ | marked
      · cases now : groupExitOf e.after.external t with
        | none => exact .inl rfl
        | some _ => exact .inr (edge.commit none_ (by simp [now]))
      · exact .inr (edge.marked marked)
    · intro x mem hit alive
      rcases List.mem_append.mp mem with early | last
      · exact edge.marked (old.2 x early hit alive)
      · obtain rfl := List.mem_singleton.mp last
        exact edge.kill hit alive

/-! ## Before the fork -/

/-- Copy of `FirstExec.fork_after_start` (private there). -/
private theorem fork_after_start' {base past pre : List Edge} {f : Edge} {tail tid}
    (cut : base ++ past = pre ++ f :: tail) (empty : outstandingChild base = none)
    (live : ∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) :
    ∃ prior, pre = base ++ prior ∧ past = prior ++ f :: tail := by
  rcases List.append_eq_append_iff.mp cut with yes | ⟨xs,baseAt,body⟩
  · exact yes
  · cases xs with
    | nil =>
      simp only [List.nil_append,List.append_nil] at baseAt body
      exact ⟨[],by simp [baseAt],body.symm⟩
    | cons x xs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj body
      have atCut := live xs.length (by simp)
      change outstandingChild ((pre ++ [f]) ++ (xs ++ past).take xs.length) = some tid at atCut
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.append_assoc,
        List.singleton_append,←baseAt,empty] at atCut
      contradiction

/-- Before the child's fork it has no task (the pattern of `MarkerHistory.before_fork`). -/
theorem absent_before_fork {base prior tail : List Edge} {s w tid}
    (inv : Invariant installed (base ++ prior ++ tail) s w) (other : tid ≠ pid1)
    (start : outstandingChild base = none)
    (first : ∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 →
      ∀ n, c.result = some n → n ≤ 0) : ∀ e ∈ prior, e.before.external.task? tid = none := by
  intro e mem
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  have empty := ChildPremises.outstanding_none_before_fork base left start
    (fun x hx => first x (List.mem_append_left _ hx))
  let pre := base ++ left
  have split : base ++ (left ++ e :: right) ++ tail = pre ++ e :: (right ++ tail) := by
    simp [pre,List.append_assoc]
  rw [split] at inv
  obtain ⟨_,source⟩ := inv.prefix pre.length e (by simp)
  have free : outstandingChild ((pre ++ e :: (right ++ tail)).take pre.length) ≠ some tid := by
    rw [show (pre ++ e :: (right ++ tail)).take pre.length = pre by simp, empty]
    simp
  cases atTid : e.before.external.task? tid with
  | none => rfl
  | some task =>
    have present : tid ∈ e.before.external.tasks := by
      change e.before.external.tasks.get? tid = some task at atTid
      simpa using Option.isSome_of_eq_some atTid
    exact (free ((source.endpoint.refined.lifetime.domain.task tid present).resolve_left other).symm).elim

theorem dead_of_absent {s : KernelState} {tid : Tid} (absent : s.external.task? tid = none) :
    Alive tid s = false := by
  change ((s.external.task? tid).any (fun t => t.exitWork.isNone) && _) = false
  simp [absent]

/-- A kill is PID 1's call: an edge whose call is another task's is not one. -/
theorem killCall_of_caller {e : Edge} {tid : Tid}
    (other : ∀ c, e.call = some c → c.tid ≠ pid1) : KillCall tid e = false := by
  cases hit : KillCall tid e with
  | false => rfl
  | true =>
    obtain ⟨c, call, who, _, _⟩ := Contracts.Attempt.killCall_call hit
    exact (other c call who).elim

theorem killCall_of_number {e : Edge} {tid : Tid}
    (other : ∀ c, e.call = some c → c.nr ≠ 62) : KillCall tid e = false := by
  cases hit : KillCall tid e with
  | false => rfl
  | true =>
    obtain ⟨c, call, _, nr, _⟩ := Contracts.Attempt.killCall_call hit
    exact (other c call nr).elim

/-! ## G1 at the exec -/

/-- At the accepted exec the child is not marked: G1 clears its wake. -/
theorem not_marked_at_exec (others : Pid1ResumeOthers) {h s w tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (ref : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1) :
    ¬ Marked s.external tid := by
  intro marked
  have quiet := pending_quiet_src others inv src ref child
  have wake := (marked ref.task (Option.get_mem ref.present) (Running.exitWork (pending_running ref))).1
  simp [Task.signalPending, wake] at quiet


/-! ## The image walk after the fork -/

/-- Along a walk of image steps, a child outside the gate image (engine image or exiting) at some
edge's source is outside at the walk's end. -/
theorem outside_persist {r t p start} :
    ∀ {tail ph s'}, Extra.ChildTrack.Walk r t p start tail ph s' →
      (∀ y ∈ tail, Extra.ChildTrack.ImageStep y t) →
      ∀ x ∈ tail, Extra.ChildTrack.Outside x.before t → Extra.ChildTrack.Outside s' t := by
  intro tail ph s' walk
  induction walk with
  | born _ => intro _ x mem; simp at mem
  | @step tail a b e _ _ _ _ ih =>
    intro frames x mem out
    have edge := frames e (by simp)
    rcases List.mem_append.mp mem with old | last
    · exact edge.outside (.inl (ih (fun y inside => frames y (List.mem_append_left _ inside)) x old out))
    · obtain rfl := List.mem_singleton.mp last
      exact edge.outside (.inl out)

/-! ## Assembly -/

/-- The fork edge is PID 1's reply, so its source has PID 1's pending `clone`. -/
private theorem fork_reply {f : Edge} {args n} {fc : KernelData.PendingSyscall f.before.external pid1}
    (pending : f.before.external.pendingSyscall? pid1 = some fc)
    (called : f.call = some ⟨pid1, 57, args, some n⟩) : ∃ a, f.decision = .reply a := by
  rcases Contracts.Attempt.call_cases called with ⟨a, d, _⟩ | ⟨a, d⟩
  · exact ⟨a, d⟩
  · obtain ⟨_, task, entry, wt, found, phase, _⟩ := Contracts.Attempt.call_resume d called
    obtain ⟨_, present, running⟩ := pendingSyscall_lookup fc
    rw [found] at present
    cases Option.some.inj present
    rw [phase] at running
    simp at running

/-- `SigkillDfl` at the current source and at every archived source: boot, then one accepted step
at a time, each from its archived invariant and held facts. -/
theorem dfl_along (boot : SigkillDflBoot) (stepDfl : SigkillDflStep) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SigkillDfl s.external ∧ ∀ pre x tail, h = pre ++ x :: tail → SigkillDfl x.before.external := by
  have key : ∀ {pre t}, Reached installed pre t → (∃ rest, h = pre ++ rest) → SigkillDfl t.external := by
    intro pre t r
    induction r with
    | boot _ loaded => exact fun _ => boot loaded
    | @snoc pre0 t0 d u0 es0 r0 stepped ih =>
      rintro ⟨rest, split⟩
      have split' : h = pre0 ++ ⟨t0, d, u0, es0⟩ :: rest := by rw [split]; simp
      have old := ih ⟨⟨t0, d, u0, es0⟩ :: rest, split'⟩
      have pos : h[pre0.length]? = some ⟨t0, d, u0, es0⟩ := by rw [split']; simp
      obtain ⟨v, atX⟩ := inv.prefix pre0.length _ pos
      have prefixEq : h.take pre0.length = pre0 := by rw [split']; simp
      rw [prefixEq] at atX
      exact stepDfl atX (src.past split').1.1 old stepped
  refine ⟨key inv.reached ⟨[], by simp⟩, fun pre x tail split => ?_⟩
  have pos : h[pre.length]? = some x := by rw [split]; simp
  obtain ⟨v, atX⟩ := inv.prefix pre.length x pos
  have prefixEq : h.take pre.length = pre := by rw [split]; simp
  rw [prefixEq] at atX
  exact key atX.reached ⟨x :: tail, split⟩

theorem execLiveFromSource (others : Pid1ResumeOthers) (image : Extra.EngineReplay.SourceImageFrame)
    (kills : KillFrame) (keep : ExecKeep) (dflBoot : SigkillDflBoot) (dflStep : SigkillDflStep) :
    ExecLiveSrc := by
  intro h s w answers u es tid i q inv src mi step hit active row qchild
  have dflAt := (dfl_along dflBoot dflStep inv src).2
  obtain ⟨call, pending, _, other, gate⟩ := Extra.ChildTrack.pending_at_exec mi hit
  obtain ⟨pre, f, tail, p, cut, birth, live, walk, _⟩ :=
    Extra.ChildTrack.channels_at_exec inv mi src.extra.childTrack hit step
  -- the attempt window splits at the fork (as in `Extra.EngineReplay.firstExec`)
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length, Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have open_ : q.finishAt = none := (windows.win.open_iff _ _ row).mpr active
  have whole : h.take (q.beginAt+1) ++ attemptEdges (history h) q = h := by
    simp only [attemptEdges, open_, Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
    exact List.take_append_drop _ _
  have notEmpty : attemptEdges (history h) q ≠ [] := by
    intro empty
    obtain ⟨lt, _, ⟨q0, at0, _, none0, _⟩, _⟩ := Launch.attempt_birth_and_active installed h valid quiet row
    rw [empty, List.append_nil] at whole
    rw [whole, row] at at0
    cases Option.some.inj at0
    rw [qchild] at none0
    cases none0
  have empty := Launch.attempt_begin_no_child installed (history h) valid quiet row notEmpty
  change outstandingChild _ = none at empty
  have baseEq : ((history h).edges.take ((q.finishAt.getD (history h).edges.length) + 1)).take (q.beginAt+1) =
      h.take (q.beginAt+1) := by
    simp only [open_, Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
  rw [baseEq] at empty
  obtain ⟨prior, preAt, window⟩ := fork_after_start' (whole.trans cut) empty live
  obtain ⟨_, positive, ⟨args, called⟩, ⟨forkCall, forkPending, forkNr, child0, at0, parked⟩, _⟩ := birth
  obtain ⟨priorForks, _, _, noFork, _⟩ := Launch.attempt_fork_window installed (history h) valid quiet row
    window called rfl rfl rfl (by omega)
  -- archived facts at each edge after the fork
  have archived : ∀ y ∈ tail, ∃ front v, h = front ++ y :: (h.drop (front.length + 1)) ∧
      Invariant installed front y.before v ∧ Held front y.before ∧
      Engine.step P y.before y.decision = .next y.after y.events := by
    intro y inside
    have member : y ∈ h := by rw [cut]; simp [inside]
    obtain ⟨front, back, splitY⟩ := List.append_of_mem member
    have pos : h[front.length]? = some y := by rw [splitY]; simp
    obtain ⟨v, atY⟩ := inv.prefix front.length y pos
    have prefixEq : h.take front.length = front := by rw [splitY]; simp
    rw [prefixEq] at atY
    have backEq : back = h.drop (front.length + 1) := by rw [splitY]; simp
    refine ⟨front, v, backEq ▸ splitY, atY, (src.past splitY).1, ?_⟩
    exact Sub.Pid1Stack.reached_edge_step inv.reached member
  -- the child stays a present gate copy at every edge's source (image walk)
  have images : ∀ y ∈ tail, Extra.ChildTrack.ImageStep y tid := by
    intro y inside
    obtain ⟨front, v, cutY, atY, _, stepY⟩ := archived y inside
    obtain ⟨before, decision, after, events⟩ := y
    exact image atY (src.earlier cutY) other stepY (noFork _ inside)
  have notOutside : ¬ Extra.ChildTrack.Outside s tid := by
    intro out
    obtain ⟨_, present, phase⟩ := pendingSyscall_lookup call
    rcases out _ present with engine | ⟨work, exiting⟩
    · exact gate engine
    · rw [exiting] at phase
      simp at phase
  have gateAt : ∀ y ∈ tail, (y.before.external.task? tid).isSome = true ∧ childExecutable y.before tid ≠ some 4 := by
    intro y inside
    have inside' : ¬ Extra.ChildTrack.Outside y.before tid :=
      fun out => notOutside (outside_persist walk images y inside out)
    cases found : y.before.external.task? tid with
    | none => exact (inside' (fun task row => by rw [found] at row; cases row)).elim
    | some task =>
      refine ⟨rfl, fun engine => inside' (fun task' row => .inl engine)⟩
  -- the machine invariant at every earlier edge's source (PID 1's credentials at a 62)
  have archiveOf : ∀ front (y : Edge) rest, h = front ++ y :: rest → ∀ e ∈ front, MachineInv e.before := by
    intro front y rest split e he
    obtain ⟨pre, tl, sp⟩ := List.append_of_mem he
    exact (src.past (show h = pre ++ e :: (tl ++ y :: rest) by rw [split, sp]; simp)).1.1
  -- every edge after the fork is a kill step
  have frames : ∀ y ∈ tail, KillStep y tid := by
    intro y inside
    obtain ⟨front, v, splitY, atY, held, stepY⟩ := archived y inside
    obtain ⟨present, gateY⟩ := gateAt y inside
    have dflY := dflAt front y _ splitY
    obtain ⟨before, decision, after, events⟩ := y
    exact kills atY held (archiveOf front _ _ splitY) dflY other present gateY stepY
  -- the fork leaves the child's group exit uncommitted
  have init : groupExitOf f.after.external tid = none := by
    have member : f ∈ h := by rw [cut]; simp
    obtain ⟨front, back, splitF⟩ := List.append_of_mem member
    have pos : h[front.length]? = some f := by rw [splitF]; simp
    obtain ⟨v, atF⟩ := inv.prefix front.length f pos
    have stepF := Sub.Pid1Stack.reached_edge_step inv.reached member
    obtain ⟨a, decided⟩ := fork_reply forkPending called
    obtain ⟨before, decision, after, events⟩ := f
    dsimp only at decided
    subst decided
    have quietF := (Extra.ChildTrack.forkCopies_quiet_of_reply atF (src.prefixMachine _ member)
      forkPending forkNr stepF called).2 child0 at0
    exact quietF.2
  obtain ⟨groupNow, killsNow⟩ := marks_along walk frames (.inl init)
  have unmarked := not_marked_at_exec others inv src call other
  have groupLive : groupExitOf s.external tid = none := groupNow.resolve_right unmarked
  -- every kill in the attempt finds the child dead
  have priorAbsent := by
    have split : h = h.take (q.beginAt+1) ++ prior ++ (f :: tail) := by
      rw [List.append_assoc, ← window, whole]
    rw [split] at inv
    exact absent_before_fork inv other empty priorForks
  have forkQuiet : KillCall tid f = false :=
    killCall_of_number (fun c seen => by rw [called] at seen; cases seen; exact (by decide : (57 : Nat) ≠ 62))
  have execQuiet : KillCall tid ⟨s,.reply answers,u,es⟩ = false := by
    apply killCall_of_caller
    intro c seen who
    rcases Contracts.Attempt.call_cases seen with ⟨_, _, selected⟩ | ⟨_, d⟩
    · have now := call.selected
      rw [selected, who] at now
      exact other (Option.some.inj now).symm
    · cases d
  refine ⟨?_, ?_⟩
  · apply keep inv mi step hit groupLive
    intro t found
    have same : t = call.task := Option.some.inj (found.symm.trans (Option.get_mem call.present))
    rw [same]
    exact pending_quiet_src others inv src call other
  · apply deadlinePrefix_none_of_dead
    intro x mem hit' 
    rw [window] at mem
    rcases List.mem_append.mp mem with inAttempt | last
    · rcases List.mem_append.mp inAttempt with early | late
      · exact dead_of_absent (priorAbsent x early)
      · rcases List.mem_cons.mp late with rfl | later
        · rw [forkQuiet] at hit'; cases hit'
        · cases alive : Alive tid x.before with
          | false => rfl
          | true => exact (unmarked (killsNow x later hit' alive)).elim
    · obtain rfl := List.mem_singleton.mp last
      rw [execQuiet] at hit'; cases hit'

end ProvableZdr.Gate.Proof.KfSigkill
