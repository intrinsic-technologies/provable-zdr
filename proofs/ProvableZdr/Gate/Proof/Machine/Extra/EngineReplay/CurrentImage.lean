import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FirstExec
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Advance

/-!
# A current record's child runs the engine

A started projection retains an exec of its child from its own attempt window. As in `firstExec`,
that exec is after the child's fork, and the per-edge image frame (`ImageFrame`)
keeps the child at the engine image or exiting from there on.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser Extra.ChildTrack

/-- The exec retained by a started projection is an edge of its attempt window. -/
theorem exec_mem_of_projection {tr q run joint} (projected : childProjection tr q = some run)
    (start : run.jointStart = some joint) : ∃ exec ∈ attemptEdges tr q, executed exec run.tid = true := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at projected
  obtain ⟨tid,_,source,_,sink,_,projected⟩ := projected
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  split at projected
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at projected
    obtain ⟨_,_,rfl⟩ := projected
    cases start
  next exec tail eq =>
    have eq : cut.dropWhile (fun e => !executed e tid) = exec :: tail := eq
    cases projected
    have head := List.head?_dropWhile_not (fun e => !executed e tid) cut
    rw [eq] at head
    have did : executed exec tid = true := by simpa using head
    have inCut : exec ∈ cut := (List.dropWhile_sublist _).subset (by rw [eq]; exact List.mem_cons_self ..)
    refine ⟨exec, ?_, did⟩
    cases bounded : deadlinePrefix tid es with
    | none => simpa only [cut,bounded,Option.getD_none] using inCut
    | some p =>
      have inP : exec ∈ p := by simpa only [cut,bounded,Option.getD_some] using inCut
      rw [(deadlinePrefix_cut bounded).1] at inP
      exact List.mem_of_mem_take inP

/-- Copy of the private `current_of_executed` of `FirstExec.lean`. -/
private theorem current_of_executed' {e : Edge} {tid : Tid} (hit : executed e tid = true) :
    e.before.external.current = some tid := by
  obtain ⟨before, decision, after, events⟩ := e
  cases decision with
  | reply answers =>
    by_cases same : before.external.current = some tid
    · exact same
    · simp [executed, Id.run, same] at hit
  | _ => simp [executed, Id.run] at hit

/-- Copy of the private `outside_along` of `FirstExec.lean`. -/
private theorem outside_along' {r t p start} {x : Edge} (hit : executed x t = true) :
    ∀ {tail ph s'}, Walk r t p start tail ph s' → (∀ y ∈ tail, ImageStep y t) → x ∈ tail →
      Outside s' t := by
  intro tail ph s' walk
  induction walk with
  | born _ => intro _ mem; simp at mem
  | @step tail a b e _ _ _ _ ih =>
    intro frames mem
    rcases List.mem_append.mp mem with old | last
    · exact (frames e (by simp)).outside
        (.inl (ih (fun y inside => frames y (List.mem_append_left _ inside)) old))
    · obtain rfl := List.mem_singleton.mp last
      exact (frames x (by simp)).outside (.inr hit)

/-- Copy of the private `fork_after_start` of `FirstExec.lean`. -/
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

/-- The child of the active attempt runs the engine or exits once it has executed inside the
attempt's window, whether or not a deadline cut has been delivered since. -/
theorem windowImageFromSource (frame : SourceImageFrame) {h s w i q x tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (mem : x ∈ attemptEdges (history h) q) (hit : executed x tid = true)
    (found : s.external.task? tid = some t) (live : t.exitWork = none) :
    childExecutable s tid = some 4 := by
  have machines := sourceMachines src
  have track := src.extra.childTrack
  have lo := ((inv.endpoint.refined.attempts.processes i q row).child tid childAt).1
  have other : tid ≠ pid1 := by intro atInit; rw [atInit] at lo; exact Nat.lt_irrefl 1 lo
  obtain ⟨pre,f,tail,p,ph,cut,birth,alive,walk⟩ :=
    ChildTrack.incarnation track inv.endpoint.refined.lifetime.domain other found
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length, Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have open_ : q.finishAt = none := (windows.win.open_iff _ _ row).mpr act
  have notEmpty : attemptEdges (history h) q ≠ [] := fun empty => by simp [empty] at mem
  have empty := Launch.attempt_begin_no_child installed (history h) valid quiet row notEmpty
  change outstandingChild _ = none at empty
  have whole : h.take (q.beginAt+1) ++ attemptEdges (history h) q = h := by
    simp only [attemptEdges,open_,Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
    exact List.take_append_drop _ _
  have baseEq : ((history h).edges.take ((q.finishAt.getD (history h).edges.length) + 1)).take (q.beginAt+1) =
      h.take (q.beginAt+1) := by
    simp only [open_,Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
  rw [baseEq] at empty
  obtain ⟨prior,preAt,window⟩ := fork_after_start' (whole.trans cut) empty alive
  obtain ⟨_,positive,⟨args,called⟩,⟨forkCall,_,_⟩,_⟩ := birth
  obtain ⟨priorForks,_,_,noFork,_⟩ := Launch.attempt_fork_window installed (history h) valid quiet row
    window called rfl rfl rfl (by omega)
  rw [window] at mem
  rcases List.mem_append.mp mem with early | late
  · have split : h = h.take (q.beginAt+1) ++ prior ++ (f :: tail) := by
      rw [List.append_assoc, ← window, whole]
    rw [split] at inv
    rw [MarkerHistory.before_fork inv other empty priorForks x early] at hit
    cases hit
  · rcases List.mem_cons.mp late with rfl | later
    · obtain ⟨selected,_,_⟩ := pendingSyscall_lookup forkCall
      exact (other (Option.some.inj ((current_of_executed' hit).symm.trans selected))).elim
    · have frames : ∀ y ∈ tail, ImageStep y tid := by
        intro y inside
        have member : y ∈ h := by rw [cut]; simp [inside]
        obtain ⟨front,back,splitY⟩ := List.append_of_mem member
        have pos : h[front.length]? = some y := by rw [splitY]; simp
        obtain ⟨v,atY⟩ := inv.prefix front.length y pos
        have stepY := reached_edge_step inv.reached member
        obtain ⟨before,decision,after,events⟩ := y
        exact frame atY (sourceAtTake src splitY) other stepY (noFork _ inside)
      rcases outside_along' hit walk frames later _ found with image | ⟨work,exiting⟩
      · exact image
      · simp [Task.exitWork,exiting] at live

theorem windowImage (frame : ImageFrame) {h s w i q x tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (mem : x ∈ attemptEdges (history h) q) (hit : executed x tid = true)
    (found : s.external.task? tid = some t) (live : t.exitWork = none) :
    childExecutable s tid = some 4 :=
  @windowImageFromSource (ImageFrame.toSource frame) h s w i q x tid t inv src row act childAt mem hit
    found live

/-- The child of a current record that has not begun exit has the engine image. -/
theorem currentImageFromSource (frame : SourceImageFrame) {h s w i q run joint t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : s.external.task? run.tid = some t) (live : t.exitWork = none) :
    childExecutable s run.tid = some 4 := by
  obtain ⟨x,mem,hit⟩ := exec_mem_of_projection rec.projection rec.started
  exact windowImageFromSource frame inv src rec.attempt cur.1 rec.channels.1 mem hit found live

end ProvableZdr.Gate.Proof.Extra.EngineReplay
