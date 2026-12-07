import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerLifetime
import ProvableZdr.Gate.Contracts.Launch.MarkerControl
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.CallActor

/-!
# The child's exec is the first exec of its attempt

Before the child's fork the attempt has no outstanding child, and the fork edge is PID 1's call.
After the fork, an exec would leave the child at the engine image or exiting, and the per-edge
image frame keeps it there. Neither holds at a pending `execve` of the gate copy.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser Extra.ChildTrack

/-- The per-edge child image frame off a successful PID-1 fork. This is
`Sub.ChildExec.ImageStepFrame`, restated here because that module follows the machine
invariant (`ImageStepFrame`). -/
def ImageFrameFor (A : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w d u es tid}, Invariant installed h s w → A h s → tid ≠ pid1 →
    Engine.step P s d = .next u es →
    (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
    ImageStep ⟨s,d,u,es⟩ tid

abbrev ImageFrame : Prop := ImageFrameFor (fun _ s => MachineInv s)

abbrev SourceImageFrame : Prop := ImageFrameFor SourceFacts

theorem ImageFrame.toSource (frame : ImageFrame) : SourceImageFrame :=
  fun inv src other step noFork => frame inv src.machine other step noFork

/-- The invariant's indexed prefix and the archive name the same source state. -/
theorem sourceAtTake {h pre : List Edge} {e : Edge} {tail : List Edge} {s : KernelState}
    (src : SourceFacts h s) (cut : h = pre ++ e :: tail) : SourceFacts (h.take pre.length) e.before := by
  have eq : h.take pre.length = pre := by rw [cut]; simp
  exact eq.symm ▸ src.earlier cut

private theorem current_of_executed {e : Edge} {tid : Tid} (hit : executed e tid = true) :
    e.before.external.current = some tid := by
  obtain ⟨before, decision, after, events⟩ := e
  cases decision with
  | reply answers =>
    by_cases same : before.external.current = some tid
    · exact same
    · simp [executed, Id.run, same] at hit
  | _ => simp [executed, Id.run] at hit

/-- Along a walk of image steps, an exec leaves the child outside at the walk's end. -/
private theorem outside_along {r t p start} {x : Edge} (hit : executed x t = true) :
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

/-- Copy of `ChildTrack.fork_after_start` (private in `ChildExecProjection.lean`): a fork whose
child stays outstanding is after a child-free cut. -/
private theorem fork_after_start {base past pre : List Edge} {f : Edge} {tail tid}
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

/-- No edge of the open attempt before the child's accepted exec is an exec of the child. -/
theorem firstExecFromArchive {A : List Edge → KernelState → Prop} {h s w u es answers tid i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (archive : ∀ {pre : List Edge} {e : Edge} {tail : List Edge},
      h = pre ++ e :: tail → A (h.take pre.length) e.before) (track : ChildTrack rules h s) (frame : ImageFrameFor A)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some tid) :
    ∀ x ∈ attemptEdges (history h) q, executed x tid = false := by
  intro x mem
  obtain ⟨call,pending,_,other,gate⟩ := ChildTrack.pending_at_exec mi hit
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,_⟩ := ChildTrack.channels_at_exec inv mi track hit step
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length, Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have open_ : q.finishAt = none := (windows.win.open_iff _ _ row).mpr active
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
  obtain ⟨prior,preAt,window⟩ := fork_after_start (whole.trans cut) empty live
  obtain ⟨_,positive,⟨args,called⟩,⟨forkCall,_,_⟩,_⟩ := birth
  obtain ⟨priorForks,_,_,noFork,_⟩ := Launch.attempt_fork_window installed (history h) valid quiet row
    window called rfl rfl rfl (by omega)
  rw [window] at mem
  rcases List.mem_append.mp mem with early | late
  · have split : h = h.take (q.beginAt+1) ++ prior ++ (f :: tail) := by
      rw [List.append_assoc, ← window, whole]
    rw [split] at inv
    exact MarkerHistory.before_fork inv other empty priorForks x early
  · rcases List.mem_cons.mp late with rfl | later
    · cases executes : executed x tid with
      | false => rfl
      | true =>
        obtain ⟨selected,_,_⟩ := pendingSyscall_lookup forkCall
        exact (other (Option.some.inj ((current_of_executed executes).symm.trans selected))).elim
    · have frames : ∀ y ∈ tail, ImageStep y tid := by
        intro y inside
        have member : y ∈ h := by rw [cut]; simp [inside]
        obtain ⟨front,back,splitY⟩ := List.append_of_mem member
        have pos : h[front.length]? = some y := by rw [splitY]; simp
        obtain ⟨v,atY⟩ := inv.prefix front.length y pos
        have stepY := reached_edge_step inv.reached member
        obtain ⟨before,decision,after,events⟩ := y
        exact frame atY (archive splitY) other stepY (noFork _ inside)
      cases executes : executed x tid with
      | false => rfl
      | true =>
        have outside := outside_along executes walk frames later
        obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
        rcases outside _ found with image | ⟨work,exiting⟩
        · exact (gate image).elim
        · cases phase.symm.trans exiting

end ProvableZdr.Gate.Proof.Extra.EngineReplay
