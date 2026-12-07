import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitJointEvents
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroup

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill

/-- J3 (joint history): the committed group status of the current exiting engine is the
status of its exit work. Cleanup recomputes the work status from it, and notification publishes it.
`ParentKillGroupStatus` states this only at a pending PID-1 kill. -/
theorem jointGroupStatusAtExit {h j w i q run joint t work} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (current : j.external.current = some run.tid) (found : j.external.task? run.tid = some t)
    (phase : t.phase = .exiting work) :
    ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status := by
  have carried := SourceFacts.carried (X := fun _ k => ChildExitCommitments k.external)
    (fun _ loaded => ChildExitCommitments.boot loaded) (by
      intro past k cursor d u es prior facts old edge
      cases d with
      | reply => exact Src.Copies.reply prior facts old edge
      | resume => exact ExitCommit.resume prior facts.machine old edge
      | schedule => exact old.schedule facts.machine edge
      | run => exact old.run facts.machine edge
      | trigger | externalPipeEnd | reapExternal => exact False.elim (KernelFrame.accepted facts.machine edge)
      | network =>
        have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view edge)
        change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects k at view
        apply old.setter
        apply SetterFrame.of_tables
        · simpa only [EngineProjection.withoutNetworkObjects] using congrArg (fun v : KernelState => v.external.tasks) view
        · simpa only [EngineProjection.withoutNetworkObjects] using congrArg (fun v : KernelState => v.external.processes) view) inv src
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  obtain ⟨_,facts⟩ := src.machine.procs
  rw [facts.leaders _ _ found]
  have commit := carried other (work := work) (by rw [found]; simp [Task.exitWork,phase])
  change (groupExitOf j.external run.tid).getD work.status = _
  rw [commit]
  rfl

open ProvableZdr.Gate.FrameProofs
private theorem afterForkSite {h j w} {i : Nat} {q tid t} (inv : Invariant installed h j w) (src : SourceFacts h j)
    (row : (monAt installed h).attempts[i]? = some q) (out : outstandingChild h = some tid)
    (found : j.external.task? tid = some t) {base prior suffix : List Edge} {f : Edge} {c : Call}
    (whole : h = base ++ (prior ++ f :: suffix)) (baseLen : base.length = q.beginAt + 1)
    (window : attemptEdges (history h) q = prior ++ f :: suffix)
    (call : f.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val)
    {S1 S2 : List Edge} {x : Edge} (cut : suffix = S1 ++ x :: S2) :
    ∃ front v, Invariant installed front x.before v ∧ SourceFacts front x.before ∧
      outstandingChild front = some tid ∧ Engine.step P x.before x.decision = .next x.after x.events ∧
      ∃ task, x.after.external.task? tid = some task := by
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length,
      Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_,_,_,noFork,activeAt,_,pipesAt⟩ :=
    Launch.attempt_fork_window installed (history h) valid quiet row window call who nr result positive
  obtain ⟨front,frontDef⟩ : ∃ front, front = base ++ prior ++ [f] ++ S1 := ⟨_,rfl⟩
  have split : h = front ++ x :: S2 := by rw [whole,cut,frontDef]; simp
  have frontLen : front.length = q.beginAt + 1 + prior.length + 1 + S1.length := by
    rw [frontDef]; simp [baseLen]; omega
  have pos : h[front.length]? = some x := by rw [split]; simp
  have taken : h.take front.length = front := by rw [split]; simp
  have dropped : h.drop front.length = x :: S2 := by rw [split]; simp
  have mem : x ∈ h := by rw [split]; simp
  have step := reached_edge_step inv.reached mem
  have later : ∀ y ∈ x :: S2, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some n → False :=
    fun y inside => noFork y (by rw [cut]; exact List.mem_append_right _ inside)
  have outAt : outstandingChild front = some tid :=
    Src.Copies.outstanding_back (x :: S2) front (by rw [← split]; exact out) later
  obtain ⟨v,invAt⟩ := inv.prefix front.length x pos
  rw [taken] at invAt
  have alive : ∃ t, x.after.external.task? tid = some t := by
    cases gone : x.after.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none =>
      have absent := inv.endpoint.refined.lifetime.gone tid front.length x out pos
        (by rw [taken]; exact outAt) gone
        (fun y inside c n call who nr res =>
          (later y (by rw [dropped] at inside; exact inside) c n call who nr res).elim)
      rw [found] at absent
      contradiction
  exact ⟨front,v,invAt,taken ▸ sourceAtTake src split,outAt,step,alive⟩

def SelectedPresentNoExit : Prop :=
  ∀ {front v tid} (x : Edge), Invariant installed front x.before v → SourceFacts front x.before →
    outstandingChild front = some tid → tid ≠ pid1 → ChildSink.selected tid x = true →
    Engine.step P x.before x.decision = .next x.after x.events →
    (∃ task, x.after.external.task? tid = some task) → Ladder.exitStatus? x.events = none

theorem exitNotInStepsOf (localStep : SelectedPresentNoExit) {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (record : Recorded h i q run joint) (cur : Current h i q run.tid)
    (found : j.external.task? run.tid = some t) :
    ∀ e ∈ run.steps, Ladder.exitStatus? e.events = none := by
  intro e member
  obtain ⟨child,input,output⟩ := record.channels
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length,
      Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have open_ : q.finishAt = none := (windows.win.open_iff _ _ record.attempt).mpr cur.1
  have begun : q.beginAt < h.length :=
    (Launch.attempt_birth_and_active installed (history h).edges valid quiet record.attempt).1
  have proj := record.projection
  have uncut := cur.2.2
  unfold childProjection at proj
  simp only [child,input,output,Option.bind_eq_bind,Option.bind_some,uncut,Option.getD_none] at proj
  have windowCut := (List.takeWhile_append_dropWhile
    (p := fun x => !executed x run.tid) (l := attemptEdges (history h) q)).symm
  have head := List.head?_dropWhile_not (fun x => !executed x run.tid) (attemptEdges (history h) q)
  generalize (attemptEdges (history h) q).takeWhile (fun x => !executed x run.tid) = early at windowCut
  generalize (attemptEdges (history h) q).dropWhile (fun x => !executed x run.tid) = xs
    at proj windowCut head
  cases xs with
  | nil => simp [guard] at proj; contradiction
  | cons exec tail =>
    simp only [Option.pure_def,Option.some.injEq] at proj
    have startAt : some exec.after = run.jointStart := congrArg ChildRun.jointStart proj
    have steps := congrArg ChildRun.steps proj
    change tail.filter (ChildSink.selected run.tid) = run.steps at steps
    rw [← steps] at member
    obtain ⟨inside,selected⟩ := List.mem_filter.mp member
    have hit : executed exec run.tid = true := by simpa using head
    have notEmpty : attemptEdges (history h) q ≠ [] := by rw [windowCut]; simp
    have empty := Launch.attempt_begin_no_child installed (history h) valid quiet record.attempt notEmpty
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
    obtain ⟨base,baseDef⟩ : ∃ base, base = h.take (q.beginAt+1) := ⟨_,rfl⟩
    rw [← baseDef] at whole empty
    have baseLen : base.length = q.beginAt + 1 := by rw [baseDef,List.length_take]; omega
    obtain ⟨pre0,pre0Def⟩ : ∃ pre0, pre0 = base ++ early := ⟨_,rfl⟩
    have hsplit : h = pre0 ++ exec :: tail := by
      have eq := whole.symm
      rw [windowCut] at eq
      rw [pre0Def,List.append_assoc]
      exact eq
    have posE : h[pre0.length]? = some exec := by rw [hsplit]; simp
    have takenE : h.take pre0.length = pre0 := by rw [hsplit]; simp
    obtain ⟨vE,invE⟩ := inv.prefix pre0.length exec posE
    rw [takenE] at invE
    have heldE := (src.past hsplit).1
    have stepE := reached_edge_step inv.reached (show exec ∈ h by rw [hsplit]; simp)
    obtain ⟨s0,d0,u0,es0⟩ := exec
    cases d0 with
    | reply answers =>
      obtain ⟨pre,f,tail',p,cut,birth,live,_⟩ :=
        ChildTrack.channels_at_exec invE heldE.1 heldE.2.childTrack hit stepE
      obtain ⟨prior,_,earlyAt⟩ := Src.Copies.fork_after_start (pre0Def.symm.trans cut) empty live
      obtain ⟨_,positive,⟨args,called⟩,_⟩ := birth
      have window : attemptEdges (history h) q =
          prior ++ f :: (tail' ++ ⟨s0,.reply answers,u0,es0⟩ :: tail) := by
        rw [windowCut,earlyAt]; simp
      have whole' : h = base ++ (prior ++ f :: (tail' ++ ⟨s0,.reply answers,u0,es0⟩ :: tail)) := by
        rw [← window]; exact whole.symm
      obtain ⟨a,b,cut⟩ := List.append_of_mem inside
      obtain ⟨front,v,invAt,srcAt,outAt,step,row⟩ := afterForkSite inv src record.attempt cur.2.1 found
        whole' baseLen window called rfl rfl rfl (by omega)
        (S1 := tail' ++ [⟨s0,.reply answers,u0,es0⟩] ++ a) (S2 := b) (x := e) (by rw [cut]; simp)
      have lo := ((inv.endpoint.refined.attempts.processes i q record.attempt).child run.tid child).1
      exact localStep e invAt srcAt outAt (fun eq => Nat.ne_of_gt lo (congrArg Tid.val eq)) selected step row
    | _ => simp [executed,Id.run] at hit

theorem selectedPresentNoExit : SelectedPresentNoExit := by
  intro front v tid x inv src out off selected step alive
  obtain ⟨s,d,u,es⟩ := x
  obtain ⟨t,row⟩ := alive
  have noExit (clean : NoExits es) : Ladder.exitStatus? es = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro e mem
    cases e <;> first | rfl | exact (clean _ _ mem).elim
  obtain ⟨_,facts⟩ := src.machine.procs
  cases d with
  | run i =>
    have cur : s.external.current = some tid := by simpa [ChildSink.selected] using selected
    rcases runEvents src.machine cur step with rfl | ⟨trap,rfl⟩ <;> rfl
  | schedule who => rw [scheduleEvents src.machine step]; rfl
  | resume who answers => exact noExit (resume_kill src.machine (facts.leaders tid) step).2
  | reply answers =>
    have noneAt : s.external.notifyingChild = none := facts.noNotification
    have cur : s.external.current = some tid := by simpa [ChildSink.selected,noneAt] using selected
    exact noExit (JointExitEvents.reply inv src cur off row step)
  | trigger | network | externalPipeEnd | reapExternal => cases selected

/-- X1 (joint history): while the task of the current record is present, no selected
edge of the record has published an exit. Only a notify stage or a parent-notification reply
publishes an exit, and in a selected edge it is the child's own exit, which retires the joint task;
an attempt forks its child once. (Strengthened from "no exit of `run.tid`": the unpaid stages need
the live solo prefix, `∀ e ∈ past, exitStatus? e.events = none`, and `exitStatus?` reads any exit.) -/
theorem exitNotInSteps {h j w i q run joint t} (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (found : j.external.task? run.tid = some t) :
    ∀ e ∈ run.steps, Ladder.exitStatus? e.events = none := by
  exact exitNotInStepsOf selectedPresentNoExit inv src rec cur found

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
