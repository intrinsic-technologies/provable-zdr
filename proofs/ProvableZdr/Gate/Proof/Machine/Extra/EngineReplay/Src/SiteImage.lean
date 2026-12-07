import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser Extra.ChildTrack Sub.ChildExec Sub.ChildExec.ImageParts

/-- Image preservation at a single archived source, including the exec that first installs inode 4. -/
private theorem imageStepAt {h s w tid d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (step : Engine.step P s d = .next u es)
    (noFork : ∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some n → False) : ImageStep ⟨s,d,u,es⟩ tid := by
  have mi := src.machine
  cases d with
  | network id event => exact imageStep_network step
  | trigger id answers => exact (trigger_rejected mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (reap_rejected mi step).elim
  | schedule t =>
    exact imageStep_of_parts (fun _ => taskFrame_schedule mi step)
      (fun _ => ExitFrames.exitFrame inv mi other step)
      (fun hit => by rw [executed_nonreply (fun _ eq => by cases eq)] at hit; cases hit)
  | run i =>
    exact imageStep_of_parts (fun _ => taskFrame_run mi step)
      (fun _ => ExitFrames.exitFrame inv mi other step)
      (fun hit => by rw [executed_nonreply (fun _ eq => by cases eq)] at hit; cases hit)
  | resume r answers =>
    exact imageStep_of_parts (fun _ => taskFrame_resume mi step)
      (fun _ => ExitFrames.exitFrame inv mi other step)
      (fun hit => by rw [executed_nonreply (fun _ eq => by cases eq)] at hit; cases hit)
  | reply answers =>
    exact imageStep_of_parts (ReplyFrames.replyTaskFrame_closed inv mi other step noFork)
      (fun _ => ExitFrames.exitFrame inv mi other step) (by
        intro hit task after
        exact .inl (Sub.ExecIsolation.exec_outside_core inv mi step hit
          (fun call pending nr => execPathSrc call inv src mi other pending nr) task after))

/-- Restrict the invariant and its stored source facts to each edge from the fork to this site. -/
private theorem windowImageAt {h s w i q x tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (mem : x ∈ attemptEdges (history h) q) (hit : executed x tid = true)
    (found : s.external.task? tid = some t) (live : t.exitWork = none) :
    childExecutable s tid = some 4 := by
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
  obtain ⟨prior,preAt,window⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage ProvableZdr.Gate.Proof.Extra.EngineReplay.fork_after_start') (whole.trans cut) empty alive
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
      exact (other (Option.some.inj (((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage ProvableZdr.Gate.Proof.Extra.EngineReplay.current_of_executed') hit).symm.trans selected))).elim
    · have frames : ∀ y ∈ tail, ImageStep y tid := by
        intro y inside
        have member : y ∈ h := by rw [cut]; simp [inside]
        obtain ⟨front,back,splitY⟩ := List.append_of_mem member
        have pos : h[front.length]? = some y := by rw [splitY]; simp
        obtain ⟨v,atY⟩ := inv.prefix front.length y pos
        have stepY := reached_edge_step inv.reached member
        obtain ⟨before,decision,after,events⟩ := y
        have atFront : Invariant installed front before v := by simpa [splitY] using atY
        exact imageStepAt atFront (Sub.Kept.src_prefix src splitY) other stepY (noFork _ inside)
      rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage ProvableZdr.Gate.Proof.Extra.EngineReplay.outside_along') hit walk frames later _ found with image | ⟨work,exiting⟩
      · exact image
      · simp [Task.exitWork,exiting] at live

/-- The child of a current record that has not begun exit has the engine image. -/
theorem currentImageAtSource {h s w i q run joint t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : s.external.task? run.tid = some t) (live : t.exitWork = none) :
    childExecutable s run.tid = some 4 := by
  obtain ⟨x,mem,hit⟩ := exec_mem_of_projection rec.projection rec.started
  exact windowImageAt inv src rec.attempt cur.1 rec.channels.1 mem hit found live

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
