import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadWriterFrame
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteImage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Sites

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser Extra.ChildTrack Sub.ChildExec Sub.ChildExec.ImageParts

theorem recordedExecMember {tr q run joint} (projected : childProjection tr q = some run)
    (start : run.jointStart = some joint) : ∃ exec ∈ attemptEdges tr q, executed exec run.tid = true ∧ exec.after = joint := by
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
    refine ⟨exec, ?_, did,Option.some.inj start⟩
    cases bounded : deadlinePrefix tid es with
    | none => simpa only [cut,bounded,Option.getD_none] using inCut
    | some p =>
      have inP : exec ∈ p := by simpa only [cut,bounded,Option.getD_some] using inCut
      rw [(deadlinePrefix_cut bounded).1] at inP
      exact List.mem_of_mem_take inP


private theorem propertyAlong (holds : KernelState → Prop) {r t p start} {x : Edge} (hit : executed x t = true)
    (closed : holds x.after) :
    ∀ {tail ph s}, Walk r t p start tail ph s →
      (∀ y ∈ tail, ImageStep y t ∧ (Outside y.before t → ∀ task, y.before.external.task? t = some task →
        holds y.before → holds y.after)) →
      x ∈ tail → ∀ task, s.external.task? t = some task → holds s := by
  intro tail ph s walk
  induction walk with
  | born _ => intro _ mem; simp at mem
  | @step tail a b e prev _ _ _ ih =>
    intro frames mem task found
    rcases List.mem_append.mp mem with old | last
    · have first := fun y (inside : y ∈ tail) => frames y (List.mem_append_left _ inside)
      have frame := frames e (by simp)
      cases lookup : e.before.external.task? t with
      | none => rw [frame.1.absent lookup] at found; contradiction
      | some before =>
        have engine := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
          ProvableZdr.Gate.Proof.Extra.EngineReplay.outside_along') hit prev (fun y h => (first y h).1) old
        exact frame.2 engine before lookup (ih first old before lookup)
    · obtain rfl := List.mem_singleton.mp last
      exact closed

theorem livePropertyAt (holds : KernelState → Prop) {h s w i q x tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (mem : x ∈ attemptEdges (history h) q) (hit : executed x tid = true)
    (closed : holds x.after) (found : s.external.task? tid = some t)
    (preserve : ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
      Engine.step P s d = .next u es →
      (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
      Outside s tid → ∀ task, s.external.task? tid = some task → holds s → holds u) :
    holds s := by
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
    · have frames : ∀ y ∈ tail, ImageStep y tid ∧
          (Outside y.before tid → ∀ t, y.before.external.task? tid = some t →
           holds y.before → holds y.after) := by
        intro y inside
        have member : y ∈ h := by rw [cut]; simp [inside]
        obtain ⟨front,back,splitY⟩ := List.append_of_mem member
        have pos : h[front.length]? = some y := by rw [splitY]; simp
        obtain ⟨v,atY⟩ := inv.prefix front.length y pos
        have stepY := reached_edge_step inv.reached member
        obtain ⟨before,decision,after,events⟩ := y
        have atFront : Invariant installed front before v := by simpa [splitY] using atY
        have atSrc := Sub.Kept.src_prefix src splitY
        exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteImage
          ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.imageStepAt) atFront atSrc other stepY (noFork _ inside),
          preserve atFront atSrc other stepY (noFork _ inside)⟩
      exact propertyAlong holds hit closed walk frames later _ found

/-- The launch seed and every archived edge through the current task's incarnation
keep the engine's input pipe free of writers. -/
theorem sourceStdinClosed {h j w i q run joint b req weights loaded t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (found : j.external.task? run.tid = some t) : j.external.pipeHasWriter run.source = false := by
  obtain ⟨x,member,exec,atStart⟩ := recordedExecMember rec.projection rec.started
  have seed := launch.2.2
  rw [rec.started] at seed
  obtain ⟨_,_,_,_,_,_,_,closed,_⟩ := seed
  apply livePropertyAt (fun k => k.external.pipeHasWriter run.source = false) inv src rec.attempt cur.1 rec.channels.1 member exec (atStart ▸ closed) found
  intro h before w d after es atFront atSrc other edge _ engine task old
  exact readWriterStep atSrc.machine other old engine (parentPendingCalls atFront atSrc other old) edge

/-- The H0 site can be the archived source itself, a matched run, or a joint-only network edge. -/
theorem recordedStdinClosed {run loaded j s jt st entry}
    (site : ChildSyscallSiteSrc run loaded j s jt st entry) :
    j.external.pipeHasWriter run.source = false ∧ s.external.pipeHasWriter soloPorts.source = false := by
  suffices left : j.external.pipeHasWriter run.source = false from ⟨left,site.inputWriter.symm.trans left⟩
  have found := site.joint.found
  cases site.origin with
  | source record =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,rec,cur,launch,_,_⟩ := record
    exact sourceStdinClosed inv src rec cur launch found
  | afterRun record step _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,rec,cur,launch,_,_⟩ := record
    obtain ⟨_,old,_⟩ := taskFrame_run src.machine step _ found
    have closed := sourceStdinClosed inv src rec cur launch old
    have tables := (Quiet.runEdits_tables (KernelFrame.run_edits src.machine step)).2
    simpa only [KernelData.pipeHasWriter,tables] using closed
  | afterNetwork record step =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,rec,cur,launch,_,_⟩ := record
    simp only [KernelData.task?,(network_child_tables step).1] at found
    have closed := sourceStdinClosed inv src rec cur launch found
    cases next : j.external.pipeHasWriter run.source with
    | false => rfl
    | true =>
      obtain ⟨id,f,slot,kind,mode⟩ := ExecPipes.openFile_of_writer next
      obtain ⟨old,prior,same⟩ := (Pid1View.network step).back id f slot
      cases same.eq_of_after (fun _ bad => by rw [kind] at bad; cases bad)
      exact Bool.noConfusion (closed.symm.trans (ExecPipes.writer_of_openFile prior kind mode))

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
