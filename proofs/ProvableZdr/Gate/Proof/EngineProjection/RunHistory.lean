import ProvableZdr.Gate.Proof.EngineProjection.MatchedReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection Extra.ChildTrack
open Extra Extra.EngineReplay

/-- The current incarnation occupies the suffix of its active attempt after the fork.
Earlier edges cannot execute this child, and every subsequent edge has its image frame. -/
theorem framedAttemptTailWith (F : Edge → Tid → Prop)
    (frame : ∀ {h s w d u es tid}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 → outstandingChild h = some tid →
      Engine.step P s d = .next u es →
      (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
      F ⟨s,d,u,es⟩ tid) {h s w i q tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (notEmpty : attemptEdges (history h) q ≠ [])
    (found : s.external.task? tid = some t) :
    ∃ earlier tail p start ph, attemptEdges (history h) q = earlier ++ tail ∧
      (∀ e ∈ earlier, executed e tid = false) ∧ (∀ e ∈ tail, F e tid) ∧
      Walk rules tid p start tail ph s := by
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
  refine ⟨prior ++ [f],tail,p,f.after,ph,by simpa using window,?_,?_,walk⟩
  · intro x inside
    rcases List.mem_append.mp inside with early | last
    · have split : h = h.take (q.beginAt+1) ++ prior ++ (f :: tail) := by
        rw [List.append_assoc, ← window, whole]
      rw [split] at inv
      exact MarkerHistory.before_fork inv other empty priorForks x early
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨selected,_,_⟩ := pendingSyscall_lookup forkCall
      cases hit : executed x tid with
      | false => rfl
      | true => exact (other (Option.some.inj (((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage ProvableZdr.Gate.Proof.Extra.EngineReplay.current_of_executed') hit).symm.trans selected))).elim
  ·
    intro y inside
    have member : y ∈ h := by rw [cut]; simp [inside]
    obtain ⟨left,right,tailY⟩ := List.append_of_mem inside
    let front := (pre ++ [f]) ++ left
    have splitY : h = front ++ y :: right := by simp [front,cut,tailY]
    have pos : h[front.length]? = some y := by rw [splitY]; simp
    obtain ⟨v,atY⟩ := inv.prefix front.length y pos
    have takeFront : h.take front.length = front := by rw [splitY]; simp
    rw [takeFront] at atY
    have live := alive left.length (by simp [tailY])
    have index : outstandingChild front = some tid := by simpa [front,tailY] using live
    have stepY := reached_edge_step inv.reached member
    obtain ⟨before,decision,after,events⟩ := y
    exact frame atY (src.earlier splitY) other index stepY (noFork _ inside)

theorem framedAttemptTail (frame : ImageFrame) {h s w i q tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (notEmpty : attemptEdges (history h) q ≠ [])
    (found : s.external.task? tid = some t) :
    ∃ earlier tail p start ph, attemptEdges (history h) q = earlier ++ tail ∧
      (∀ e ∈ earlier, executed e tid = false) ∧ (∀ e ∈ tail, ImageStep e tid) ∧
      Walk rules tid p start tail ph s :=
  framedAttemptTailWith ImageStep (fun old src off _ => frame old src.machine off) inv src row act childAt notEmpty found

/-- The live prefix used for stop reflection also supplies the decisions, boot, and
unfinished replay required by the release observer. -/
theorem stopAtMatched {h j tid task d result} (held : EngineReplay h j) (reach : Reached installed h j)
    (child : tid ≠ pid1) (engine : childExecutable j tid = some 4)
    (taskAt : j.external.task? tid = some task) (live : task.exitWork = none)
    (alive : Unkilled j tid) (actor : (Edge.mk j d j []).actor = some tid)
    (reflection : ∀ {i q run joint b req weights loaded past solo}, run.tid = tid →
      Recorded h i q run joint → Current h i q run.tid → Origin h j b →
      runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past solo →
      (∀ e ∈ past, Ladder.exitStatus? e.events = none) → NextSource run past j solo →
      Engine.step P solo d = result) : StopReplay h j d result := by
  obtain ⟨i,q,run,joint,b,req,weights,loaded,rfl,rec,current,origin,launch⟩ :=
    held.locateCurrent child taskAt live engine alive
  obtain ⟨past,solo,prefixWalk,source⟩ := held.walk rec origin launch
  have now := source current
  have noExit := now.live task taskAt live
  have endAt := live_prefix_ending prefixWalk.history.admitted noExit []
  have state := (extend_solo_prefix prefixWalk.history.admitted noExit []).1
  simp only [List.append_nil,Ladder.trace] at endAt state
  refine ⟨b,_,i,q,run,req,weights,loaded,solo,past.map Edge.decision,origin.1,origin.2,
    ⟨h.map Edge.decision,?_⟩,rec.attempt,rec.projection,actor,launch,?_,state,endAt,reflection rfl rec current origin launch prefixWalk noExit now⟩
  · simpa [trace] using (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Stop ProvableZdr.Gate.Proof.Extra.EngineReplay.traceSuffix) reach []
  · exact (prefixWalk.finish true (by intro eq; contradiction)).1

/-- Reflect every engine run gap at its live archived endpoint. Retried traps
need the solo process row and the reached checkpoint's filesystem extent. -/
theorem runGapReplayAtMatched {h j i tid gap} (mi : MachineInv j) (held : EngineReplay h j)
    (reach : Reached installed h j) (safe : Llama2c.PrefixConfined engineElf)
    (selected : j.external.current = some tid) (image : EngineAt j tid)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent)
    (archiveEnd : ∀ {idx q run joint b req weights loaded}, run.tid = tid →
      Recorded h idx q run joint → Current h idx q run.tid → Origin h j b →
      runqLaunch gateElf b req weights run loaded →
      fileEndFacts j.external 7 = (false,some weights.toList.length))
    (soloProcess : ∀ {idx q b req weights run joint loaded past solo task}, run.tid = tid →
      Recorded h idx q run joint → Current h idx q run.tid → j.external.task? run.tid = some task →
      runqLaunch gateElf b req weights run loaded →
      Llama2c.PrefixSafe loaded run.tid soloPorts → ProjectionPrefix run joint loaded run.steps past solo →
      (∀ e ∈ past, Ladder.exitStatus? e.events = none) →
      ∀ sr : KernelData.UserExecution solo.external run.tid, ∃ p, solo.external.process? sr.task.process = some p)
    (stopped : Engine.step P j (.run i) = .gap gap) : StopReplay h j (.run i) (.gap gap) := by
  obtain ⟨jr,trap,mid,ref,_,ran,_,route⟩ := stoppedRunRoute mi held safe selected image retry stopped
  have row := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := by
    have active := jr.user
    change jr.task.phase.isUser = true at active
    cases ph : jr.task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at active
  have live : jr.task.exitWork = none := by simp only [Task.exitWork,user]
  apply stopAtMatched (d := .run i) (result := .gap gap) (task := jr.task) held reach image.1 image.2 row live
    (held.unkilled (t := jr.task) image.1 row live image.2 (by simp [user])) selected
  intro idx q run joint b req weights loaded past solo who record current origin launch pre noExit source
  subst tid
  have endAt := archiveEnd rfl record current origin launch
  have soloSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have admitted := pre.history.admitted
  have process := soloProcess rfl record current row launch soloSafe pre noExit
  have eq := (extend_solo_prefix admitted noExit []).1
  simp only [List.append_nil,Ladder.trace] at eq
  apply reflectRoute source jr retry ran ref route process
  · intro sr
    apply CheckpointRegions.ofPrefix soloSafe (ds := past.map Edge.decision) (t := sr.task)
    · rw [eq]; exact TaskAt.lookup sr.toTaskAt
    · rw [eq]; exact (Option.some_get sr.spacePresent).symm
  · have standalone := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Stop ProvableZdr.Gate.Proof.Extra.EngineReplay.prefixCheckpoint) launch.2.1 soloSafe admitted noExit
    have length := congrArg List.length launch.1
    exact endAt.trans (by rw [length]; exact standalone.symm)

private theorem walkBefore {r tid p start all ph s before e after}
    (walk : Walk r tid p start all ph s) (cut : all = before ++ e :: after) :
    ∃ stage, Walk r tid p start before stage e.before := by
  induction walk generalizing after with
  | born _ => simp at cut
  | @step tail a b last earlier _ _ _ ih =>
    rcases List.eq_nil_or_concat after with rfl | ⟨rest,z,rfl⟩
    · obtain ⟨rfl,eq⟩ := List.append_inj' cut rfl
      cases eq
      exact ⟨_,earlier⟩
    · have eq : tail ++ [last] = (before ++ e :: rest) ++ [z] := by simpa [List.append_assoc] using cut
      exact ih (List.append_inj' eq rfl).1

/-- A pending reply in a current record's selected history belongs to this actual
incarnation after exec. Its joint operand policy comes from the archived machine invariant. -/
theorem recordedEntryArgsWith {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (found : j.external.task? run.tid = some t)
    (frame : ∀ {g x v d y es id}, Invariant installed g x v → SourceFacts g x →
      id ≠ pid1 → outstandingChild g = some id → Engine.step P x d = .next y es →
      (∀ c n, (Edge.mk x d y es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
      (Outside x id ∨ (executed ⟨x,d,y,es⟩ id = true ∧ y = joint ∧ id = run.tid)) → Outside y id)
    {edge} (inside : edge ∈ run.steps) (ref : KernelData.PendingSyscall edge.before.external run.tid) :
    Llama2c.argsOk (Engine.syscallNumber ref.entry.context).toNat (Engine.syscallArguments ref.entry.context) = true := by
  obtain ⟨child,input,output⟩ := rec.channels
  obtain ⟨x,mem,hit⟩ := exec_mem_of_projection rec.projection rec.started
  obtain ⟨earlier,tail,p,start,ph,window,off,frames,walk⟩ :=
    framedAttemptTailWith
      (fun e id => (Outside e.before id ∨ (executed e id = true ∧ e.after = joint ∧ id = run.tid)) → Outside e.after id)
      (fun old facts off active step nf => frame old facts off active step nf) inv src rec.attempt cur.1 child (fun empty => by simp [empty] at mem) found
  have proj := rec.projection
  unfold childProjection at proj
  have earlierOff : ∀ e ∈ earlier, (!executed e run.tid) = true := fun e m => by simp [off e m]
  simp only [child,input,output,Option.bind_eq_bind,Option.bind_some,cur.2.2,Option.getD_none] at proj
  simp only [window,List.dropWhile_append_of_pos earlierOff] at proj
  cases drop : tail.dropWhile (fun e => !executed e run.tid) with
  | nil => simp [drop,guard] at proj; cases proj
  | cons exec rest =>
    rw [drop] at proj
    simp only [Option.pure_def,Option.some.injEq] at proj
    have steps := congrArg ChildRun.steps proj
    change rest.filter (ChildSink.selected run.tid) = run.steps at steps
    have member := (List.mem_filter.mp (steps ▸ inside)).1
    obtain ⟨before,after,split⟩ := List.append_of_mem member
    let prior := tail.takeWhile (fun e => !executed e run.tid)
    have all : tail = prior ++ exec :: rest := by
      simpa only [prior,← drop] using (List.takeWhile_append_dropWhile (p := fun e => !executed e run.tid) (l := tail)).symm
    have execHit := List.head?_dropWhile_not (fun e => !executed e run.tid) tail
    rw [drop] at execHit
    have did : executed exec run.tid = true := by simpa using execHit
    have cut : tail = ((prior ++ [exec]) ++ before) ++ edge :: after := by rw [all,split]; simp
    obtain ⟨_,first⟩ := walkBefore walk cut
    have eqJoint : exec.after = joint := Option.some.inj ((congrArg ChildRun.jointStart proj).trans rec.started)
    have follow {xs ph y} (w : Walk rules run.tid p start xs ph y)
        (within : ∀ e ∈ xs, e ∈ tail) (hit : exec ∈ xs) : Outside y run.tid := by
      induction w with
      | born => cases hit
      | @step previous _ _ e _ _ _ _ ih =>
        apply frames e (within _ (by simp))
        rcases List.mem_append.mp hit with earlier | last
        · exact .inl (ih (fun z m => within z (List.mem_append_left _ m)) earlier)
        · cases List.mem_singleton.mp last
          exact .inr ⟨did,eqJoint,rfl⟩
    have out := follow first (fun e m => cut ▸ List.mem_append_left _ m) (by simp)
    obtain ⟨_,row,phase⟩ := pendingSyscall_lookup ref
    rcases out _ row with image | ⟨_,exiting⟩
    · have inTail : edge ∈ tail := by rw [cut]; simp
      have inWindow : edge ∈ attemptEdges (history h) q := window ▸ List.mem_append_right _ inTail
      have inH : edge ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop inWindow)
      have machine := sourceMachines src edge inH
      have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid child).1
      have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt lo) (congrArg Tid.val eq)
      exact (machine.childCalls.engine.pending _ other ref image).1.args
    · rw [phase] at exiting
      cases exiting

/-- A pending reply in a current record's selected history belongs to this actual
incarnation after exec. Its joint operand policy comes from the archived machine invariant. -/
theorem recordedEntryArgs (frame : ImageFrame) {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (found : j.external.task? run.tid = some t)
    {edge} (inside : edge ∈ run.steps) (ref : KernelData.PendingSyscall edge.before.external run.tid) :
    Llama2c.argsOk (Engine.syscallNumber ref.entry.context).toNat (Engine.syscallArguments ref.entry.context) = true :=
  recordedEntryArgsWith inv src rec cur found (fun old facts off _ step nf evidence =>
    (frame old facts.machine off step nf).outside (evidence.imp_right And.left)) inside ref

/-- The current replay retains a single standalone task and its process: each earlier
pending reply takes its operand census from the matching historical joint state. -/
theorem recordedSoloOwners (frame : ImageFrame) {h j w i q run joint t b req weights loaded past s}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : j.external.task? run.tid = some t)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloOwners run.tid s.external :=
  soloOwnersOfMatched launch safe pre live (fun _ m _ _ ref => recordedEntryArgs frame inv src rec cur found m ref)

/-- Reflect the stopped instruction using the process row of this matched history. -/
theorem runGapReplayFromRecord (frame : ImageFrame) {h j w i tid gap}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (safe : Llama2c.PrefixConfined engineElf)
    (selected : j.external.current = some tid) (image : EngineAt j tid)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent)
    (archiveEnd : ∀ {idx q run joint b req weights loaded}, run.tid = tid →
      Recorded h idx q run joint → Current h idx q run.tid → Origin h j b →
      runqLaunch gateElf b req weights run loaded →
      fileEndFacts j.external 7 = (false,some weights.toList.length))
    (stopped : Engine.step P j (.run i) = .gap gap) : StopReplay h j (.run i) (.gap gap) :=
  runGapReplayAtMatched src.machine src.extra.replay inv.reached safe selected image retry archiveEnd
    (fun _ rec cur found launch soloSafe pre live =>
      (recordedSoloOwners frame inv src rec cur found launch soloSafe pre live).user) stopped

end ProvableZdr.Gate.Proof.EngineProjectionCases
