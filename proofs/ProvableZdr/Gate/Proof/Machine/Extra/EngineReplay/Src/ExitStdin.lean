import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem recordExecResources {h j w i q run joint} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (rec : Recorded h i q run joint) :
    EngineAt joint run.tid ∧ descriptorFile? joint run.tid 0 = some (Llama2c.pipeFile run.source 0) ∧ run.source ≠ run.sink := by
  obtain ⟨⟨s,d,u,es⟩,pos,hit,eq⟩ := exec_of_projection rec.projection rec.started
  change u = joint at eq
  subst u
  cases d <;> try solve | simp [executed] at hit
  rename_i answers
  let n := projectionExecIndex (history h) q run.tid
  change h[n]? = some ⟨s,.reply answers,joint,es⟩ at pos
  obtain ⟨_,atExec⟩ := inv.prefix n _ pos
  obtain ⟨lt,get⟩ := List.getElem?_eq_some_iff.mp pos
  have split := (List.take_append_drop n h).symm
  rw [List.drop_eq_getElem_cons lt,get] at split
  have src0 := Sub.Pid1FdSources.src_at src split
  have step := Cleanup.reached_member_step inv.reached (List.mem_of_getElem? pos)
  obtain ⟨zero,_,_,_,_,_,p,_,birth,_,input,output,_⟩ := ChildTrack.stdio_at_projection
    inv.endpoint.monitor (fun k lt => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt))
    rec.attempt rec.projection rec.started pos atExec src0.machine src0.extra.childTrack hit step
  have other : run.tid ≠ pid1 := fun same => by
    have lo := birth.2.1
    rw [same] at lo
    exact Nat.lt_irrefl 1 lo
  have alive := zero
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at alive
  obtain ⟨t,found,_⟩ := alive
  have image := Sub.ExecIsolation.exec_outside_core atExec src0.machine step hit
    (fun call pending nr => execPathSrc call atExec src0 src0.machine other pending nr) t found
  exact ⟨⟨other,image⟩,zero,input ▸ output ▸ birth.2.2.2.2.2.2.1⟩

theorem recordExecStdin {h j w i q run joint} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (rec : Recorded h i q run joint) :
    descriptorFile? joint run.tid 0 = some (Llama2c.pipeFile run.source 0) ∧ run.source ≠ run.sink :=
  (recordExecResources inv src rec).2

/-- Both accepted cleanup transitions retain stdin, the executable, and the retained wait. -/
theorem cleanupKeepsExitResources {h s w tid t work answers u es r}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) (stage : work.stage = .cleanup)
    (raw : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    descriptorFile? u tid 0 = descriptorFile? s tid 0 ∧ childExecutable u tid = childExecutable s tid ∧
      ∃ t' work', u.external.task? tid = some t' ∧ t'.phase = .exiting work' ∧ work'.wait = work.wait := by
  obtain ⟨next,keep,_,_,ran⟩ := KernelStop.cleanup_outcome (answers := answers) inv src.extra.stop
    src.machine selected found phase stage
  simp only [Syscalls.runOutcome,ran] at raw
  cases answers <;> cases raw
  have ext := KernelFrame.completed_exit rfl done_
  let k := {s.external.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none}
  have ext' : u.external = k := ext
  have row : k.task? tid = some {t with phase := .exiting next} := by
    change (s.external.modifyTask tid _).task? tid = _
    simp [task?_modifyTask,found]
  refine ⟨?_,?_,_,next,ext' ▸ row,rfl,keep⟩
  · simp only [descriptorFile?,ext',row,found,Option.bind_some,Option.bind_eq_bind]; rfl
  · simp only [childExecutable,ext',row,found,Option.bind_some]; rfl

/-- Staging the sole thread's group exit changes its phase but retains the
descriptor table and executable, including at the first exiting edge. -/
theorem groupExitKeepsStdin {s u : KernelState} {tid t proc status}
    (leaders : Procs.TaskLeaders s.external) (found : s.external.task? tid = some t)
    (fresh : t.exitWork = none)
    (stage : u.external = VM.startGroupExitMembers s.external t.process proc status
      (s.external.threadsInOrder t.process)) :
    descriptorFile? u tid 0 = descriptorFile? s tid 0 ∧ childExecutable u tid = childExecutable s tid := by
  let k := s.external
  let filtered := {k with pendingExecs := k.pendingExecs.filter fun id _ => !(k.task? id).any (fun (v : Task) => v.process == t.process)}
  let val := proc.groupExit.getD status
  let marked := filtered.modifyProcess t.process (fun g => {g with groupExit := some val})
  have members := Procs.ExitGroupCall.members leaders found
  have noWake := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := marked) (task := t) (t := tid) (member := t) (show marked.threadsInOrder t.process = _ from members)
    (~~~t.blockedSignals)
  rw [members] at stage
  change u.external = {Syscalls.Exit.beginThread marked tid t val false with current := none} at stage
  let store := match t.phase with | .starting _ addr => some addr | _ => none
  let work : Task.ExitWork := ⟨val,.cleanup,store,t.heldWait,false⟩
  let update := fun task : Task => Rseq.clear {task with phase := .exiting work,pendingSignals := []}
  let mid := marked.modifyTask tid update
  have row : mid.task? tid = some (update t) := by
    have atMarked : marked.task? tid = some t := found
    simp [mid,task?_modifyTask,atMarked]
  unfold Syscalls.Exit.beginThread at stage
  simp only [Id.run,fresh,Option.isSome_none,Bool.false_eq_true,ite_false,noWake] at stage
  change u.external = { (if !mid.onlyLiveThread tid t.process then mid else mid.modifyProcess t.process
    (fun g => {g with groupExit := g.groupExit <|> some val})) with current := none} at stage
  split at stage
  all_goals
    have now : u.external.task? tid = some (update t) := stage ▸ row
    constructor
    · simp only [descriptorFile?,now,found,Option.bind_some,Option.bind_eq_bind]; rw [stage]; rfl
    · simp only [childExecutable,now,found,Option.bind_some]; rw [stage]; rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
