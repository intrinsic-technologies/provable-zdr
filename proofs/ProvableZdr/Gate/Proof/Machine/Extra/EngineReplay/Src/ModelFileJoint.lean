import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadWriterHistory
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MemoryInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedCpu
import ProvableZdr.Gate.Proof.Machine.Quiet.RunInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.TtySteps
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ModelFileAgree
import ProvableZdr.Gate.Contracts.Launch.ExecStateCheckpoint
import ProvableZdr.Gate.Proof.Machine.CallPolicyVsock

/-! # The joint half of the model file agreement

`JointModelFilesAt`: at every live engine site the joint run's model and tokenizer hold what
they hold in the solo launch state.

- The tokenizer is unchanged from boot on every reached state (`Files.exec_tokenizer`).
- The model holds the launch body at the child's exec, from the launch seed through the
  projection. From the exec to the current source PID 1 can only close, kill, sleep or wait while
  the child lives (`parentPendingCalls`), so no edge writes the model (`parentQuiet`), and every
  byte stays (`checkpoint_data_after`). The SourceFacts cursor bound gives its metadata row.
- A matched run edge and a joint-only network edge keep the tree and the file bytes.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra.ChildTrack Sub.ChildExec
open Sub.ChildExec.ImageParts Files LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Copy of `ReadWriterHistory.propertyAlong`. -/
private theorem propertyAlong' (holds : KernelState → Prop) {r t p start} {x : Edge} (hit : executed x t = true)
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

/-- Copy of `livePropertyAt`, whose edge step also receives the edge's file frame. -/
theorem liveFilePropertyAt (holds : KernelState → Prop) {h s w i q x tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (row : (monAt installed h).attempts[i]? = some q) (act : (monAt installed h).active = some i)
    (childAt : q.child = some tid) (mem : x ∈ attemptEdges (history h) q) (hit : executed x tid = true)
    (closed : holds x.after) (found : s.external.task? tid = some t)
    (preserve : ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
      Engine.step P s d = .next u es →
      (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
      OnlyModelFile (Edge.mk s d u es) →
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
        have only := (inv.edges y member).files
        obtain ⟨front,back,splitY⟩ := List.append_of_mem member
        have pos : h[front.length]? = some y := by rw [splitY]; simp
        obtain ⟨v,atY⟩ := inv.prefix front.length y pos
        have stepY := reached_edge_step inv.reached member
        obtain ⟨before,decision,after,events⟩ := y
        have atFront : Invariant installed front before v := by simpa [splitY] using atY
        have atSrc := Sub.Kept.src_prefix src splitY
        exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteImage
          ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.imageStepAt) atFront atSrc other stepY (noFork _ inside),
          preserve atFront atSrc other stepY (noFork _ inside) only⟩
      exact propertyAlong' holds hit closed walk frames later _ found

/-- Copy of the private `CallPolicy.pipeTarget`. -/
private theorem pipeTarget' {k : KernelData} {id f}
    (valid : (k.openFiles.openFiles.get? id).any (fun opened => opened.target.testPipe matches .is _) = true)
    (hit : k.openFiles.openFiles.get? id = some f) : ∃ p, f.target = .pipe p := by
  rw [hit] at valid
  simp only [Option.any_some] at valid
  cases kind : f.target <;> simp [kind, OpenTarget.testPipe] at valid ⊢

/-- Copy of `Files.ModelWrite.resume_target`, whose module reaches `HistoryInduction`. -/
private theorem resumeTarget {s u : KernelState} {ans es c f} (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 ans) = .next u es)
    (call : (Edge.mk s (.resume pid1 ans) u es).call = some c)
    (file : (Edge.mk s (.resume pid1 ans) u es).callFile c = some f) :
    (∃ p, f.target = .pipe p) ∨ ∃ sock, f.target = .socket sock := by
  obtain ⟨_, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl call
  obtain ⟨_, facts⟩ := mi.procs
  have gate := facts.waits pid1 task entry wait found phase
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
    (pid1, task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have valid : s.external.taskWaitValid wait = true := by
    simpa only [phase] using (Bool.and_eq_true_iff.mp row).2
  have retained : wait.references.head?.bind s.external.openFiles.openFiles.get? = some f := by
    simpa only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some] using file
  have finish {id} (held : s.external.openFiles.openFiles.get? id = some f)
      (hasPipe : (s.external.openFiles.openFiles.get? id).any
        (fun opened => opened.target.testPipe matches .is _) = true) :
      (∃ p, f.target = .pipe p) ∨ ∃ sock, f.target = .socket sock := .inl (pipeTarget' hasPipe held)
  cases wait <;> try contradiction
  all_goals first
    | exact finish retained valid
    | exact finish retained (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp valid).1).1).1
    | solve | cases retained
    | skip
  case socket w =>
    cases w <;> try contradiction
    rcases CallPolicy.vsockWrite mi step found phase file with sock | ⟨child,_⟩
    · exact .inr sock
    · exact (child rfl).elim

/-- Copy of `SeedModelProof.setupQuiet`: while the child still has a
task, a new parent call cannot open or write the model. A resumed write retains a pipe or socket
description. -/
private theorem parentQuiet {h e w tid child} (inv : Invariant installed h e.before w)
    (facts : SourceFacts h e.before) (other : tid ≠ pid1) (found : e.before.external.task? tid = some child)
    (only : OnlyModelFile e) (ran : Engine.step P e.before e.decision = .next e.after e.events) :
    UnchangedModel e := by
  rcases only.1 with quiet | ⟨c,call,parent,shape⟩
  · exact quiet
  · exfalso
    rcases Contracts.Attempt.call_cases call with ⟨a,reply,_⟩ | ⟨a,resume⟩
    · obtain ⟨ref,_,number,_⟩ := Contracts.Attempt.call_reply reply call
      have parentCalls {who} (eq : who = pid1) (p : KernelData.PendingSyscall e.before.external who) :
          (Engine.syscallNumber p.entry.context).toNat ∈ [3,62,230,61] := by
        subst who; exact parentPendingCalls inv facts other found p
      have nums := parentCalls parent ref
      rw [← number] at nums
      rcases shape with ⟨nr,_⟩ | ⟨nr,_⟩ <;> simp [nr] at nums
    · obtain ⟨s,d,u,es⟩ := e
      change d = .resume c.tid a at resume
      rw [parent] at resume
      subst d
      rcases shape with ⟨nr,_⟩ | ⟨_,f,file,target⟩
      · obtain ⟨_,task,entry,wait,row,phase,number,_⟩ := Contracts.Attempt.call_resume rfl call
        exact (facts.extra.stop.pid1_open_not_blocked row phase) (number ▸ nr)
      · rcases resumeTarget facts.machine ran call file with ⟨_,bad⟩ | ⟨_,bad⟩ <;>
          rw [target] at bad <;> cases bad

/-- The projection keeps the file tree and the backing store. -/
theorem projectStart_files {joint start : KernelState} {tid source sink}
    (project : projectStart joint tid source sink = some start) :
    start.external.fileSystem = joint.external.fileSystem ∧ start.external.backing = joint.external.backing := by
  unfold projectStart at project
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at project
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := project
  exact ⟨rfl,rfl⟩

/-- The model holds the launch body at the current source of the recorded incarnation. -/
theorem sourceModelData {h j w i q run joint b req weights loaded t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (found : j.external.task? run.tid = some t) :
    FileData j 7 (Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen)) := by
  obtain ⟨x,member,exec,atStart⟩ := recordedExecMember rec.projection rec.started
  have seed := launch.2.2
  rw [rec.started] at seed
  obtain ⟨start,project,_,files,_⟩ := seed
  have atJoint : FileData joint 7 (Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen)) := by
    obtain ⟨_,pages,_,_,_,_,_,_,_,_,_,_,_,_,_,contents,dense,read⟩ := files.regular 7 _ (.inl ⟨rfl,rfl⟩)
    obtain ⟨tree,backing⟩ := projectStart_files project
    rw [tree] at contents
    rw [backing] at read
    exact ⟨pages,contents,dense,read⟩
  apply liveFilePropertyAt (fun k => FileData k 7 (Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen)))
    inv src rec.attempt cur.1 rec.channels.1 member exec (atStart ▸ atJoint) found
  intro h before w d after es atFront atSrc other edge _ only _ _ child old
  exact checkpoint_data_after (parentQuiet (e := ⟨before,d,after,es⟩) atFront atSrc other child only edge) old

/-- The model and the tokenizer at the current source hold what the solo launch state holds. -/
theorem sourceModelFiles {h j w i q run joint b req weights loaded t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (found : j.external.task? run.tid = some t) (file : FileId)
    (which : file = soloPorts.model ∨ file = soloPorts.tokenizer) :
    ∃ bytes, RegularFileHolds loaded.external file bytes ∧ RegularFileHolds j.external file bytes := by
  rcases which with rfl | rfl
  · refine ⟨_,holdsOfFiles launch.2.1.files (.inl ⟨rfl,rfl⟩),?_⟩
    obtain ⟨pages,lookup,_,read⟩ := sourceModelData inv src rec cur launch found
    obtain ⟨md,row⟩ : ∃ md, j.external.fileSystem.metadata.get? 7 = some md := by
      cases miss : j.external.fileSystem.metadata.get? 7 with
      | some md => exact ⟨md,rfl⟩
      | none =>
        have bound := src.extra.modelCursor.refs.tree.contents 7 (Std.TreeMap.mem_keys.mpr
          (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some lookup)))
        rw [src.extra.modelCursor.absent miss] at bound
        exact (Nat.lt_irrefl _ bound).elim
    obtain ⟨reg,_⟩ := (Quiet.shape_of_invariant inv).model md row
    exact ⟨md,pages,row,reg,(src.machine.file7.metadata md row).tmpfs,lookup,read⟩
  · refine ⟨_,holdsOfFiles launch.2.1.files (.inr ⟨rfl,rfl⟩),?_⟩
    obtain ⟨md,pages,lookup,_,read⟩ := Files.exec_tokenizer inv.reached (fun e mem => (inv.edges e mem).files)
    exact ⟨_,pages,md,rfl,rfl,lookup,read⟩

/-- A recorded source with a live child holds the launch state's model and tokenizer. -/
theorem recordedModelFiles {run loaded j s t} (record : RecordedReplySource run loaded j s)
    (found : j.external.task? run.tid = some t) (file : FileId)
    (which : file = soloPorts.model ∨ file = soloPorts.tokenizer) :
    ∃ bytes, RegularFileHolds loaded.external file bytes ∧ RegularFileHolds j.external file bytes := by
  obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,rec,cur,launch,_,_⟩ := record
  exact sourceModelFiles inv src rec cur launch found file which

/-- The joint half of `ModelFilesAgreeAt` at every H0 origin. -/
theorem jointModelFiles {run loaded} : JointModelFilesAt run loaded := by
  intro j s jt st e site file which
  have found := site.joint.found
  cases site.origin with
  | source record => exact recordedModelFiles record found file which
  | afterRun record step _ =>
    have facts := record
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := facts
    obtain ⟨_,old,_⟩ := taskFrame_run src.machine step _ found
    obtain ⟨bytes,lh,jh⟩ := recordedModelFiles record old file which
    have frame := (Quiet.runFiles Quiet.Handlers.memoryInodes Quiet.cpuInodes step
      (Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames Quiet.Handlers.sealedFileRows inv src)
      src.machine.pid1.noKvm).1
    exact ⟨bytes,lh,holdsUnchanged frame.tree frame.bytes jh⟩
  | afterNetwork record step =>
    simp only [KernelData.task?,(network_child_tables step).1] at found
    obtain ⟨bytes,lh,jh⟩ := recordedModelFiles record found file which
    have frame := (Quiet.network_frame step).1.files
    exact ⟨bytes,lh,holdsUnchanged frame.tree frame.bytes jh⟩

/-- The model file agreement, from the launch and the solo prefix alone. -/
theorem modelFilesAgreeAt {b req weights run loaded}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf) :
    ModelFilesAgreeAt run loaded :=
  modelFilesAgree launch safe jointModelFiles

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
