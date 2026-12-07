import ProvableZdr.Gate.Contracts.Launch.Projection
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Observer
import ProvableZdr.Gate.Proof.EngineProjection.RunHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude Extra.EngineReplay
open Extra.ChildTrack

/-- A child's numbered descriptor resolves to an open description of this pipe. -/
def WriterRow (s : KernelState) (tid : Tid) (n : Nat) (p : PipeId) : Prop :=
  ∃ f, descriptorFile? s tid n = some f ∧ f.target = .pipe p

/-- Transport of an existing output descriptor between live states of the same
engine. The exec checkpoint supplies the initial writer row. -/
def WriterStep : Prop :=
  ∀ {h s w d u es tid n p t v}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es → EngineAt s tid → EngineAt u tid →
    s.external.task? tid = some t → t.exitWork = none →
    u.external.task? tid = some v → v.exitWork = none →
    n ∈ [1,2] → WriterRow s tid n p → WriterRow u tid n p

/-- The actual exec checkpoint gives both output descriptors the same open description
and identifies its pipe with the one recorded in the active attempt. -/
theorem startOutputs {h i q run joint b req weights loaded}
    (record : Recorded h i q run joint) (launch : runqLaunch gateElf b req weights run loaded) :
    q.pipes[1]? = some run.sink ∧
    ∀ n ∈ [1,2], descriptorFile? joint run.tid n = some (Llama2c.pipeFile run.sink 1) := by
  have atStart := launch.2.2
  rw [record.started] at atStart
  obtain ⟨start,proj,_,_,⟨task,table,r,w,found,files,rows,_⟩,_,out,_⟩ := atStart
  have slot (n : Nat) (hn : n ∈ [1,2]) : table.descriptors.get? n = some ⟨w,false⟩ := by
    apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
    rw [rows]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl <;> simp
  refine ⟨record.channels.2.2,?_⟩
  intro n hn
  rw [← project_exec_fd proj n]
  calc
    descriptorFile? start run.tid n = descriptorFile? start run.tid 1 := by
      simp only [descriptorFile?,found,files,Option.bind_some,Option.bind_eq_bind,slot n hn,slot 1 (by simp)]
    _ = _ := out

/-- Follow the exact fork incarnation. After exit no edge can produce another
live task of this incarnation, even when Linux subsequently reuses its TID. -/
private theorem writerAlong {r tid p start tail ph s x n sink}
    (frame : WriterStep) (other : tid ≠ pid1) (small : n ∈ [1,2])
    (hit : executed x tid = true) (seed : WriterRow x.after tid n sink)
    (walk : Walk r tid p start tail ph s)
    (sources : ∀ e ∈ tail, ∃ h w, Invariant installed h e.before w)
    (frames : ∀ e ∈ tail, ImageStep e tid) (inside : x ∈ tail)
    {task} (found : s.external.task? tid = some task) (live : task.exitWork = none) :
    WriterRow s tid n sink := by
  induction walk generalizing task with
  | born _ => cases inside
  | @step tail a b e before actual _ _ ih =>
    rcases List.mem_append.mp inside with earlier | last
    · obtain ⟨h,w,atE⟩ := sources e (by simp)
      have shape := frames e (by simp)
      have priorFrames : ∀ z ∈ tail, ImageStep z tid :=
        fun z m => frames z (List.mem_append_left _ m)
      have beforeOutside := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
        ProvableZdr.Gate.Proof.Extra.EngineReplay.outside_along') hit before priorFrames earlier
      have afterOutside := shape.outside (.inl beforeOutside)
      have afterImage : EngineAt e.after tid := ⟨other, (afterOutside _ found).resolve_right (by
        rintro ⟨_,bad⟩; simp [Task.exitWork,bad] at live)⟩
      cases prior : e.before.external.task? tid with
      | none => rw [shape.absent prior] at found; contradiction
      | some old =>
        have alive : old.exitWork = none := by
          cases ow : old.exitWork with
          | none => rfl
          | some work =>
            have kept := Sub.ChildExec.ExitFrames.exitFrame atE atE.sourceFacts.machine other actual
            obtain ⟨_,ex⟩ := kept _ _ prior (Sub.ChildExec.ExitFrames.exiting_of_exitWork ow) _ found
            simp [Task.exitWork,ex] at live
        have beforeImage : EngineAt e.before tid := ⟨other, (beforeOutside _ prior).resolve_right (by
          rintro ⟨_,bad⟩; simp [Task.exitWork,bad] at alive)⟩
        exact frame atE atE.sourceFacts actual beforeImage afterImage prior alive found live small
          (ih (fun z m => sources z (List.mem_append_left _ m)) priorFrames earlier prior alive)
    · exact (List.mem_singleton.mp last) ▸ seed

/-- On a live recorded child, carry its actual exec-time writer along its attempt. -/
theorem currentWriter {h j w i q run joint t b req weights loaded n}
    (frame : WriterStep) (inv : Invariant installed h j w)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (found : j.external.task? run.tid = some t) (live : t.exitWork = none)
    (launch : runqLaunch gateElf b req weights run loaded) (small : n ∈ [1,2]) :
    WriterRow j run.tid n run.sink := by
  obtain ⟨child,input,output⟩ := rec.channels
  obtain ⟨x,mem,_⟩ := exec_mem_of_projection rec.projection rec.started
  obtain ⟨earlier,tail,p,start,ph,window,off,frames,walk⟩ :=
    framedAttemptTail Sub.ChildExec.imageStepFrame inv inv.sourceFacts rec.attempt cur.1 child
      (fun empty => by simp [empty] at mem) found
  have proj := rec.projection
  unfold childProjection at proj
  have earlyOff : ∀ e ∈ earlier, (!executed e run.tid) = true := fun e m => by simp [off e m]
  simp only [child,input,output,Option.bind_eq_bind,Option.bind_some,cur.2.2,Option.getD_none] at proj
  simp only [window,List.dropWhile_append_of_pos earlyOff] at proj
  cases cut : tail.dropWhile (fun e => !executed e run.tid) with
  | nil => simp [cut,guard] at proj; cases proj
  | cons exec rest =>
    rw [cut] at proj
    simp only [Option.pure_def,Option.some.injEq] at proj
    have eq : exec.after = joint := Option.some.inj ((congrArg ChildRun.jointStart proj).trans rec.started)
    have first := List.head?_dropWhile_not (fun e => !executed e run.tid) tail
    rw [cut] at first
    have did : executed exec run.tid = true := by simpa using first
    have member : exec ∈ tail := (List.dropWhile_sublist _).subset (cut ▸ List.mem_cons_self)
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid child).1
    have seed : WriterRow exec.after run.tid n run.sink :=
      ⟨_,eq ▸ (startOutputs rec launch).2 n small,rfl⟩
    apply writerAlong frame (fun same => (Nat.ne_of_gt lo) (congrArg Tid.val same)) small did seed walk ?_ frames member found live
    intro e inside
    have win : e ∈ attemptEdges (history h) q := window ▸ List.mem_append_right _ inside
    have inH : e ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop win)
    obtain ⟨pre,post,split⟩ := List.append_of_mem inH
    obtain ⟨v,snapshot⟩ := inv.prefix pre.length e (by rw [split]; simp)
    exact ⟨_,v,snapshot⟩

/-- The row read by the release monitor on an actual pending engine reply. -/
theorem outputPipeOfStep {h s w i q tid} (frame : WriterStep) (inv : Invariant installed h s w)
    (active : (monAt installed h).active = some i) (attempt : (monAt installed h).attempts[i]? = some q)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (n) (out : n ∈ [1,2]) (f p) (fd : descriptorFile? s tid n = some f) (pipe : f.target = .pipe p) :
    q.pipes[1]? = some p := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have live : call.task.exitWork = none := by simp [Task.exitWork,phase]
  obtain ⟨idx,recorded,run,joint,b,req,weights,loaded,rfl,rec,cur,_,launch⟩ :=
    inv.sourceFacts.extra.replay.locateAwake image.1 found live image.2 (by simp [phase])
  cases Option.some.inj (active.symm.trans cur.1)
  cases Option.some.inj (attempt.symm.trans rec.attempt)
  obtain ⟨g,atFd,target⟩ := currentWriter frame inv rec cur found live launch out
  cases Option.some.inj (atFd.symm.trans fd)
  exact rec.channels.2.2.trans (congrArg some (OpenTarget.pipe.inj (target.symm.trans pipe)))

/-- An observable child call has an actual pending entry, including a write that
returns an errno. Exit stages and notifications contribute no such call. -/
theorem replyMonitor {h s w answers u es} (writer : WriterStep) (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = true)
    (frame : ChildFrame ⟨s,.reply answers,u,es⟩) (facts : EdgeFacts installed ⟨s,.reply answers,u,es⟩) :
    (monAt installed (h ++ [⟨s,.reply answers,u,es⟩])).valid = true := by
  cases seen : (Edge.mk s (.reply answers) u es).call with
  | none => exact monitor_no_call inv frame seen
  | some c =>
    obtain ⟨_,_,_,actorAt,_,active,row,child⟩ := activeOfTurn inv turn
    cases Option.some.inj (actorAt.symm.trans (call_actor seen))
    have image : EngineAt s c.tid := by simpa [engineTurn,actorAt,EngineAt] using turn
    obtain ⟨call,_,_,_,_⟩ := Contracts.Attempt.call_reply rfl seen
    exact monitor_of_call inv frame facts turn seen active row child (fun write =>
      writeChannel inv.sourceFacts.machine inv.sourceFacts.extra.engineOccupied image seen write
        (outputPipeOfStep writer inv active row image call))

end ProvableZdr.Gate.Proof.EngineProjectionCases
