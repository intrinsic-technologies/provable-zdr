import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Retained
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter
import ProvableZdr.Gate.Contracts.Reply.MonitorAct
import ProvableZdr.Gate.Contracts.Reply.NsmEdge
import ProvableZdr.Gate.Contracts.Reply.PipeWrite

/-!
# The resume of the gate child before its exec

A child that has not exec'd the engine blocks only in its pause or in its one-byte status write
(`ChildTrack.BlockedAt`). The pause is `childPauseStep`. The status write's retry is a child call
on a pipe, so it keeps every attempt row. It is not a kill and delivers none (`resume_kill`), and
the child has no current record (`currentImage`). The engine replay is retained.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

set_option quotPrecheck false in
local notation "SentKill" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill
set_option quotPrecheck false in
local notation "ExitsR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits
set_option quotPrecheck false in
local notation "AliveR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
set_option quotPrecheck false in
local notation "DyingR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill

/-- Copy of `Contracts.Reply.nsm_quiet_child` (`ChildCall.lean`, not in the build closure). -/
private theorem nsm_quiet_child' {e : Edge} {c : Call} (hc : e.call = some c) (who : c.tid ≠ pid1) :
    (installed.nsm.observe e).2 = [] := by
  cases hr : (installed.nsm.observe e).2 with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_, _, _, _, c', _, _, hc', p1, _⟩ := Contracts.Reply.nsm_reply_facts (e := e) (by rw [hr]; simp)
    rw [hc] at hc'; cases hc'
    exact absurd p1 who

/-- The monitor's attempt rows and active attempt are those of `a`. -/
def RowsKept (a b : Monitor) : Prop := b.attempts = a.attempts ∧ b.active = a.active

set_option maxHeartbeats 4000000 in
/-- A child call on a pipe keeps the monitor's attempt rows and active attempt. Its socket
output and driver requests can only clear validity. -/
theorem observe_childPipe (a : Monitor) (e : Edge) {c : Call} {f : OpenFile} {pipe : PipeId}
    (hc : e.call = some c) (who : c.tid ≠ pid1) (hf : e.callFile c = some f)
    (target : f.target = .pipe pipe) :
    RowsKept a (observe installed a e) := by
  have sock : installed.vsock.socketId f = none := by
    change (match f.target with | .socket id => some id | _ => none) = none
    rw [target]
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine Contracts.Reply.gen_bind_forIn (Q := RowsKept a)
    _ _ _ _ (show RowsKept a a from ⟨rfl, rfl⟩) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | (exfalso; simp_all; done)
  · intro b hb
    inv_have_step
    split
    gen_jp_step (RowsKept a)
    · intro r b hb
      refine Contracts.Reply.gen_bind_forIn_mem (Q := RowsKept a)
        _ _ _ _ hb ?_ ?_
      · intro raw mem b' hb'
        exfalso
        have q := nsm_quiet_child' hc who
        rw [‹installed.nsm.observe e = _›] at q
        simp_all
      · intro b hb
        repeat' (first
          | gen_jp_step (fun x => x = b)
          | gen_jpc_step ((b.active.bind (b.attempts[·]?)).isNone = true)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro _ b' hb'; subst b')
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | (exfalso; simp_all; done)
          | (apply_assumption <;> first | rfl | trivial | assumption)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-- `observe_childPipe` along the monitor fold. -/
theorem childPipeRows {h : List Edge} {e : Edge} {c : Call} {f : OpenFile} {pipe : PipeId}
    (hc : e.call = some c) (who : c.tid ≠ pid1) (hf : e.callFile c = some f)
    (target : f.target = .pipe pipe) :
    (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts ∧
    (monAt installed (h ++ [e])).active = (monAt installed h).active := by
  have keep := observe_childPipe (monAt installed h) e hc who hf target
  unfold RowsKept at keep
  simpa only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] using keep

/-- Kept kill fields and no exit event deliver no kill (`transition_of_killStep`). -/
theorem noDeliveryOfKillStep {s u : KernelState} {d es} {tid : Tid}
    (kill : KfSigkill.ResumeKillStep tid s.external u.external) (noExit : KfSigkill.NoExits es) :
    Delivery tid ⟨s,d,u,es⟩ = false := by
  cases delivered : Delivery tid ⟨s,d,u,es⟩ with
  | false => rfl
  | true =>
    exfalso
    change (AliveR tid s && (DyingR tid u || _)) = true at delivered
    have empty : ExitsR tid ⟨s,d,u,es⟩ = [] :=
      (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.exits_empty_without_exit) tid _ noExit
    rw [empty] at delivered
    simp only [List.any_nil, Bool.or_false, Bool.and_eq_true] at delivered
    have hfalse : DyingR tid s = false :=
      (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.live_not_dying) delivered.1
    have back : DyingR tid s = true := kill.dying delivered.2
    rw [hfalse] at back
    cases back

/-- The retried body of a pipe write reads its held description, which is a pipe. -/
theorem pipeWrite_target {s u : KernelState} {tid answers es task entry file addr count written}
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es)
    (found : s.external.task? tid = some task)
    (phase : task.phase = .blocked entry (.pipeWrite file addr count written)) :
    ∃ opened id, s.external.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id := by
  obtain ⟨g,m,task',entry',wait,_,_,found',phase',_,trace,around⟩ := (KernelFrame.resume mi step).trace
  cases Option.some.inj (found.symm.trans found')
  cases phase.symm.trans phase'
  cases trace with
  | intro chosen start ran _ _ =>
    obtain ⟨buffers,n,done_,ops⟩ := (Contracts.Reply.PipeWriteWait.scalar addr count written).handlers tid task entry
    have body := by
      cases chosen with
      | interrupt eq =>
        rw [ops] at eq
        cases eq
        exact Contracts.Reply.pipe_retry_target (buffers := []) (count := 0) (.inr ran)
      | retry eq =>
        rw [ops] at eq
        cases eq
        exact Contracts.Reply.pipe_retry_target (.inl ran)
      | signal eq =>
        rw [ops] at eq
        cases eq
    obtain ⟨opened,id,get,pipe⟩ := body
    rw [start] at get
    refine ⟨opened,id,?_,pipe⟩
    have same : (Resume.started g tid task entry).openFiles = g.openFiles := rfl
    rw [same, around.before.openFiles] at get
    exact get

/-- The resume of a child that is not the engine and not paused retains the engine replay. -/
theorem childResumeStepFromSource (frame : SourceImageFrame) {h s w tid answers u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (child : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (notPaused : ¬ ∃ t entry, s.external.task? tid = some t ∧ t.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  let e := Edge.mk s (.resume tid answers) u es
  obtain ⟨g,m,task,entry,wait,_,_,found,phase,resumed,_,_⟩ := (KernelFrame.resume mi step).trace
  have domain := inv.endpoint.refined.lifetime.domain
  have owner : outstandingChild h = some tid := ((domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left child).symm
  have live : task.exitWork = none := by simp [Task.exitWork, phase]
  obtain ⟨file,addr,count,written,isWrite⟩ : ∃ file addr count written,
      wait = .pipeWrite file addr count written := by
    rcases ChildTrack.childWait_of_blocked src.extra.childTrack domain child gate found phase with
      ⟨_,pause⟩ | ⟨_,f,b,n,done_,eq⟩
    · exact (notPaused ⟨task,entry,found,pause ▸ phase⟩).elim
    · exact ⟨f,b,n,done_,eq⟩
  subst isWrite
  obtain ⟨opened,pipe,get,target⟩ := pipeWrite_target mi step found phase
  obtain ⟨c,hc⟩ : ∃ c, e.call = some c := by
    cases seen : e.call with
    | some c => exact ⟨c,rfl⟩
    | none => simp [e,Edge.call,found,phase] at seen
  have actor : c.tid = tid := (Contracts.Attempt.call_resume (e := e) rfl hc).1
  have who : c.tid ≠ pid1 := actor ▸ child
  have hf : e.callFile c = some opened := by
    simpa [e,Edge.callFile,found,Task.heldWait,phase,Wait.references] using get
  obtain ⟨attempts,active⟩ := childPipeRows (h := h) hc who hf target
  have notKill (id : Tid) : SentKill id e = false := by
    change e.call.any _ = false
    rw [hc]
    simp [who]
  apply retainedStepWith (e := e) inv src.extra.replay attempts active
  · rw [outstandingChild_snoc]; simp [childAfter,hc,who]
  · intro id win
    apply ignoredCut win (notKill id)
    obtain ⟨kill,noExit⟩ := KfSigkill.resume_kill mi (tid := id) (fun t hit => facts.leaders id t hit) step
    exact noDeliveryOfKillStep kill noExit
  · intro id
    simp [e,executed,Id.run] <;> rfl
  · intro id target' nonInit atTarget _ image
    by_cases same : id = tid
    · subst id
      obtain ⟨space,_⟩ := resumed.self target' atTarget
      exfalso
      apply gate
      have before : childExecutable s tid = (s.external.space? task.space).bind (·.executable) := by
        simp only [childExecutable,found,Option.bind_some]
      have after : childExecutable u tid = (u.external.space? target'.space).bind (·.executable) := by
        have now : u.external.task? tid = some target' := atTarget
        simp only [childExecutable,now,Option.bind_some]
      rw [before, ← space, ← resumed.exe target'.space, ← after]
      exact image
    · obtain ⟨old,row,_⟩ := resumed.others id target' same atTarget
      have mine : outstandingChild h = some id := ((domain.task id
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).resolve_left nonInit).symm
      exact (same (Option.some.inj (mine.symm.trans owner))).elim
  · intro id _ picked
    exact beq_iff_eq.mp picked ▸ owner
  · intro idx q run joint b req weights loaded past solo rec cur _ _ _
    have who' := Option.some.inj (owner.symm.trans cur.2.1)
    subst who'
    exact (gate (currentImageFromSource frame inv src rec cur found live)).elim

/-- A resume of PID 1 (`AdvancePid1Resume`). -/
def AdvancePid1Resume : Prop :=
  ∀ {h s w answers u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.resume pid1 answers) = .next u es →
    EngineReplay (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u

/-- `AdvanceResume` from the PID-1 case: every other resume is of the pre-exec child. -/
theorem advanceResumeOfFromSource (frame : SourceImageFrame) (parent : AdvancePid1Resume) : AdvanceResume := by
  intro h s w tid answers u es inv src peer other step
  by_cases init : tid = pid1
  · subst init
    exact parent inv src step
  · exact childResumeStepFromSource frame inv src init (peer.resolve_left init) (other.resolve_left init) step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
