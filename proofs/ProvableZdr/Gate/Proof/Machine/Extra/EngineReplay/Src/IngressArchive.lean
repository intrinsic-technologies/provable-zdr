import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExecInterval
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnIngress
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineInput

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem archiveSuffix {h j front e tail}
    (reach : Reached installed h j) (cut : h = front ++ e :: tail) : AdmittedEdges e.after tail j := by
  have whole : ∃ start, AdmittedEdges start h j := by
    clear cut
    induction reach with
    | boot => exact ⟨_,rfl⟩
    | snoc prior step ih =>
      obtain ⟨s,path⟩ := ih
      exact ⟨s,(privconst% ProvableZdr.Gate.Proof.Machine.EngineImageHistory ProvableZdr.Gate.Proof.ChildFds.append_step)
        path rfl step⟩
  obtain ⟨s,path⟩ := whole
  rw [cut] at path
  clear cut reach
  induction front generalizing s with
  | nil => exact path.2.2
  | cons first pre ih => exact ih (s := first.after) path.2.2

private theorem beforeInTail {tid s j} {tail : List Edge} (path : AdmittedEdges s tail j)
    (start : EarlyExitRow s tid) (early : ∀ x ∈ tail, EarlyExitRow x.after tid) :
    ∀ x ∈ tail, EarlyExitRow x.before tid := by
  induction tail generalizing s with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨rfl,_,remaining⟩ := path
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact start
    · exact ih remaining (early e List.mem_cons_self) (fun y m => early y (List.mem_cons_of_mem e m)) x later

theorem recordedExecBeforeIngress {h j w i q run joint front e tail} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (rec : Recorded h i q run joint) (cut : h = front ++ e :: tail)
    (early : EarlyExitRow e.after run.tid) (rest : ∀ x ∈ tail, EarlyExitRow x.after run.tid) :
    projectionExecIndex (history h) q run.tid ≤ front.length := by
  obtain ⟨x,pos,seen,_⟩ := exec_of_projection rec.projection rec.started
  let n := projectionExecIndex (history h) q run.tid
  change h[n]? = some x at pos
  apply Nat.le_of_not_gt
  intro later
  have index : (front ++ e :: tail)[n]? = some x := cut ▸ pos
  rw [List.getElem?_append_right (by omega)] at index
  have offset : n - front.length = (n - (front.length + 1)) + 1 := by omega
  rw [offset,List.getElem?_cons_succ] at index
  obtain ⟨t,work,row,ph,_⟩ := beforeInTail (archiveSuffix inv.reached cut) early rest x (List.mem_of_getElem? index)
  obtain ⟨lt,get⟩ := List.getElem?_eq_some_iff.mp pos
  have split := (List.take_append_drop n h).symm
  rw [List.drop_eq_getElem_cons lt,get] at split
  have src0 := Sub.Pid1FdSources.src_at src split
  have step := Cleanup.reached_member_step inv.reached (List.mem_of_getElem? pos)
  obtain ⟨answers,reply⟩ := Quiet.executed_reply seen
  cases x with
  | mk s d u es =>
    change d = .reply answers at reply
    subst d
    obtain ⟨call,_,_,_,_,_⟩ := KernelFrame.executed_handler src0.machine step seen row
    obtain ⟨_,found,atCall⟩ := pendingSyscall_lookup call
    cases Option.some.inj (found.symm.trans row)
    cases atCall.symm.trans ph

structure RecordedResources (s : KernelState) (tid : Tid) (pipe : PipeId) : Prop where
  live : ∀ t, s.external.task? tid = some t → t.exitWork = none → EngineInput s tid pipe
  early : ∀ t work, s.external.task? tid = some t → t.phase = .exiting work →
    work.stage ≠ .notify → ExitResources s tid pipe work

def RecordedResourceStep : Prop :=
  ∀ {h w} {e : Edge} {tid pipe}, Invariant installed h e.before w → SourceFacts h e.before →
    tid ≠ pid1 → outstandingChild h = some tid → (∃ b, e.before.external.task? tid = some b) →
    Engine.step P e.before e.decision = .next e.after e.events →
    RecordedResources e.before tid pipe → RecordedResources e.after tid pipe

private theorem endpointEarly {s j tid} {tail : List Edge} (path : AdmittedEdges s tail j)
    (start : EarlyExitRow s tid) (rows : ∀ x ∈ tail, EarlyExitRow x.after tid) : EarlyExitRow j tid := by
  induction tail generalizing s with
  | nil => cases path; exact start
  | cons e rest ih => exact ih path.2.2 (rows e List.mem_cons_self) (fun x m => rows x (List.mem_cons_of_mem e m))

theorem recordedExitIngressOfStep (advance : RecordedResourceStep) : RecordedExitIngress := by
  intro h j w i q run joint front e tail inv src rec cur cut _ _ rows t work found phase early
  have head : EarlyExitRow e.after run.tid := ⟨t,work,found,phase,early⟩
  obtain ⟨final,_,last,_⟩ := endpointEarly (archiveSuffix inv.reached cut) head rows
  have bounds := recordedExecBeforeIngress inv src rec cut head rows
  obtain ⟨x,atExec,_,eq⟩ := exec_of_projection rec.projection rec.started
  let n := projectionExecIndex (history h) q run.tid
  change h[n]? = some x at atExec
  have input := recordExecInput inv src rec
  have clean := recordedExecWait inv src rec
  have first : RecordedResources joint run.tid run.source := by
    refine ⟨fun _ _ _ => input,?_⟩
    intro b wk row ph _
    have free := clean _ row
    exact ⟨input.image,input.stdin,by simpa only [ph,WaitFreePhase] using free⟩
  have walk (m : Nat) : ∀ y, h[n+m]? = some y → RecordedResources y.after run.tid run.source := by
    induction m with
    | zero =>
      intro y hit
      rw [Nat.add_zero,atExec] at hit
      cases hit
      exact eq ▸ first
    | succ m ih =>
      intro y hit
      change h[n+m+1]? = some y at hit
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
      have prior : n+m < h.length := by omega
      let z := h[n+m]
      have atZ : h[n+m]? = some z := List.getElem?_eq_getElem prior
      have adjacent := ExecPipes.reached_adjacent inv.reached atZ hit
      obtain ⟨v,inv0⟩ := inv.prefix (n+m+1) y hit
      have split := (List.take_append_drop (n+m+1) h).symm
      rw [List.drop_eq_getElem_cons lt,(List.getElem?_eq_some_iff.mp hit).2] at split
      obtain ⟨active,present⟩ := liveAfterRecordedExec inv src rec cur last (show n < n+m+1 by omega) hit
      apply advance inv0 (Sub.Pid1FdSources.src_at src split) input.image.1 active present
        (Cleanup.reached_member_step inv.reached (List.mem_of_getElem? hit))
      simpa only [adjacent] using ih z atZ
  have nle : n ≤ front.length := bounds
  have pos : h[n + (front.length - n)]? = some e := by rw [Nat.add_sub_of_le nle,cut]; simp
  exact (walk _ e pos).early _ _ found phase early

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
