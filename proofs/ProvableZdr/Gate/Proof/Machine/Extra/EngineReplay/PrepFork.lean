import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PrepPipe
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampleHistory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage
import ProvableZdr.Gate.Contracts.Reply.ForkEvents

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt (requestStep_def feed_def modifyAttempt_session modifyAttempt_active
  modifyAttempt_get step_eq_advance advance_def)

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

/-- At the pending fork, no child has executed in the active attempt. Its window
began with no child, and PID 1 has completed no fork since it began. -/
private theorem beforeForkNoExec {h s w i q} (inv : Invariant installed h s w)
    (noFork : ∀ e ∈ attemptEdges (history h) q, ∀ args n, e.call ≠ some ⟨pid1,57,args,some n⟩)
    (active : (monAt installed h).active = some i)
    (record : (monAt installed h).attempts[i]? = some q) {tid : Tid} (other : tid ≠ pid1) :
    ∀ e ∈ attemptEdges (history h) q, executed e tid = false := by
  intro e mem
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length, Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have open_ := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff _ _ record).mpr active
  have nonempty : attemptEdges (history h) q ≠ [] := fun eq => by simp [eq] at mem
  have empty := Launch.attempt_begin_no_child installed (history h) valid quiet record nonempty
  let base := h.take (q.beginAt + 1)
  let window := attemptEdges (history h) q
  have entire : h.take ((q.finishAt.getD h.length) + 1) = h := by
    rw [open_]; apply List.take_of_length_le; simp
  change outstandingChild ((h.take ((q.finishAt.getD h.length) + 1)).take (q.beginAt + 1)) = none at empty
  rw [entire] at empty
  have whole : base ++ window ++ [] = h := by simp [base,window,attemptEdges,entire]
  apply MarkerHistory.before_fork (whole ▸ inv : Invariant installed (base ++ window ++ []) s w) other empty _ e mem
  rintro x inside ⟨p,k,args,res⟩ hit rfl rfl n rfl
  exact (noFork x inside args n hit).elim

/-- Fork duplicates PID 1's gate executable. No engine image is installed in a
new child or retroactively attached to an archived TID. -/
private theorem forkNoEngine {h s u es answers} (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∀ tid t, tid ≠ pid1 → u.external.task? tid = some t → childExecutable u tid ≠ some 4 := by
  obtain ⟨r,ran,finish⟩ := Contracts.Attempt.reply_exec pending
    (src.machine.seccomp _ _ (Option.get_mem call.present)) step
  obtain ⟨⟨_,ready,noRestore⟩,_⟩ := KernelFrame.handlerKept src.machine pending ran
  have completion := (KernelFrame.completion ready noRestore finish).child
  intro tid t other hit image
  obtain ⟨mid,was,kept⟩ := completion.tasks tid t hit
  have engine : childExecutable {s with external := r.kernel} tid = some 4 :=
    (childExecutable_of_task (s := {s with external := r.kernel}) completion.exe hit was kept.1).symm.trans image
  cases (KernelFrame.fork_image_result src.machine call nr ran).2 with
  | refused same _ => rw [same,alone tid other] at was; contradiction
  | @made n parent proc space files born group found spaceAt _ made _ _ _ =>
    rw [made.task?_eq call.selected] at was
    split at was
    · subst tid
      cases was
      have row : r.kernel.task? ⟨n⟩ = some mid := made.task?_new
      have vm : r.kernel.space? mid.space = some (space.duplicate s.external.backing).1 := by
        simp [KernelData.space?,made.spaces]
      have gate := src.machine.childCalls.gate.init parent found
      simp only [childExecutable,row,vm,found,spaceAt,Option.bind_some,Forks.duplicate_executable] at engine gate
      rw [gate] at engine
      contradiction
    · rw [if_neg (Ne.symm other)] at was
      cases (alone tid other).symm.trans was

private structure ForkWindow (a b : Monitor) (i : Nat) (q : Attempt) : Prop where
  active : b.active = some i
  inactive : ∀ j, j ≠ i → b.attempts[j]? = a.attempts[j]?
  window : ∀ q', b.attempts[i]? = some q' → q'.beginAt = q.beginAt ∧ q'.finishAt = q.finishAt

private theorem forkWindowInvalid {a : Monitor} {i q} (act : a.active = some i)
    (atQ : a.attempts[i]? = some q) : ForkWindow a {a with valid := false} i q :=
  ⟨act,fun _ _ => rfl,fun _ row => Option.some.inj (atQ.symm.trans row) ▸ ⟨rfl,rfl⟩⟩

private theorem forkRequestWindow {a : Monitor} {i q e args n} (active : a.active = some i)
    (row : a.attempts[i]? = some q) (pos : 0 < n) :
    ForkWindow a (RequestStep a q e ⟨pid1,57,args,some n⟩ n) i q := by
  rw [requestStep_def]
  simp only [Id.run,pure,pos,decide_true,ite_true]
  split
  next keys j k r phase =>
    split
    · exact forkWindowInvalid active row
    · have next : (Spec.Gate.step a.session (.forkResult true)).phase = .waitingToKill keys j k r := by
        rw [step_eq_advance] <;> rw [advance_def] <;> simp [phase] <;> rfl
      simp only [feed_def,modifyAttempt_session,phase,Id.run,pure,next]
      refine ⟨(modifyAttempt_active ..).trans active,?_,?_⟩
      · intro j ne; rw [modifyAttempt_get,ite_eq_right (fun eq => ne (Option.some.inj (eq.symm.trans active)))]
      · intro t found; rw [modifyAttempt_get,ite_eq_left active,row,Option.map_some] at found
        cases found; exact ⟨rfl,rfl⟩
  next => exact forkWindowInvalid active row

private theorem forkObserveWindow {a : Monitor} {i q e args n} (active : a.active = some i)
    (row : a.attempts[i]? = some q) (pos : 0 < n) (seen : e.call = some ⟨pid1,57,args,some n⟩)
    (silent : e.events = []) (noNsm : installed.nsm.observe e = ([],[])) :
    ForkWindow a (observe installed a e) i q := by
  have wanted := forkRequestWindow (e := e) (args := args) active row pos
  simp [observe,seen,silent,noNsm,Id.run,pure,bind,active,row] <;> repeat' split
  all_goals exact wanted

/-- An accepted fork creates a gate process. The active window has never held a
child exec, and every other row retains its archived projection, including after PID reuse. -/
theorem successfulParentFork : SuccessfulParentFork := by
  intro h s w answers u es c n inv src selected noExec seen number alone returned sign step
  let e : Edge := ⟨s,.reply answers,u,es⟩
  obtain ⟨call,c',pending,hit,_,nr⟩ := observedParentReply src.machine selected step
  cases Option.some.inj (seen.symm.trans hit)
  have actual : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq (nr.symm.trans number)
  obtain ⟨v,_,_,_,observed,bounds,_⟩ := ChildTrack.fork_return_rows inv src.machine pending actual step
  have signed : n = v.toInt := Option.some.inj
    (returned.symm.trans (congrArg Call.result (Option.some.inj (seen.symm.trans observed))))
  have positive : 0 < v.toInt := by omega
  let tid : Tid := ⟨v.toInt.toNat⟩
  have sameValue : (Int.ofNat tid.val) = v.toInt := Int.toNat_of_nonneg (by omega)
  have physical : e.call = some ⟨pid1,57,Engine.syscallArguments call.entry.context,some (Int.ofNat tid.val)⟩ :=
    sameValue ▸ observed
  have copies := ChildTrack.forkCopies_of_reply inv src.machine pending actual step physical
  have noNsm := nsm_silent (e := e) copies.nsmRequests
  obtain ⟨_,_,ran,_,_,finish⟩ := fork_reply_dispatch inv pending actual step
  have silent := Contracts.Reply.fork_reply_events inv call.selected ran finish
  obtain ⟨idx,q,active,record,noFork⟩ := Pid1Prov.noEarlierFork_at_fork inv src pending actual
  have windows := forkObserveWindow active record positive observed silent noNsm
  have noEngine := forkNoEngine src pending actual alone step
  obtain ⟨rows,act⟩ := monAt_snoc h e
  refine ⟨?_,?_,?_⟩
  · intro x t ne found _ image; exact (noEngine x t ne found image).elim
  · intro x t ne found _ image; exact (noEngine x t ne found image).elim
  · intro i q' run joint rec b req weights loaded origin launch
    have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
    by_cases current : i = idx
    · subst i
      obtain ⟨beginAt,finishAt⟩ := windows.window q' (rows ▸ rec.attempt)
      have strict := Launch.strictWindowInv_monAt installed h
        (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
      have open_ := (strict.win.open_iff idx q record).mpr active
      have window := window_snoc (e := e) open_ (finishAt.trans open_) beginAt (strict.lt idx q record).1
      obtain ⟨x,mem,exec⟩ := exec_mem_of_projection rec.projection rec.started
      rw [window] at mem
      rcases List.mem_append.mp mem with earlier | last
      · rw [beforeForkNoExec inv noFork active record other x earlier] at exec; cases exec
      · cases List.mem_singleton.mp last
        rw [noExec] at exec; cases exec
    · have old : (monAt installed h).attempts[i]? = some q' :=
        (windows.inactive i current).symm.trans (rows ▸ rec.attempt)
      have skip : ChildSink.selected run.tid e = false := by
        cases picked : ChildSink.selected run.tid e with
        | false => rfl
        | true => exact (other (selected_actor (show actor s (.reply answers) = some pid1 from selected) picked)).elim
      have same := skippedProjectionFor h q' rec.channels.1 (e := e) (by
        change Option.any _ _ = false; rw [observed]; rfl) (noDeliveryOfAbsent (alone run.tid other))
        (noExec _) skip
      obtain ⟨past,solo,walk,_⟩ := src.extra.replay.walk
        ⟨old,same.symm.trans rec.projection,rec.started⟩ (origin_snoc.mp origin) launch
      exact ⟨past,solo,walk,fun cur => (current (Option.some.inj (cur.1.symm.trans (act.trans windows.active)))).elim⟩

theorem advanceParentPreparation (sites : ParentPendingCalls) : AdvanceParentFork :=
  advanceParentForkOf sites (parentPreparationOfFork successfulParentFork)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
