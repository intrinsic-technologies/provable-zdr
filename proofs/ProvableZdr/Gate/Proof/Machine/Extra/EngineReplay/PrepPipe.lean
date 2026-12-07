import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PrepFailure
import ProvableZdr.Gate.Contracts.Reply.DescriptorEvents

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt (MInv PhaseOk requestStep_def modifyAttempt_get)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

private def ChildRows (a b : Monitor) : Prop :=
  ∀ (j : Nat) (q : Attempt), b.attempts[j]? = some q → q.child.isSome = true → a.attempts[j]? = some q

private theorem modifyEmpty {a : Monitor} {i q f} (active : a.active = some i)
    (record : a.attempts[i]? = some q) (free : (f q).child = none) : ChildRows a (ModifyAttempt a f) := by
  intro j t found child
  rw [modifyAttempt_get] at found
  by_cases atChild : a.active = some j
  · cases Option.some.inj (active.symm.trans atChild)
    rw [ite_eq_left active,record,Option.map_some] at found
    cases found
    simp [free] at child
  · simpa only [ite_eq_right atChild] using found

private theorem pipeRequestBack {a : Monitor} {i q e c n} (minv : MInv a)
    (active : a.active = some i) (row : a.attempts[i]? = some q) (nr : c.nr = 293) :
    ChildRows a (RequestStep a q e c n) := by
  obtain ⟨_,found,ok⟩ := minv.active i active
  cases Option.some.inj (found.symm.trans row)
  rw [requestStep_def]
  simp only [nr,Id.run,pure]
  split
  next phase =>
    rw [phase] at ok
    have free : q.child = none := ok.1
    repeat' split
    all_goals first | exact fun _ _ h _ => h | exact modifyEmpty active row free
  next => exact fun _ _ h _ => h

/-- A pipe2 reply changes the pipe list only on a starting attempt, whose child
slot is empty. Every row with a recorded child survives verbatim. -/
private theorem pipeObserveBack (a : Monitor) (e : Edge) {c : Call} {n : Int} (minv : MInv a)
    (seen : e.call = some c) (nr : c.nr = 293) (parent : c.tid = pid1)
    (result : c.result = some n) (silent : e.events = []) : ChildRows a (observe installed a e) := by
  have quiet := Contracts.Reply.nsm_quiet seen (by omega)
  rcases hns : installed.nsm.observe e with ⟨reqs,replies⟩
  rw [hns] at quiet
  change replies = [] at quiet
  subst replies
  cases active : a.active with
  | none =>
    cases reqs <;> simp [ChildRows,observe,seen,nr,parent,silent,hns,active,Id.run,bind,pure] <;> exact fun _ _ h _ => h
  | some i =>
    obtain ⟨q,row,_⟩ := minv.active i active
    have keep (v : Bool) : ChildRows a (RequestStep {a with valid := v} q e c n) :=
      pipeRequestBack (a := {a with valid := v}) (minv.congr rfl rfl rfl) active row nr
    have original := pipeRequestBack (e := e) (n := n) minv active row nr
    cases reqs <;>
      simp [observe,seen,nr,parent,silent,hns,active,row,result,Id.run,bind,pure] <;>
      repeat' split
    all_goals first | exact original | simpa only [active] using keep false

theorem pipePreparation {h s w answers u es c n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (selected : s.external.current = some pid1)
    (noExec : ∀ t, executed ⟨s,.reply answers,u,es⟩ t = false)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (number : c.nr = 293)
    (alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none) (result : c.result = some n)
    (step : Engine.step P s (.reply answers) = .next u es) : EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  obtain ⟨call,c',pending,hit,parent,nr⟩ := observedParentReply src.machine selected step
  cases Option.some.inj (seen.symm.trans hit)
  have actual : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq (nr.symm.trans number)
  obtain ⟨r,ran,finish⟩ := Contracts.Attempt.reply_exec pending
    (src.machine.seccomp _ _ (Option.get_mem call.present)) step
  have silent := Contracts.Reply.pipe_create_reply_events inv (actual ▸ ran) finish
  have rows := pipeObserveBack (monAt installed h) e (Launch.minv_monAt installed h) seen number parent result silent
  have gone := pipeReplyAlone src pending actual alone step
  obtain ⟨_,facts⟩ := Fields.Procs.step_reply inv src.machine step
  refine ⟨?_,?_,?_⟩
  · intro tid t other found; rw [gone tid other] at found; contradiction
  · intro tid t other found; rw [gone tid other] at found; contradiction
  · intro i q run joint recorded b req weights loaded origin launch
    have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
    have child := recorded.channels.1
    have old := rows i q ((monAt_snoc h e).1 ▸ recorded.attempt) (by rw [child]; rfl)
    have skip : ChildSink.selected run.tid e = false := by
      cases picked : ChildSink.selected run.tid e with
      | false => rfl
      | true => exact (other (selected_actor (show actor s (.reply answers) = some pid1 from selected) picked)).elim
    have same := skippedProjectionFor h q child (e := e) (by
      change Option.any _ _ = false; rw [seen]; simp [number]) (noDeliveryOfAbsent (alone run.tid other))
      (noExec _) skip
    obtain ⟨past,solo,walk,_⟩ := src.extra.replay.walk
      ⟨old,same.symm.trans recorded.projection,recorded.started⟩ (origin_snoc.mp origin) launch
    exact ⟨past,solo,walk,fun _ => absentSource (gone run.tid other) facts.noNotification⟩

/-- Only the nonnegative fork return can introduce a new task and attempt child. -/
def SuccessfulParentFork : Prop :=
  ∀ {h s w answers u es c n}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    (Edge.mk s (.reply answers) u es).call = some c → c.nr = 57 →
    (∀ tid, tid ≠ pid1 → s.external.task? tid = none) → c.result = some n → 0 ≤ n →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

theorem parentPreparationOfFork (fork : SuccessfulParentFork) : ParentPreparation := by
  apply parentPreparationOf
  intro h s w answers u es c n inv src selected noExec seen prep alone result sign step
  rcases prep with nr | nr
  · exact fork inv src selected noExec seen nr alone result sign step
  · exact pipePreparation inv src selected noExec seen nr alone result step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
