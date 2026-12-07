import ProvableZdr.Gate.Contracts.Attempt.Monitor
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser Contracts.Attempt

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

private def RecordedChild (a : Monitor) (tid : Tid) : Prop :=
  ∃ i q, a.active = some i ∧ a.attempts[i]? = some q ∧ q.child = some tid

private theorem fork_request_record {a : Monitor} {i : Nat} {q : Spec.Gate.Attempt}
    (active : a.active = some i) (record : a.attempts[i]? = some q)
    (e : Edge) (args : Syscalls.RawArguments) {n : Int} (positive : 0 < n) :
    let b := RequestStep a q e ⟨pid1,57,args,some n⟩ n
    b.valid = true → RecordedChild b ⟨n.toNat⟩ := by
  dsimp only
  rw [requestStep_def]
  dsimp only [Id.run,pure,bind]
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  intro _
  rename_i keys idx killAt replyAt forkPhase _ _
  have next : (step a.session (.forkResult true)).phase = .waitingToKill keys idx killAt replyAt := by
    rw [step_eq_advance]
    · rw [advance_def]; simp [forkPhase]; rfl
    · rw [advance_def]; simp [forkPhase]; rfl
  refine ⟨i,{q with child := some ⟨n.toNat⟩, parentFailed := decide (n < 0)},?_,?_,rfl⟩ <;>
    rw [feed_def] <;>
    simp [Id.run,pure,positive,modifyAttempt_session,forkPhase,next,modifyAttempt_active,modifyAttempt_get,active,record]

private theorem observed_fork_record (m : Model) (a : Monitor) (e : Edge) {args n}
    (fork : e.call = some ⟨pid1,57,args,some n⟩) (positive : 0 < n) :
    (observe m a e).valid = true → RecordedChild (observe m a e) ⟨n.toNat⟩ := by
  unfold observe
  dsimp only [Id.run,pure,bind]
  rw [fork]
  generalize output : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b
  let reqs := (m.nsm.observe e).1
  let replies := (m.nsm.observe e).2
  by_cases queries : (!reqs.isEmpty) = true
  all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
  all_goals
    generalize nsm : forIn (m := Id) replies _ _ = next
    clear nsm output
    cases active : next.active with
    | none => simp
    | some i =>
      cases attempt : next.attempts[i]? with
      | none => simp [attempt]
      | some q =>
        cases next.session.phase <;> simp [attempt] <;> exact fork_request_record active attempt e args positive

private theorem new_child_fork {previous : Option Tid} {tid : Tid} {e : Edge}
    (fresh : previous ≠ some tid) (installed : childAfter previous e = some tid) :
    ∃ args n, e.call = some ⟨pid1,57,args,some n⟩ ∧ 0 < n ∧ tid = ⟨n.toNat⟩ := by
  cases called : e.call with
  | none => simp [childAfter,called,fresh] at installed
  | some c =>
    obtain ⟨who,nr,args,result⟩ := c
    by_cases parent : who = pid1
    · subst who
      simp only [childAfter,called,ne_eq,not_true_eq_false,ite_false] at installed
      split at installed
      · split at installed
        · exact ⟨args,_,rfl,by assumption,(Option.some.inj installed).symm⟩
        · contradiction
      · cases previous <;> simp_all (config := { iota := true })
      · contradiction
    · simp [childAfter,called,parent,fresh] at installed

/-- The monitor recorded this exact outstanding PID on a positive gate fork.
Its archived attempt supplies the Linux PID bounds even if the request has not
finished or emitted a reply. -/
theorem engine_fork_origin {h s w tid} (inv : Invariant installed h s w)
    (child : outstandingChild h = some tid) :
    1 < tid.val ∧ tid.val < pidMaxLimit ∧ ∃ pre fork tail i q args n,
      h = pre ++ fork :: tail ∧ fork.call = some ⟨pid1,57,args,some n⟩ ∧ 0 < n ∧ tid = ⟨n.toNat⟩ ∧
      (monAt installed (pre ++ [fork])).active = some i ∧
      (monAt installed (pre ++ [fork])).attempts[i]? = some q ∧ q.child = some tid ∧
      outstandingChild pre ≠ some tid ∧
      ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot => contradiction
  | @snoc pre j d u es reached step ih =>
    let edge : Edge := ⟨j,d,u,es⟩
    by_cases old : outstandingChild pre = some tid
    · obtain ⟨v,before⟩ := inv.prefix pre.length edge (by simp [edge])
      have prior : Invariant installed pre j v := by simpa [edge] using before
      obtain ⟨lo,hi,front,fork,tail,i,q,args,n,cut,called,pos,pid,active,record,tag,born,live⟩ := ih prior old
      refine ⟨lo,hi,front,fork,tail ++ [edge],i,q,args,n,by simp [cut,edge],called,pos,pid,active,
        record,tag,born,?_⟩
      intro j bound
      by_cases early : j ≤ tail.length
      · simpa only [List.take_append_of_le_length early] using live j early
      · have full : j = (tail ++ [edge]).length := by simp at bound ⊢; omega
        rw [full,List.take_length]
        simpa [cut,edge] using child
    · rw [outstandingChild_snoc] at child
      obtain ⟨args,n,fork,positive,rfl⟩ := new_child_fork old (show childAfter _ edge = _ from child)
      have valid : (observe installed (monAt installed pre) edge).valid = true := by
        simpa [monAt,monitor,edge,history] using inv.endpoint.monitor
      obtain ⟨i,q,active,record,pid⟩ := observed_fork_record _ _ _ fork positive valid
      have registered : (monAt installed (pre ++ [edge])).attempts[i]? = some q := by
        simpa [monAt,monitor,history,List.foldl_append] using record
      have bounds := (inv.endpoint.refined.attempts.processes i q registered).child _ pid
      exact ⟨bounds.1,bounds.2.1,pre,edge,[],i,q,args,n,rfl,fork,positive,rfl,by
        simpa [monAt,monitor,history,List.foldl_append] using active,registered,pid,old,by
          intro j _
          simpa [outstandingChild_snoc,edge] using child⟩

end ProvableZdr.Gate.Proof.ChildFds
