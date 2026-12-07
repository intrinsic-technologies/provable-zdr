import ProvableZdr.Gate.Proof.Files.ForkObservation
import ProvableZdr.Gate.Proof.Files.MonitorObservation
import ProvableZdr.Gate.Proof.Files.CreateInterleave
import ProvableZdr.Gate.Proof.Files.CreateReply
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser CallSetup

private theorem fork_of_new {e : Edge} {t : Tid} (fresh : childAfter none e = some t) :
    ∃ args n, e.call = some ⟨pid1,57,args,some n⟩ ∧ 0 < n := by
  cases call : e.call with
  | none => simp [childAfter,call] at fresh
  | some c =>
    obtain ⟨tid,nr,args,result⟩ := c
    by_cases parent : tid = pid1
    · subst tid
      simp only [childAfter,call,ne_eq,not_true_eq_false,ite_false] at fresh
      split at fresh <;> try contradiction
      split at fresh <;> try contradiction
      exact ⟨_,_,rfl,by assumption⟩
    · simp [childAfter,call,parent] at fresh

/-- A recorded, outstanding child places the valid monitor after LOAD. -/
theorem outstanding_post {m h s w} (inv : Invariant m h s w) {tid}
    (child : outstandingChild h = some tid) : PostLaunch (monAt m h).session.phase := by
  have reached := inv.reached
  induction reached generalizing w tid with
  | boot => contradiction
  | @snoc h s d u es reached step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨old,prior⟩ := inv.prefix h.length e (by simp [e])
    have priorInv : Invariant m h s old := by simpa [e] using prior
    rw [outstandingChild_snoc] at child
    have observed : (monAt m (h ++ [e])).session = (observe m (monAt m h) e).session := by
      simp [monAt,monitor,List.foldl_append]
    rw [show (⟨s,d,u,es⟩ : Edge) = e from rfl,observed]
    cases prev : outstandingChild h with
    | some id => exact observe_post_launch m _ e (ih priorInv prev)
    | none =>
      obtain ⟨args,n,fork,pos⟩ := fork_of_new (prev ▸ child)
      have valid := inv.endpoint.monitor
      rw [show (⟨s,d,u,es⟩ : Edge) = e from rfl] at valid
      exact observed_fork_post m _ _ fork pos (by simpa [monAt,monitor,history] using valid)

/-- Once the monitor leaves LOAD, every extension remains in a post-LOAD phase. -/
theorem post_launch_append (model : Model) (pre tail : List Edge)
    (late : PostLaunch (monAt model pre).session.phase) :
    PostLaunch (monAt model (pre ++ tail)).session.phase := by
  let f := fun (a : Monitor) (e : Edge) => {(observe model a e) with pos := a.pos + 1}
  have carry (b : Monitor) (old : PostLaunch b.session.phase) :
      PostLaunch (tail.foldl f b).session.phase := by
    induction tail generalizing b with
    | nil => exact old
    | cons e rest ih => exact ih _ (observe_post_launch model b e old)
  simpa [monAt,monitor,List.foldl_append,f] using carry (monAt model pre) late

/-- A valid model-file write excludes child tasks and child process groups at
every preceding archived source, including a group whose task has exited. -/
theorem model_writer_prefix_domain {pre tail s w e c f}
    (prior : Invariant installed pre s w)
    (valid : (monAt installed ((pre ++ tail) ++ [e])).valid = true)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7)
    : ProcessDomain s.external none := by
  have absent : outstandingChild pre = none := by
    cases seen : outstandingChild pre with
    | none => rfl
    | some tid =>
      have late := post_launch_append installed pre tail (outstanding_post prior seen)
      have invalid := observed_write_before_launch installed (monAt installed (pre ++ tail)) e call pid nr file target late
      have accepted : (observe installed (monAt installed (pre ++ tail)) e).valid = true := by
        simpa [monAt,monitor,history,List.foldl_append] using valid
      rw [invalid] at accepted
      contradiction
  exact absent ▸ prior.endpoint.refined.lifetime.domain

/-- A valid model-file write certifies that every archived source through
its reply still has PID 1 as the sole task. -/
theorem model_writer_prefix_only_task {pre tail s w v e c f task}
    (prior : Invariant installed pre s w)
    (valid : (monAt installed ((pre ++ tail) ++ [e])).valid = true)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7)
    (found : s.external.task? v = some task) : v = pid1 :=
  (model_writer_prefix_domain prior valid call pid nr file target).onlyTask v task found

end ProvableZdr.Gate.Proof.Files
