import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillOrigin
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveFork
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitTerminal
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.AliveCleanup

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Sub.Kept Sub.Pid1FdSources

private theorem tracked_tail {numbers : List Nat} (noFork : 57 ∉ numbers) (noWait : 61 ∉ numbers)
    (post g : List Edge) (calls : OnlyCalls numbers post) :
    outstandingChild (g ++ post) = outstandingChild g := by
  induction post generalizing g with
  | nil => simp
  | cons e rest ih =>
    rw [show g ++ e :: rest = (g ++ [e]) ++ rest by simp, ih _ (fun x mem => calls x (List.mem_cons_of_mem _ mem)),
      outstandingChild_snoc]
    apply Sub.MTruncate.childAfter_quiet
    intro c call who
    have num := calls e List.mem_cons_self c call who
    exact ⟨fun eq => noFork (eq ▸ num), fun eq => noWait (eq ▸ num)⟩

theorem ForkResultAt.tracked {h word numbers} (r : ForkResultAt h word numbers)
    (noFork : 57 ∉ numbers) (noWait : 61 ∉ numbers) :
    outstandingChild h = some ⟨word.toInt.toNat⟩ := by
  obtain ⟨pre,e,post,c,split,called,who,nr,val,only⟩ := r.origin
  rw [split, show pre ++ e :: post = (pre ++ [e]) ++ post by simp, tracked_tail noFork noWait _ _ only,
    outstandingChild_snoc]
  simp [childAfter,called,who,nr,val,r.positive]

theorem ForkResultAt.no_failed_wait {h word numbers s w} (r : ForkResultAt h word numbers)
    (inv : Invariant installed h s w) (noWait : 61 ∉ numbers) :
    ∀ x ∈ h, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
      c.result = some n → 0 ≤ n := by
  obtain ⟨pre,f,post,fc,split,called,who,nr,res,only⟩ := r.origin
  intro x mem c n call pid number val
  rw [split] at mem
  rcases List.mem_append.mp mem with early | after
  · obtain ⟨k,found⟩ := List.getElem?_of_mem early
    have lt : k < pre.length := (List.getElem?_eq_some_iff.mp found).1
    have atX : h[k]? = some x := by rw [split,List.getElem?_append_left lt,found]
    have atF : h[pre.length]? = some f := by simp [split]
    apply Int.le_of_not_gt
    intro neg
    exact Sub.MTruncate.no_fork_after_failed_wait inv.endpoint.monitor
      (fun j small => Launch.send82Quiet_of_invariant inv j (Nat.le_of_lt small))
      atX call pid number val neg lt atF called who nr res
  · rcases List.mem_cons.mp after with rfl | later
    · cases Option.some.inj (call.symm.trans called)
      omega
    · exact (noWait (number ▸ only x later c call pid)).elim

private theorem snoc_induction {P : List Edge → Prop} (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) (xs : List Edge) : P xs := by
  suffices ∀ ys : List Edge, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => simpa using snoc ys.reverse y ih

private theorem after_last {pre : List Edge} {x : Edge} {s : KernelState}
    (reach : Reached installed (pre ++ [x]) s) : x.after = s := by
  generalize split : pre ++ [x] = hist at reach
  cases reach with
  | boot => simp at split
  | snoc prior step =>
    obtain ⟨_,last⟩ := List.append_inj' split rfl
    cases List.singleton_inj.mp last
    rfl

private theorem present_suffix {h s w pre e post tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (split : h = pre ++ e :: post) (other : tid ≠ pid1)
    (born : (e.after.external.process? tid.toProcessId).isSome)
    (noWait : ∀ y ∈ post, ∀ c, y.call = some c → c.tid = pid1 → c.nr ≠ 61) :
    (s.external.process? tid.toProcessId).isSome := by
  induction post using snoc_induction generalizing h s w with
  | nil => exact after_last (split ▸ inv.reached) ▸ born
  | snoc rest y ih =>
    let mid := pre ++ e :: rest
    have cut : h = mid ++ [y] := by simpa [mid,List.append_assoc] using split
    obtain ⟨v,prior⟩ := inv_at inv cut
    have facts := src_at src cut
    have kept := ih prior facts (rfl : mid = pre ++ e :: rest)
      (fun z mem => noWait z (List.mem_append_left _ mem))
    have next := KfSigkill.processKept_of prior facts.machine facts.extra.stop
      (KfSigkill.SignalActions.carried prior facts).initActionsEmpty (step_at inv cut)
      (noWait y (by simp)) other kept
    exact after_last (cut ▸ inv.reached) ▸ next

/-- A process born on the recorded fork survives the entire wait-free suffix, even if its task
has exited. -/
theorem ForkResultAt.present {h s w word numbers} (r : ForkResultAt h word numbers)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (noFork : 57 ∉ numbers)
    (noWait : 61 ∉ numbers) : (s.external.process? (⟨word.toInt.toNat⟩ : Tid).toProcessId).isSome := by
  let tid : Tid := ⟨word.toInt.toNat⟩
  have out := r.tracked noFork noWait
  obtain ⟨low,_,_⟩ := ChildFds.engine_fork_origin inv out
  have other : tid ≠ pid1 := fun eq => by
    change 1 < word.toInt.toNat at low
    have one : word.toInt.toNat = 1 := congrArg Tid.val eq
    omega
  obtain ⟨pre,e,post,c,split,called,who,nr,res,only⟩ := r.origin
  obtain ⟨_,prior⟩ := inv_at inv split
  have born := Sub.MTruncate.forkPresent (Src := SourceFacts) (fun fs => fs.machine) prior
    (src_at src split) (step_at inv split) called who nr res r.positive
  exact present_suffix inv src split other born (fun y mem c hit pid eq => noWait (eq ▸ only y mem c hit pid))

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
