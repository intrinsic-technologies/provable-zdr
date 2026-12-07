import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Unread
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.CallLifetime
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ParentHistory
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch Contracts.Reply

private theorem ofGuard {p : Prop} [Decidable p] {v : PUnit}
    (h : (guard p : Option PUnit) = some v) : p := by
  by_cases yes : p
  · exact yes
  · simp [guard, yes] at h

/-- Before collection, no completed read on any reader can appear in the active window.
The observer checks a pipe read's wait status before it updates the attempt. -/
theorem noSinkReadBeforeWait {h s w i q} (inv : Invariant installed h s w) (active : Active h i q)
    (unwaited : q.waited = none) {x} (mem : x ∈ attemptEdges (history h) q) (r sink) :
    sinkRead? r sink x = none := by
  have last := last_all h h.length
  rw [monK_all] at last
  have later := noEarlierNext_of (h := h) active.2 (.inr (Nat.le_of_eq (last i active.1).symm))
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  have pos := (pos_of slot).2
  have win := win_of_edge active.2 later slot
  obtain ⟨idx,lt⟩ := window_active win
  let k := q.beginAt + 1 + j
  let old := (monK h k).attempts[i]
  have atOld : (monK h k).attempts[i]? = some old := Array.getElem?_eq_getElem lt
  have none_ := unwaitedPrefix active.2 unwaited atOld
  cases hit : sinkRead? r sink x with
  | none => rfl
  | some bytes =>
    unfold sinkRead? at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨c,call,_,h1,file,opened,_,h2,returned⟩ := hit
    have guard1 := ofGuard h1
    have guard2 := ofGuard h2
    simp only [Bool.and_eq_true, beq_iff_eq] at guard1 guard2
    obtain ⟨⟨⟨who,nr⟩,_⟩,_⟩ := guard1
    unfold returnedBytes at returned
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at returned
    obtain ⟨n,result,_,gn,_⟩ := returned
    have nonneg := ofGuard gn
    have pipe : file.target = .pipe sink := by
      have test := guard2.1
      cases k : file.target <;> rw [k] at test <;> try contradiction
      exact congrArg OpenTarget.pipe (beq_iff_eq.mp test)
    have waited := KfFields.SinkMonitor.observe_pipe_read idx atOld call who nr opened pipe result
      nonneg (valid_at pos inv.endpoint.monitor)
    simp [none_] at waited

/-- A kill can create a projection on this edge, including one before exec. The new projection
has a valid empty read chain since the parent has not collected the child yet. -/
theorem killAttempts : KillAttempts := by
  intro h s w d u es c n i q f inv step cs nr result row arr _ parent
  let e : Edge := ⟨s,d,u,es⟩
  refine ⟨attempts_of_edit inv cs.active arr ?_,killReadLifetime inv inv.machineInv step cs (.inl nr) parent⟩
  obtain ⟨tid,target,child,pipes,edges,output,drained,setup,failed,killed⟩ :
      ∃ tid, KillTarget e c q tid ∧ (f q).child = q.child ∧ (f q).pipes = q.pipes ∧
      (∀ tr, attemptEdges tr (f q) = attemptEdges tr q) ∧ (f q).output = q.output ∧
      (f q).drained = q.drained ∧ (f q).setupFailed = q.setupFailed ∧
      (f q).parentFailed = q.parentFailed ∧ (f q).kill = some n := by
    cases row with
    | deadline t _ _ _ => exact ⟨_,t,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl⟩
    | cleanup t _ => exact ⟨_,t,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl⟩
  have window : attemptEdges (history (h ++ [e])) (f q) = attemptEdges (history h) q ++ [e] :=
    (edges _).trans (active_edges inv cs.active)
  obtain ⟨_,empty,open_⟩ := (unreadAt h).row i q cs.active.2 target.unwaited
  have notRead (r sink) (x) (member : x ∈ attemptEdges (history (h ++ [e])) (f q)) : sinkRead? r sink x = none := by
    rw [window] at member
    rcases List.mem_append.mp member with old | last
    · exact noSinkReadBeforeWait inv cs.active target.unwaited old r sink
    · obtain rfl := List.mem_singleton.mp last; exact sinkRead_none cs.call (.inl (by omega)) r sink
  have reads (r sink) : drainReads (history (h ++ [e])) (f q) r sink = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨x,j⟩ mem
    have inside := List.fst_mem_of_mem_zipIdx mem
    simp [notRead r sink x inside]
  have reader : ∀ sink, (f q).pipes[1]? = some sink → ∃ r, OutputReader (history (h ++ [e])) (f q) sink r := by
    intro sink found
    rw [pipes] at found
    obtain ⟨r,origin⟩ := reader_append (e := e) inv cs.active found
    exact ⟨r,⟨edges _ ▸ origin.birth⟩⟩
  refine ⟨reader,?_,?_,?_⟩
  · intro run proj
    have sink : (f q).pipes[1]? = some run.sink := by
      unfold childProjection at proj
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at proj
      obtain ⟨_,_,_,_,_,atSink,h⟩ := proj
      split at h
      · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨_,_,rfl⟩ := h; exact atSink
      · cases h; exact atSink
    obtain ⟨r,origin⟩ := reader run.sink sink
    refine ⟨r,origin,?_,?_,?_,?_,?_⟩
    · intro x mem a bytes _ read
      rw [notRead _ _ _ mem] at read; contradiction
    · intro j bytes mem; rw [reads] at mem; contradiction
    · rw [reads]; exact .nil _
    · rw [output,empty,reads]; rfl
    · rw [drained,open_]; exact nofun
  · rw [drained,open_]; exact nofun
  · rw [edges]
    have old := processAppend inv cs (by omega)
    constructor
    · rw [child]; exact old.child
    · rw [setup,child]; exact old.prepareFailed
    · rw [failed,setup,child]; exact old.forkFailed
    · intro k atK
      cases Option.some.inj (killed.symm.trans atK)
      refine ⟨tid,child.trans target.child,e,?_,c,cs.call,cs.tid,nr,target.target,target.signal,result⟩
      rw [active_edges inv cs.active]; exact List.mem_append_right _ (List.mem_singleton_self _)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
