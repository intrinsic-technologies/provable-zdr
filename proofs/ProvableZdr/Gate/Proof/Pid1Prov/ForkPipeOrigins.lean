import ProvableZdr.Gate.Proof.Pid1Prov.PrepFork
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude Launch CallSetup

/-- A completed pipe2 that appended slot n of this attempt. The old record
contains exactly the earlier slots, in their original order. -/
structure PipeAllocationAt (pre : List Edge) (e : Edge) (i n : Nat) (q : Spec.Gate.Attempt) (id : PipeId) : Prop where
  record : ∃ old c, (monAt installed pre).active = some i ∧ (monAt installed pre).attempts[i]? = some old ∧
    old.beginAt = q.beginAt ∧ old.pipes.size = n ∧ (∀ j < n, old.pipes[j]? = q.pipes[j]?) ∧
    e.call = some c ∧ c.tid = pid1 ∧ c.nr = 293 ∧ createdPipe e c = some id ∧
    ∃ afterQ, (monAt installed (pre ++ [e])).attempts[i]? = some afterQ ∧ afterQ.pipes = old.pipes.push id

private theorem PipeAllocationAt.keep {h e i n q r id} (old : PipeAllocationAt h e i n q id)
    (beginAt : r.beginAt = q.beginAt) (earlier : ∀ j < n, r.pipes[j]? = q.pipes[j]?) :
    PipeAllocationAt h e i n r id := by
  obtain ⟨before,c,active,record,beg,size,«slots»,more⟩ := old.record
  exact ⟨before,c,active,record,beg.trans beginAt.symm,size,fun j lt => («slots» j lt).trans (earlier j lt).symm,more⟩

private theorem historyStep {h s w e} (inv : Invariant installed (h ++ [e]) s w) :
    StepEvo e (monAt installed h) (observe installed (monAt installed h) e) := by
  have step := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory ProvableZdr.Gate.Proof.Launch.stepEvo_at)
    installed (h ++ [e]) inv.endpoint.monitor (fun j lt => send82Quiet_of_invariant inv j (Nat.le_of_lt lt))
    (k := h.length) (e := e) (by simp)
  simpa using step

/-- A noninitial pipe slot of an archived attempt has a concrete creation
edge with the preceding slots still in the same active record. -/
theorem allocationOrigin_of_table {h s w i q n id} (inv : Invariant installed h s w)
    (record : (monAt installed h).attempts[i]? = some q) (later : 0 < n) (slot : q.pipes[n]? = some id) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ PipeAllocationAt pre e i n q id := by
  have reached := inv.reached
  induction reached generalizing w q with
  | boot _ _ => simp [monAt,monitor] at record
  | @snoc h s d u es _ ran ih =>
    let e : Edge := ⟨s,d,u,es⟩
    let a := monAt installed h
    let b := observe installed a e
    have evo := historyStep (e := e) inv
    have found : b.attempts[i]? = some q := by simpa [monAt,monitor,List.foldl_append,e,b,a] using record
    have prior : ∃ v, Invariant installed h s v := by
      obtain ⟨v,arch⟩ := inv.prefix h.length e (by simp [e])
      exact ⟨v,by simpa [e] using arch⟩
    obtain ⟨v,oldInv⟩ := prior
    have prev {old : Spec.Gate.Attempt} (oldAt : a.attempts[i]? = some old) (beg : q.beginAt = old.beginAt)
        (vals : ∀ j ≤ n, q.pipes[j]? = old.pipes[j]?) : ∃ pre x tail, h ++ [e] = pre ++ x :: tail ∧ PipeAllocationAt pre x i n q id := by
      obtain ⟨pre,x,body,cut,push⟩ := ih oldInv oldAt ((vals _ (Nat.le_refl _)).symm.trans slot)
      exact ⟨pre,x,body ++ [e],by simp [cut],push.keep beg (fun j small => vals _ (Nat.le_of_lt small))⟩
    by_cases fresh : a.attempts.size ≤ i
    · have small := (evo.pushed i q fresh found).2.2.2
      have gt := (Array.getElem?_eq_some_iff.mp slot).1
      omega
    · have small : i < a.attempts.size := Nat.lt_of_not_ge fresh
      let old := a.attempts[i]
      have oldAt : a.attempts[i]? = some old := Array.getElem?_eq_getElem small
      by_cases active : a.active = some i
      · obtain ⟨afterQ,atQ,beg,_,_,_,_,_,_,_,change⟩ := evo.active_evo i old active oldAt
        cases Option.some.inj (atQ.symm.trans found)
        rcases change with eq | ⟨_,_,c,p,call,tid,nr,created,eq⟩
        · exact prev oldAt beg (fun _ _ => eq ▸ rfl)
        · have len := (Array.getElem?_eq_some_iff.mp slot).1
          rw [eq,Array.size_push] at len
          by_cases before : n < old.pipes.size
          · exact prev oldAt beg (fun j le => by rw [eq,Array.getElem?_push,ite_eq_right (by omega)])
          · have last : n = old.pipes.size := by omega
            rw [eq,last,Array.getElem?_push,ite_eq_left rfl] at slot
            obtain rfl := Option.some.inj slot
            refine ⟨h,e,[],rfl,⟨old,c,active,oldAt,beg.symm,last.symm,?_,call,tid,nr,created,_,?_,eq⟩⟩
            · intro j lt
              rw [eq,Array.getElem?_push,ite_eq_right (by omega)]
            · simpa [monAt,monitor,List.foldl_append,b,a] using found
      · have same := evo.inactive_eq i active (Nat.lt_of_not_ge fresh)
        have ident : q = old := Option.some.inj (found.symm.trans (same.trans oldAt))
        exact prev oldAt (congrArg (·.beginAt) ident) (fun _ _ => ident ▸ rfl)

/-- At the pending fork, the successful output and status allocations occurred
in this order. Both source records refer to the same attempt and request as
the pending fork, including the pipe ID in slot zero. -/
theorem orderedPipeAllocations_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q input output status req weights, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧
      q.pipes[2]? = some status ∧ ChildFds.ForkRequest h i req weights ∧
      ∃ pre out mid st tail, h = pre ++ out :: (mid ++ st :: tail) ∧
        PipeAllocationAt pre out i 1 q output ∧ PipeAllocationAt (pre ++ out :: mid) st i 2 q status := by
  obtain ⟨i,q,input,output,status,req,weights,active,rec,first,second,third,request,_⟩ :=
    sampledChannels_at_fork inv src pending nr
  obtain ⟨before,st,rest,cut,birth⟩ := allocationOrigin_of_table inv rec (by decide : 0 < 2) third
  obtain ⟨old,c,_,oldAt,beg,_,«slots»,_⟩ := birth.record
  obtain ⟨v,arch⟩ := inv.prefix before.length st (by simp [cut])
  have prior : Invariant installed before st.before v := by simpa [cut] using arch
  obtain ⟨pre,out,mid,split,earlier⟩ :=
    allocationOrigin_of_table prior oldAt (by decide : 0 < 1) ((«slots» 1 (by decide)).trans second)
  exact ⟨i,q,input,output,status,req,weights,active,rec,first,second,third,request,
    pre,out,mid,st,rest,by simp [cut,split],earlier.keep beg.symm (fun j lt => («slots» j (by omega)).symm),split ▸ birth⟩

/-- The descriptor number read from the first four copied bytes and the open
description whose target supplied the recorded pipe identity. -/
theorem PipeAllocationAt.descriptor {h e i n q id} (origin : PipeAllocationAt h e i n q id) :
    ∃ c bytes file, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 293 ∧ c.result = some 0 ∧
      memory e.after pid1 c.args.arg1.toNat 4 = some bytes ∧
      descriptorFile? e.after pid1 (little bytes) = some file ∧ file.target = .pipe id := by
  obtain ⟨_,c,_,_,_,_,_,seen,tid,nr,created,_⟩ := origin.record
  unfold createdPipe at created
  by_cases ok : c.result = some 0
  · simp only [nr,ok,beq_self_eq_true,Bool.and_self,guard,↓reduceIte,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some,tid,Option.bind_eq_some_iff] at created
    obtain ⟨bytes,read,file,opened,target⟩ := created
    cases atPipe : file.target <;> rw [atPipe] at target <;> try cases target
    exact ⟨c,bytes,file,seen,tid,nr,ok,read,opened,atPipe⟩
  · simp [nr,ok,guard,failure,Alternative.failure] at created

end ProvableZdr.Gate.Proof.Pid1Prov
