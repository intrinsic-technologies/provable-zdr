import ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Contracts.Cleanup.ReturnedWait

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

private theorem TaskBound.of_present {h u tid child} (mi : MachineInv u)
    (tracked : outstandingChild h = some tid) (other : tid ≠ pid1)
    (present : u.external.task? tid = some child) : TaskBound h u := by
  obtain ⟨index,facts⟩ := mi.procs
  have unique {t task} (diff : t ≠ pid1) (found : u.external.task? t = some task) : some t = index :=
    (facts.domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left diff
  intro t task diff found
  exact tracked.trans ((unique other present).trans (unique diff found).symm)

/-- A negative fork reply only completes the parent; a positive one creates
the particular child named by the observed return. -/
theorem TaskBound.fork {h s w u answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (target : MachineInv u) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es) :
    TaskBound (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  let args := Engine.syscallArguments call.entry.context
  obtain ⟨v,last,returned,raw,seen,bounds,post⟩ := fork_return_rows inv mi pending nr step
  change e.call = some ⟨pid1,57,args,some v.toInt⟩ at seen
  rcases bounds with neg | ⟨lo,hi⟩
  · have sameKernel := fork_nonpositive_keeps_kernel call.selected (Int.le_of_lt neg) raw
    obtain ⟨_,facts⟩ := mi.procs
    intro t task other found
    simp only [post,task?_setTask,Ne.symm other,↓reduceIte,sameKernel] at found
    have impossible := (facts.fork call pending nr).task t
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    exact nomatch impossible.resolve_left other
  · let tid : Tid := ⟨v.toInt.toNat⟩
    have eq : Int.ofNat tid.val = v.toInt := Int.toNat_of_nonneg (by omega)
    have pos : 0 < v.toInt := by omega
    obtain ⟨child,_,_,found,_⟩ := (forkCopies_of_reply (tid := tid) inv mi pending nr step (eq ▸ seen)).tables
    have other : tid ≠ pid1 := by
      intro same
      have equal : tid.val = 1 := congrArg Tid.val same
      rw [equal] at eq
      exact (Int.ne_of_lt lo) eq
    apply TaskBound.of_present target _ other found
    rw [outstandingChild_snoc]
    change childAfter (outstandingChild h) e = some tid
    simp [childAfter,seen,pos,tid]

/-- A wait reply which returns the tracked child removes it from both physical
tables. Its saved entry supplies the null rusage pointer required by wait4. -/
theorem TaskBound.collected_reply {h s w u answers es c tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (tracked : outstandingChild h = some tid)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (owner : c.tid = pid1) (nr : c.nr = 61) (value : c.result = some (Int.ofNat tid.val))
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (flags : c.args.arg3 = 0) :
    TaskBound (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨actor,num,raw,rval⟩ := c
  change actor = pid1 at owner
  subst actor
  obtain ⟨ref,_,number,regs,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl seen
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
  obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.pending found phase
  have usage := (row.wait (number.symm.trans nr)).2
  rw [← regs] at usage
  obtain ⟨lo,hi,_⟩ := ChildFds.engine_fork_origin inv tracked
  obtain ⟨_,facts⟩ := mi.procs
  have parent := fun p (get : s.external.process? tid.toProcessId = some p) =>
    facts.parents _ p get (fun eq => by have same : tid.val = 1 := congrArg ProcessId.val eq; omega)
  have alone := Cleanup.returned_wait_reply_domain inv step seen rfl nr (Option.isSome_of_eq_some value)
    (Nat.zero_lt_of_lt lo) hi arg flags usage tracked parent (facts.leaders tid) facts.tasks facts.groups
  intro t task other hit
  have impossible := alone.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit))
  exact nomatch impossible.resolve_left other

/-- Exactly two observations change the history's child index. A collecting
wait names the previous child in both its result and its first argument. -/
theorem changes_child {e : Edge} {old : Option Tid} (change : childAfter old e ≠ old) :
    (∃ args n, e.call = some ⟨pid1,57,args,some n⟩ ∧ 0 < n) ∨
    (∃ tid args, old = some tid ∧ e.call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩ ∧
      args.arg1 = BitVec.ofNat 64 tid.val ∧ args.arg3 = 0) := by
  cases called : e.call with
  | none => simp [childAfter,called] at change
  | some c =>
    obtain ⟨owner,nr,args,result⟩ := c
    by_cases who : owner = pid1
    · subst owner
      simp only [childAfter,called,ne_eq,not_true_eq_false,ite_false] at change
      split at change
      · split at change
        · exact .inl ⟨args,_,rfl,by assumption⟩
        · contradiction
      · cases old with
        | none => contradiction
        | some t =>
          have changedWait {n : Int} (h : (if n = Int.ofNat t.val ∧ args.arg1 = BitVec.ofNat 64 t.val ∧
              args.arg3 = 0 then none else some t) ≠ some t) :
              n = Int.ofNat t.val ∧ args.arg1 = BitVec.ofNat 64 t.val ∧ args.arg3 = 0 := by
            simpa using h
          obtain ⟨same,arg,flags⟩ := changedWait change
          exact .inr ⟨t,args,rfl,by rw [same],arg,flags⟩
      · contradiction
    · simp [childAfter,called,who] at change

/-- Bind the physical task domain of an accepted reply to the history of the
same edge. Only a successful fork or a collecting wait can change its index. -/
theorem TaskBound.reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (target : MachineInv u)
    (step : Engine.step P s (.reply answers) = .next u es) :
    TaskBound (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  by_cases same : childAfter (outstandingChild h) e = outstandingChild h
  · obtain ⟨_,facts⟩ := mi.procs
    let old : Procs.Facts s.external (outstandingChild h) := {facts with domain := inv.endpoint.refined.lifetime.domain}
    have sel : s.external.current ≠ none := by
      intro idle
      have reached : Procs.ReachedFacts s.external (outstandingChild h) := ⟨old,old.noNotification⟩
      rw [reached.idle_reply idle] at step; contradiction
    apply Fields.Procs.reply_facts_with_fork inv mi old sel step
    · intro kept
      apply TaskBound.of_domain
      change ProcessDomain u.external (outstandingChild (h ++ [e]))
      rw [outstandingChild_snoc,same]
      exact kept.domain
    · intro tid r call pending nr _ _
      by_cases who : tid = pid1
      · subst tid
        exact TaskBound.fork inv mi target pending nr step
      · have allowed := mi.childCalls.pending_number who call
        rw [nr] at allowed
        exact absurd allowed (by decide)
  · rcases changes_child same with ⟨args,n,seen,_⟩ | ⟨t,args,tracked,seen,arg,flags⟩
    · obtain ⟨ref,pending,number,_,_⟩ := Contracts.Attempt.call_reply (e := e) rfl seen
      exact TaskBound.fork inv mi target pending (BitVec.toNat_inj.mp number.symm) step
    · exact TaskBound.collected_reply inv mi tracked step seen rfl rfl rfl arg flags

end ProvableZdr.Gate.Proof.Extra.ChildTrack
