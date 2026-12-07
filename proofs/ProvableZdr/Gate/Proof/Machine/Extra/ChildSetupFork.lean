import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkDomain
import ProvableZdr.Gate.Proof.Machine.Extra.ForkStack

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Initialize the entire pre-exec setup component at a PID-1 fork reply.
A failed fork preserves the child-free task table. On success the target
domain singles out the child returned by this fork, whose first row uses
the saved entry, copied descriptors and the three measured memory words. -/
theorem childSetup_fork_reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (target : MachineInv u) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (source : PendingForkAt s)
    {call : KernelData.PendingSyscall s.external pid1} (ref : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) (step : Engine.step P s (.reply answers) = .next u es)
    (fork_child_bytes : ∀ {tid : Tid} {args}, (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩ → 1 < tid.val →
      ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
        ∀ j < n, taskByte u tid (a+j) = taskByte s pid1 (a+j)) : ChildSetup u := by
  obtain ⟨v,last,returned,raw,seen,bounds,post⟩ := fork_return_rows inv mi ref nr step
  intro t r other _ saved
  obtain ⟨task,found⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
  rcases bounds with neg | ⟨lo,_⟩
  · have sameKernel := fork_nonpositive_keeps_kernel call.selected (Int.le_of_lt neg) raw
    simp only [post,task?_setTask,Ne.symm other,↓reduceIte,sameKernel] at found
    obtain ⟨_,facts⟩ := mi.procs
    have alone := (facts.fork call ref nr).task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    exact nomatch alone.resolve_left other
  · let tid : Tid := ⟨v.toInt.toNat⟩
    have id : Int.ofNat tid.val = v.toInt := Int.toNat_of_nonneg (by omega)
    have positive : 0 < v.toInt := by omega
    have born := forkCopies_of_reply (tid := tid) inv mi ref nr step (id ▸ seen)
    have bound := TaskBound.fork inv mi target ref nr step t task other found
    rw [outstandingChild_snoc] at bound
    have indexed : childAfter (outstandingChild h) ⟨s,.reply answers,u,es⟩ = some tid := by
      simp [childAfter,seen,positive,tid]
    have same : t = tid := Option.some.inj (bound.symm.trans indexed)
    subst t
    obtain ⟨table,ready⟩ := born.setupZero source nr (pending_fork_stack inv mi past machines call nr)
      (ForkHistory.forkPendingStatuses_of_prior inv mi machines call nr) (fork_child_bytes (id ▸ seen) born.bounds.1)
    exact ⟨0,table,.inl (ready r saved)⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
