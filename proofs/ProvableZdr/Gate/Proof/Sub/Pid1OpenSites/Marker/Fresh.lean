import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Fork
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

/-! # `GateContract.marker_excludes_exec.fresh`: the status pipe is empty right after the fork

`fresh_of facts walk`: the conclusion of `GateContract.marker_excludes_exec.fresh` from the hypotheses
of that case that it uses (`index` is the case's `e.index`). The proof:

* the observed positive fork of PID 1 is a reply to its pending fork
  (`fork_observation_origin`; a blocked PID 1 has no fork entry);
* at that pending fork the active attempt is `i` and its record has `q`'s pipes: the window of
  `Launch.attempt_fork_window` (active at `base ++ prior`, pipes `q.pipes` right after the fork),
  and the fork edge keeps the record's pipes (`Launch.StepEvo.active_evo`, `57 ≠ 293`);
* the status pipe is empty at the pending fork (`statusEmpty_at_pendingFork`, from `walk`);
* the fork shares the pipes (`Extra.ChildTrack.ForkCopies.pipeState`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser CallSetup

/-- **`marker_excludes_exec.fresh`** from the status-pipe walk to the input close. -/
theorem fresh_of (facts : NoChild.Facts) (walk : StatusEmptyAtClose) {tr : Trace} {i : Nat}
    {q : Spec.Gate.Attempt} {tid : Tid} {prior suffix : List Edge} {fork : Edge} {c : Call} {status : PipeId} {n : Nat}
    {base : List Edge} {forkCursor : Cursor}
    (index : (monAt installed tr.edges).attempts[i]? = some q)
    (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status)
    (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges))) :
    Llama2c.pipeBytes fork.after status = [] := by
  have mi : MachineInv fork.before := (facts forkInv).machine
  have seen : fork.call = some ⟨pid1,57,c.args,some (Int.ofNat tid.val)⟩ := by
    rw [call]
    cases c with
    | mk ct cn ca cr =>
      simp only at who forkNr childPid
      subst who forkNr childPid
      rfl
  rcases fork_observation_origin call who forkNr with ⟨answers,choice,ref,refPending,refNr⟩ |
    ⟨_,_,_,_,_,found,blocked,nr'⟩
  case inr => exact (mi.pid1Ctx.blocked_number found blocked nr').elim
  have nr57 : Engine.syscallNumber ref.entry.context = 57 := BitVec.toNat_inj.mp refNr
  -- The active attempt and its record at the pending fork.
  obtain ⟨_,_,_,_,window,_,after⟩ :=
    Launch.attempt_fork_window installed tr hvalid hsq index cut call who forkNr childPid (by omega)
  have nonempty : 0 < (attemptEdges tr q).length := by
    rw [cut]; simp only [List.length_append, List.length_cons]; omega
  have baseLen : base.length = q.beginAt + 1 := by
    unfold attemptEdges at nonempty
    rw [base_def, n_def]
    simp only [List.length_take, List.length_drop] at nonempty ⊢
    omega
  have lenBP : (base ++ prior).length = q.beginAt + 1 + prior.length := by
    simp [baseLen]
  have takeBP' : tr.edges.take (base ++ prior).length = base ++ prior := by
    rw [hist]; exact List.take_append_length
  have takeBP : tr.edges.take (q.beginAt + 1 + prior.length) = base ++ prior := by
    rw [← lenBP]; exact takeBP'
  have takeBPF : tr.edges.take (q.beginAt + 1 + prior.length + 1 + 0) = base ++ prior ++ [fork] := by
    have eq : base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges) =
        (base ++ prior ++ [fork]) ++ (suffix ++ List.drop n tr.edges) := by simp
    have len : q.beginAt + 1 + prior.length + 1 + 0 = (base ++ prior ++ [fork]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, baseLen] <;> omega
    rw [len, hist, eq]; exact List.take_append_length
  obtain ⟨act,qOld,recOld,_⟩ := window prior.length (by omega)
  rw [takeBP] at act recOld
  obtain ⟨qk,recK,pipesK,_⟩ := after 0 (Nat.zero_le _)
  rw [takeBPF] at recK
  have hk : tr.edges[(base ++ prior).length]? = some fork := by
    rw [hist]; simp
  have evo := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory ProvableZdr.Gate.Proof.Launch.stepEvo_at)
    installed tr.edges hvalid hsq hk
  rw [takeBP'] at evo
  obtain ⟨q',atQ',_,_,_,_,_,_,_,_,change⟩ := evo.active_evo i qOld act recOld
  have recK' : (observe installed (monAt installed (base ++ prior)) fork).attempts[i]? = some qk := by
    simpa [monAt, monitor, List.foldl_append] using recK
  obtain rfl := Option.some.inj (atQ'.symm.trans recK')
  have pipesOld : qOld.pipes = q.pipes := by
    rcases change with same | ⟨_,_,c',_,seen',_,nr',_,_⟩
    · exact same.symm.trans pipesK
    · rw [call] at seen'
      cases seen'
      exact absurd (forkNr.symm.trans nr') (by decide)
  have slot : qOld.pipes[2]? = some status := by rw [pipesOld]; exact pipe
  -- Empty at the pending fork, and shared by the fork.
  have before := statusEmpty_at_pendingFork facts walk forkInv refPending nr57 act recOld slot
  have step : Engine.step P fork.before (.reply answers) = .next fork.after fork.events := choice ▸ forkStep
  have obs : (Edge.mk fork.before (.reply answers) fork.after fork.events).call =
      some ⟨pid1,57,c.args,some (Int.ofNat tid.val)⟩ := by
    rw [← choice]; exact seen
  have copy := Extra.ChildTrack.forkCopies_of_reply forkInv mi refPending nr57 step obs
  rw [(copy.pipeState status).2.2]
  exact before

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
