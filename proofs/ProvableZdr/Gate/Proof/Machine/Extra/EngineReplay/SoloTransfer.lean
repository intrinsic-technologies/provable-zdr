import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRaw
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.Fields.MasksAction

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A transfer can temporarily park the caller on a pipe. Its saved wait is
visible after syscall completion, where the live prefix excludes it. -/
def SoloTransfer (tid : Tid) (k : KernelData) : Prop :=
  SoloRaw tid k ∨ ∃ t e w, k.current = some tid ∧ k.task? tid = some t ∧ t.phase = .blocked e w

theorem SoloTransfer.quiet {tid k u} (h : SoloTransfer tid k) (q : Quiet k u) : SoloTransfer tid u := by
  rcases h with held | ⟨t,e,w,sel,row,phase⟩
  · exact .inl (held.quiet q)
  · exact .inr ⟨t,e,w,q.current.trans sel,by simpa only [KernelData.task?,q.tasks] using row,phase⟩

theorem SoloTransfer.memory {tid k u} (h : SoloTransfer tid k) (m : Procs.MemoryFrame k u) : SoloTransfer tid u := by
  rcases h with held | blocked
  · exact .inl (held.memory m)
  · cases m; exact .inr blocked

theorem SoloTransfer.block {tid} (w : Wait) :
    Files.WriteActions.KernelKeeps (SoloTransfer tid) (Syscalls.block w) := by
  intro c last out held ran
  obtain ⟨_,id,t,e,sel,row,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  have who : id = tid := held.elim (fun h => (h.1.1.owner _ _ row).1)
    (fun ⟨_,_,_,same,_,_⟩ => Option.some.inj (sel.symm.trans same))
  subst id
  rw [eq]
  exact .inr ⟨_,e,w,sel,by rw [task?_setTask,ite_eq_left rfl],rfl⟩

/-- Physical blocked completions retain the parked phase, including the
pending-exec selection branch and the ordinary rseq scheduling refresh. -/
private theorem blockedObserved {s u tid r es t e w} (out : r.outcome = Outcome.blocked)
    (row : r.kernel.task? tid = some t) (phase : t.phase = .blocked e w)
    (step : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? tid).map Task.phase = some (.blocked e w) := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
  split at step <;> try contradiction
  split at step
  · cases step; exact (congrArg (Option.map Task.phase) row).trans (congrArg some phase)
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    change ((Rseq.scheduleRefreshFor r.kernel tid).task? tid).map Task.phase = _
    simp [Rseq.scheduleRefreshFor,task?_modifyTask,row,Rseq.scheduleRefresh,phase]

theorem soloCompleteTransfer {s u tid es} {r : Syscalls.Result} (raw : SoloTransfer tid r.kernel)
    (shape : Walk.NoRestore r.outcome) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (clean : NoHiddenCompletions u) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloFacts tid u.external := by
  rcases raw with held | ⟨t,e,w,sel,row,phase⟩
  · cases out : r.outcome with
    | returns v =>
      exact soloCompleteReturn ordinary held.1 (fun c => SoloNonSocket.terminal held.2 (TaskAt.lookup c.toTaskAt)) out live step
    | exits => rw [(completeSyscall_exits out step).1]; exact held.1
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | blocked =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
      split at step <;> try contradiction
      split at step
      · cases step; exact ⟨⟨held.1.1.owner,held.1.1.group⟩,held.1.2.1,held.1.2.2⟩
      · split at step <;> try contradiction
        rename_i task hit
        have ok := held.1.2.1 tid _ hit
        contradiction
  · have pending : r.kernel.pendingSyscall? tid = none := by
      cases found : r.kernel.pendingSyscall? tid with
      | none => rfl
      | some c =>
        obtain ⟨_,atTask,call⟩ := pendingSyscall_lookup c
        cases Option.some.inj (row.symm.trans atTask)
        rw [phase] at call; contradiction
    cases out : r.outcome with
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | exits =>
      simp [Engine.completeSyscall,Rseq.guardTransition,out,row,phase,Task.exitWork,sel] at step
      split at step <;> contradiction
    | returns v =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,pending] at step
      -- lean-x86: a returned restart code is one of two gaps.
      have gaps : ∀ (c : Prop) [Decidable c] (a b) (x : KernelState) (y : List Event),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next x y := by
        intro c _ a b x y
        split <;> nofun
      repeat' (split at step <;> try contradiction)
      all_goals exact (gaps _ _ _ _ _ step).elim
    | blocked =>
      obtain ⟨after,found,wait⟩ := Option.map_eq_some_iff.mp (blockedObserved out row phase step)
      exact ((clean tid after found).2.1 _ _ wait).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay
