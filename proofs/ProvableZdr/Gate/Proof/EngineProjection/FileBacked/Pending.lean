import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.History
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Complete
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.WriteReply
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.ReadReply
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Open
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Memory

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.EngineReplay

private theorem completeIO {s u tid es} {r : Syscalls.Result} (raw : SoloTransfer tid r.kernel)
    (layout : r.outcome ≠ .exits → KernelLayout r.kernel)
    (shape : Walk.NoRestore r.outcome) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (clean : NoHiddenCompletions u) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : LiveLayout tid u.external := by
  rcases raw with held | ⟨t,e,w,sel,row,phase⟩
  · cases out : r.outcome with
    | returns v => exact (completeReturn ordinary held (layout (by simp [out])) out live step).live
    | exits => exact completeExit out step
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | blocked =>
      have before := layout (by simp [out])
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
      split at step <;> try contradiction
      split at step
      · cases step; exact before.live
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
    | exits => exact completeExit out step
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
      obtain ⟨after,found,wait⟩ := Option.map_eq_some_iff.mp ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTransfer
        ProvableZdr.Gate.Proof.Extra.EngineReplay.blockedObserved) out row phase step)
      exact ((clean tid after found).2.1 _ _ wait).elim

/-- Only the file mapping needs to read the post-step mapped-inode contract. -/
def MmapLayout (loaded : KernelState) (tid : Tid) : Prop :=
  ∀ {s ans u es pre} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    (Engine.syscallNumber call.entry.context) = 9 →
    Llama2c.mmapOk (Engine.syscallArguments call.entry.context) = true →
    KernelLayout s.external → SoloRaw tid r.kernel → (∃ v, r.outcome = .returns v) →
    Syscalls.execute s.external 9 (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → LiveLayout tid u.external

theorem pendingLayout {loaded tid} (safe : Llama2c.PrefixSafe loaded tid soloPorts)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (mmap : MmapLayout loaded tid) : PendingLayout loaded tid := by
  intro s ans u es pre call r facts hist prior ok layout pending ran done_ step live
  let nr := Engine.syscallNumber call.entry.context
  let args := Engine.syscallArguments call.entry.context
  change Llama2c.argsOk nr.toNat args = true at ok
  change Syscalls.execute s.external nr args ans _ = .ok r at ran
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist prior
  have base : SoloRaw tid s.external := ⟨facts,files.nonSocket⟩
  obtain read | write | exit | other := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloNumbers) ok
  · obtain ⟨after,shape⟩ := SoloIO.readReply base files call.selected read ran
    exact completeIO after (readReply layout files call.selected read ran) shape ordinary
      (safe_after_decision safe hist prior step).completions live done_
  · obtain ⟨after,shape⟩ := SoloIO.writeReply safe hist prior base ordinary call.selected write ran
    exact completeIO after (writeReply safe hist prior layout base ordinary call write ran) shape ordinary
      (safe_after_decision safe hist prior step).completions live done_
  · rw [exit] at ran
    exact completeExit (soloExitGroup base ordinary ran).2 done_
  · have raw : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
      rcases other with eq | eq | eq | ⟨eq,option⟩ | basic
      · exact soloOpen base (eq ▸ ran)
      · exact soloClose base (eq ▸ ran)
      · exact soloIoctl base files call.selected (eq ▸ ran)
      · exact soloArch base call option (eq ▸ ran)
      · exact soloBasicReply base basic ran
    obtain ⟨after,v,returned⟩ := raw
    by_cases nine : nr = 9
    · rw [nine] at ok ran
      exact mmap call r hist prior nine ok layout after ⟨v,returned⟩ ran done_ step live
    apply KernelLayout.live
    apply completeReturn ordinary after _ returned live done_
    rcases other with eq | eq | eq | ⟨eq,option⟩ | eq | eq | eq | eq | eq | eq
    · rw [eq] at ok ran; exact openReply layout (beq_iff_eq.mp ok) ran
    · exact closeReply layout files call.selected (eq ▸ ran)
    · exact ioctlReply layout files call.selected (eq ▸ ran) (by simp [returned])
    · exact archReply layout call option (eq ▸ ran)
    · exact seekReply layout (eq ▸ ran)
    · contradiction
    · exact memoryReply layout (.inl eq) ran
    · exact memoryReply layout (.inr (.inl eq)) ran
    · exact memoryReply layout (.inr (.inr eq)) ran
    · exact tidReply layout (eq ▸ ran)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
