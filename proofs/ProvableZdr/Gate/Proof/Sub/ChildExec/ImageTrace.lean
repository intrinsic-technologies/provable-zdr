import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageChildReply

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

private theorem born_positions {pre f tid p} (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) : Positions f.after tid [] := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have pc := (src.extra.pendingFork _ _ row phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  change At _ _ [] _ (place call.entry.returnPoint.rip.toNat)
  rw [pc]
  exact Seen.nil

/-- Actual kernel replies and physical child instructions determine the entire
ordered setter history, from a positive fork to any surviving setup point. -/
theorem positions_along {h s w pre f tail tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (inside : ¬ Outside s tid) : Positions s tid tail := by
  obtain ⟨_,forkSrc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have atBirth := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.LimitTrace
    ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords.born_rows) forkSrc birth
  refine (setup_history inv src other spill engine cut birth live walk inside
    (fun xs v => Positions v tid xs ∧ LimitWords.Rows v tid) ⟨born_positions forkSrc birth,atBirth⟩ ?_).1
  intro xs k n v e before facts index prior next frame clean held _ ran old
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨pos,rows⟩ := old
  constructor
  · by_cases own : ∃ a, d = .reply a ∧ (s.external.pendingSyscall? tid).isSome = true
    · obtain ⟨a,rfl,ready⟩ := own
      obtain ⟨call,pending⟩ := Option.isSome_iff_exists.mp ready
      exact child_reply_position before facts other index prior next frame clean held pos rows call pending ran
    · apply quiet_position before facts other index prior next frame clean held pos _ ran
      intro a eq
      cases found : s.external.pendingSyscall? tid with
      | none => rfl
      | some call => exact (own ⟨a,eq,Option.isSome_of_eq_some found⟩).elim
  · intro r shown
    rcases setup_action before facts other index prior next ⟨r,shown⟩ frame held ran with ⟨i,eq,ref⟩ | ⟨same,bytes⟩ | ⟨_,ker⟩
    · exact LimitWords.self_run_rows frame held ref rows (eq ▸ ran) r shown
    · exact (rows _ (same ▸ shown)).reads bytes
    · exact rows.kernel held ker clean r shown

/-- The unique physical caller of the pending exec has completed both
credential setters and all five exact resource-limit setters in order. -/
theorem seen_at_exec {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    {pre f tail p} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid)
    (walk : Walk rules tid p f.after tail (.setup 3) s) : Seen tid tail setters := by
  have other : tid ≠ pid1 := fun h => (by decide : ¬ 1 < pid1.val) (h ▸ birth.2.1)
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have inside := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace
    ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig.inside_of_resume) src.machine other walk.last saved
  have positions := positions_along inv src other spill engine cut birth live walk inside
  have frame := (SetupFrame.along_of_exec inv src other spill engine CompleteNoGrowthProof.execNoGrowth
    (OutsideFrame.outsideKept_of ReplyFrames.replyTaskFrame_closed ExitFrames.exitFrame) cut birth live walk).resolve_left inside
  have ip := (pending_post .exec rfl walk.last frame.saved.dupNumber call (by rw [nr]; rfl)).2.1
  obtain ⟨k,which,_,good⟩ := pending_history .exec rfl call ip positions
  have eq := (by decide +kernel : ∀ i : Index, service i = .exec → i = 7) _ which
  subst k; exact good

theorem ordered_at_exec {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59) :
    OrderedDropsAtExec h s tid ∧ LimitRowsAtExec h s tid := by
  constructor
  · intro pre f tail p cut birth live walk
    exact (seen_at_exec inv src spill engine call nr cut birth live walk).drops
  · intro pre f tail p cut birth live walk
    exact (seen_at_exec inv src spill engine call nr cut birth live walk).limitRows

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
