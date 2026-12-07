import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOperandStep

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

private theorem birth_rows {pre f tid p w} (inv : Invariant installed pre f.before w)
    (birth : Birth pre f tid p) : OperandRows f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have pc := (inv.sourceFacts.extra.pendingFork _ _ row phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  apply OperandRow.inactive
  change call.entry.returnPoint.rip.toNat ∉ _
  rw [pc]; decide +kernel

/-- A live child at the end of its own fork/setup walk has the operand row in
its actual saved context. Each historical load reads the two proven CONFIG words. -/
theorem operands_along {h s w pre f tail tid p j} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s)
    (endResume : ∃ r, taskResume? s tid = some r) : OperandRows s tid := by
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing h w j with
  | born initial =>
    obtain ⟨⟨_,prior⟩,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv inv.sourceFacts cut
    exact birth_rows prior birth
  | @step xs a b e prior ran change held ih =>
    subst b
    cases a with
    | setup k =>
      have hist : h = ((pre ++ [f]) ++ xs) ++ e :: [] := by simp [cut]
      obtain ⟨⟨_,before⟩,src⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv inv.sourceFacts hist
      have childLive : ∀ i ≤ xs.length, outstandingChild ((pre ++ [f]) ++ xs.take i) = some tid := by
        intro i hi
        have bound : i ≤ (xs ++ [e]).length := by simp; omega
        simpa only [List.take_append_of_le_length hi] using live i bound
      obtain ⟨r,atEnd⟩ := endResume
      obtain ⟨r0,atStart⟩ := SetupFrames.setup_resumes_closed inv cut (past := xs) (rest := []) rfl birth live
        ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace
          ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig.live_of_resume) atEnd)
      have bs := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace
        ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig.inside_of_resume) src.machine other prior.last atStart
      have us := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace
        ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig.inside_of_resume) inv.sourceFacts.machine other held atEnd
      have short : (pre ++ [f]) ++ xs = pre ++ f :: xs := by simp
      have frame := SetupFrame.along_uninterrupted_of_exec before src other
        (ForkWordSrc.of_row (Sub.Kept.configSpill_at_fork Pid1Prov.outputSpill))
        (ForkWordSrc.of_row (Sub.Kept.engineWord_at_fork Pid1Prov.outputSpill))
        CompleteNoGrowthProof.execNoGrowth
        (OutsideFrame.outsideKept_of ReplyFrames.replyTaskFrame_closed ExitFrames.exitFrame)
        short birth childLive prior
      have atSource := frame.resolve_left bs
      have tracked := childLive xs.length (Nat.le_refl _)
      rw [List.take_length] at tracked
      exact step_args before other tracked bs us atSource.1 prior.last atSource.2
        (ih before short childLive ⟨r0,atStart⟩ (j := k) rfl)
        (ids_along before other short birth childLive prior ⟨r0,atStart⟩) ran
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

/-- A pending setresuid or setresgid on the selected setup walk decodes to
(real,effective,saved) = (65534,65534,65534), for the syscall's actual caller. -/
theorem packet_along {h s w pre f tail tid p j} (inv : Invariant installed h s w) (other : tid ≠ pid1)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (kind : Setresid.Kind)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = setresNumber kind) :
    Setresid.Arguments.decode (Engine.syscallArguments call.entry.context) = dropIds := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have shown : taskResume? s tid = some (entryView call.entry) := by simp [taskResume?,entryView,found,phase]
  exact (operands_along inv other cut birth live walk ⟨_,shown⟩).pending kind inv.sourceFacts.machine other walk.last
    (SetupFrames.setup_gate inv.sourceFacts.machine other walk.last.2 shown) call number

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
