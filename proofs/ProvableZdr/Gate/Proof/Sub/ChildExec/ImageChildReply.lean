import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageReply

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation.ExecReplyPathProof

private theorem dup_position {s u tid p j xs answers es}
    (held : Holds rules tid p (.setup j) s) (ker : KernelPath s u tid)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 33) :
    Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have ip := (pending_dup_registers held call nr).1
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have good := old _ saved
  change At s tid xs _ (place call.entry.returnPoint.rip.toNat) at good
  rw [ip] at good
  have q : Quiet tid ⟨s,.reply answers,u,es⟩ := by
    intro c hit who
    subst tid
    obtain ⟨other,look,n,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl hit
    cases Option.some.inj (look.symm.trans pending)
    rw [n,nr]; decide
  intro r shown
  rw [(kernel_pc ker shown call clean).trans ip]
  exact Seen.quiet (show Good tid xs 0 from good) q

private theorem exec_position {h s u w tid p j xs answers es result}
    (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1)
    (frame : SetupFrame s tid p) (ker : KernelPath s u tid) (next : ¬ Outside u tid)
    (held : Holds rules tid p (.setup j) s) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.completeSyscall P s tid result = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have num : (Engine.syscallNumber call.entry.context).toNat = ChildService.exec.wrapper.nr := by rw [nr]; rfl
  have ip := (pending_post .exec rfl held frame.saved.dupNumber call num).2.1
  obtain ⟨k,which,word,_⟩ := pending_history .exec rfl call ip old
  have eq := (by decide +kernel : ∀ i : Index, service i = .exec → i = 7) _ which
  subst k
  cases out : result.outcome with
  | executes _ _ => exact (next (executes_outside inv mi other frame.path call nr ran out done_)).elim
  | exits => exact (next (exits_outside out done_)).elim
  | blocked => exact (not_blocked call mi nr ran out).elim
  | restores ctx fp => exact ((KernelFrame.childExecveFilesFilters mi call nr ran).2 ctx fp out).elim
  | returns val =>
    intro r shown
    have resumed := (surviving_return mi call pending ran out done_ shown).1
    exact returned_history .exec rfl which word ker shown ((kernel_pc ker shown call clean).trans ip) resumed
      (fun lt => (by decide : ¬ (7 : Index).val < 7) lt |>.elim)

theorem child_reply_position {h s u w tid p j xs answers es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (inside : ¬ Outside s tid) (next : ¬ Outside u tid)
    (frame : SetupFrame s tid p) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (held : Holds rules tid p (.setup j) s) (old : Positions s tid xs) (rows : LimitWords.Rows s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (step : Engine.step P s (.reply answers) = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have kernel := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index inside held step trivial
    Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  have ker := kernel.resolve_left next
  obtain ⟨result,ran,done_⟩ := reply_handler src.machine call pending step
  have gate : childExecutable s tid ≠ some 4 := fun h => inside (fun _ _ => .inl h)
  have nums := setup_call_numbers src.machine other held gate call
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
  rcases nums with d | uid | gid | limit | exec
  · exact dup_position held ker clean old call pending (BitVec.eq_of_toNat_eq d)
  · exact credential_position .user src.machine frame ker held clean old call pending (BitVec.eq_of_toNat_eq uid) ran done_
  · exact credential_position .group src.machine frame ker held clean old call pending (BitVec.eq_of_toNat_eq gid) ran done_
  · exact limit_position src.machine frame ker held clean old rows call pending (BitVec.eq_of_toNat_eq limit) ran done_
  · exact exec_position inv src.machine other frame ker next held clean old call pending (BitVec.eq_of_toNat_eq exec) ran done_

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
