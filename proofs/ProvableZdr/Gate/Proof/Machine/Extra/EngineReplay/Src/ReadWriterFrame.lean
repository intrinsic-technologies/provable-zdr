import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecPipeEnds
import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipeStep
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem writerKept (s : KernelState) {k u : KernelData} {pipe}
    (files : FilesKept k u) (closed : k.pipeHasWriter pipe = false) : u.pipeHasWriter pipe = false :=
  ChildTrack.keeps_no_writer (s := {s with external := k}) (u := {s with external := u}) files closed

private theorem readOnlyOpen (s : KernelState) {pipe raw answers cpu result}
    (flags : raw.arg2 = Llama2c.openFlagsRO)
    (closed : s.external.pipeHasWriter pipe = false)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok result) : result.kernel.pipeHasWriter pipe = false := by
  let R := fun k : KernelData => k.pipeHasWriter pipe = false
  suffices result' : R result.kernel ∧ True from result'.1
  apply Walk.dispatch_rel (handler := Handler.returning fun a => growingStacks (Open.execute (.decode a)))
    (post := fun _ => True) rfl _ (fun h q => writerKept s q.files h) ran
  intro last out body
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨Installs.retry_fields (P := R) (Q := R) (fun k id start count perms kind h =>
    writerKept s (Quiet.grow k id start count perms kind).files h) ?_ closed inner,trivial⟩
  intro ctx last value prior ok
  obtain ⟨rs,choice,_,effect,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ok
  rw [effect]
  rcases Opens.effect_shape choice with quiet | ⟨mid,fd,target,quiet,shape⟩
  · exact writerKept s quiet.files prior
  rw [shape]
  have midClosed := writerKept s quiet.files prior
  let f : OpenFile := ⟨target,0,Open.openStatus (Open.Arguments.decode raw).toRequest.flags⟩
  let flag := (Open.Arguments.decode raw).toRequest.flags &&& OpenFlags.O_CLOEXEC != 0
  let next := mid.installOpenFile rs.fileTableId fd f flag
  change next.pipeHasWriter pipe = false
  cases has : next.pipeHasWriter pipe with
  | false => rfl
  | true =>
    obtain ⟨id,g,hit,kind,write⟩ := ExecPipes.openFile_of_writer (state := {s with external := next}) has
    change (mid.installOpenFile rs.fileTableId fd f flag).openFiles.openFiles.get? id = some g at hit
    rw [openFiles_installOpenFile] at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exfalso
      change (⟨target,0,Open.openStatus (Open.Request.build At.AT_FDCWD raw.arg1 raw.arg2 raw.arg3).flags⟩ : OpenFile).Writable at write
      rw [flags] at write
      have zero : (Open.openStatus (Open.Request.build At.AT_FDCWD raw.arg1 Llama2c.openFlagsRO raw.arg3).flags).toNat % 4 = 0 := by
        change (Open.openStatus (Open.Request.build At.AT_FDCWD 0 Llama2c.openFlagsRO 0).flags).toNat % 4 = 0
        decide +kernel
      rcases write with ⟨_, h | h⟩
      · exact (by decide : (0 : Nat) ≠ 1) (zero.symm.trans h)
      · exact (by decide : (0 : Nat) ≠ 2) (zero.symm.trans h)
    · exact Bool.noConfusion (midClosed.symm.trans (ExecPipes.writer_of_openFile
        (state := {s with external := mid}) hit kind write))

private theorem storedWriter {k u : KernelData} (stored : KernelFrame.Stored k u) (pipe : PipeId) :
    u.pipeHasWriter pipe = k.pipeHasWriter pipe :=
  by simp only [KernelData.pipeHasWriter,(Quiet.stored_tables stored).2]

/-- Each decision in a live engine interval preserves absence of stdin writers.
The parent census applies only when PID 1 is the caller. -/
theorem readWriterStep {s u : KernelState} {d es tid task pipe}
    (mi : MachineInv s) (child : tid ≠ pid1) (found : s.external.task? tid = some task)
    (engine : ∀ t, s.external.task? tid = some t →
      childExecutable s tid = some 4 ∨ ∃ work, t.phase = .exiting work)
    (parent : ∀ call : KernelData.PendingSyscall s.external pid1,
      (Engine.syscallNumber call.entry.context).toNat ∈ [3,62,230,61])
    (step : Engine.step P s d = .next u es) (closed : s.external.pipeHasWriter pipe = false) :
    u.external.pipeHasWriter pipe = false := by
  have tables (same : u.external.openFiles.openFiles = s.external.openFiles.openFiles) :
      u.external.pipeHasWriter pipe = false := by simpa only [KernelData.pipeHasWriter,same] using closed
  cases d with
  | resume id ans => exact writerKept s (KernelFrame.resume mi step).files closed
  | run input => exact tables (congrArg OpenFileTable.openFiles (Quiet.runEdits_tables (KernelFrame.run_edits mi step)).2)
  | schedule id => exact tables (congrArg OpenFileTable.openFiles (Quiet.stored_tables (KernelFrame.schedule mi step).stored).2)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal id => exact tables (Quiet.reapExternal_frame step).2.2
  | trigger id ans => rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at step; contradiction
  | network sock ev =>
    cases after : u.external.pipeHasWriter pipe with
    | false => rfl
    | true =>
      obtain ⟨id,f,slot,kind,mode⟩ := ExecPipes.openFile_of_writer after
      obtain ⟨old,prior,same⟩ := (Pid1View.network step).back id f slot
      cases same.eq_of_after (fun _ bad => by rw [kind] at bad; cases bad)
      exact Bool.noConfusion (closed.symm.trans (ExecPipes.writer_of_openFile prior kind mode))
  | reply ans =>
    cases KernelFrame.reply mi step with
    | @syscall id call r pending ran _ _ _ _ _ _ common _ _ _ device _ _ stored _ _ exitGroup _ =>
      have finish := storedWriter stored pipe
      apply finish.trans
      have casesNr : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers ∨
          Engine.syscallNumber call.entry.context = 2 ∨ Engine.syscallNumber call.entry.context = 158 ∨
          Engine.syscallNumber call.entry.context = 231 := by
        by_cases init : id = pid1
        · subst id
          exact .inl ((show ∀ n ∈ ([3,62,230,61] : List Nat), n ∈ closedReplyNumbers by decide) _ (parent call))
        have same := (KernelFrame.childApart mi found child).2.1 id call.task (pendingSyscall_lookup call).2.1
        obtain rfl := same.resolve_right init
        obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
        have image := (engine call.task row).resolve_right (fun ⟨_,exiting⟩ => by rw [phase] at exiting; cases exiting)
        have allowed := (mi.childCalls.engine.pending _ child call image).1.allowed
        have classified : ∀ n ∈ Llama2c.allowedNumbers, n ∈ closedReplyNumbers ∨ n = 2 ∨ n = 158 ∨ n = 231 := by decide
        exact (classified _ allowed).imp_right fun h => h.imp BitVec.eq_of_toNat_eq (Or.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq)
      rcases casesNr with number | number | number | number
      · exact writerKept s (common number).replied.files closed
      · have other : id ≠ pid1 := by
          rintro rfl
          have bad := parent call
          rw [number] at bad
          exact (by decide : (2 : BitVec 64).toNat ∉ [3,62,230,61]) bad
        rw [number] at ran
        exact readOnlyOpen s ((mi.childCalls.noWriteOpen id other call).2.2.2.2.2 number).2.1 closed ran
      · obtain ⟨a,b,growth,body,quiet⟩ := device (by rw [number]; decide)
        rw [number] at body
        cases body with
        | arch rebased =>
          apply writerKept s quiet.files
          have early := writerKept s growth.quiet.files closed
          rcases rebased with kept | ⟨_,_,_,_,_,rfl⟩
          · exact writerKept s kept.replied.files early
          · exact early
      · exact writerKept s (exitGroup number).files closed
    | exit _ _ _ _ _ _ stage _ _ stored _ _ _ =>
      exact (storedWriter stored pipe).trans (writerKept s stage.files closed)
    | start _ _ _ _ _ _ _ started _ _ stored _ _ =>
      exact (storedWriter stored pipe).trans (writerKept s started.replied.files closed)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
