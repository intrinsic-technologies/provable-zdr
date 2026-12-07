import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReaderSeek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSeekReply Llama2c.ReadCheckpoint.CheckpointCallTrace

/-- The reader's `lseek(3, 0, SEEK_CUR or SEEK_END)` meets the rules. -/
theorem seekReplyCalls {s : KernelState} {tid : Tid} {d : Decision}
    (r : SeekReply (s, d)) : PendingCallAllowed s tid := by
  obtain ⟨_, sargs, _, made, h1, h2, h3⟩ := r
  refine PendingCallAllowed.of_madeCall made fun args (h : args = sargs) => ?_
  subst h
  refine CallArgsOk.of_argsOk ?_ (by decide)
  rw [show (8 : BitVec 64).toNat = 8 from rfl]
  change ((args.arg1 == 3 && args.arg2 == 0 && (args.arg3 == 1 || args.arg3 == 2)) ||
      (args.arg1 == 0 && args.arg3 == 1)) = true
  rw [h1, h2]
  rcases h3 with h3 | h3 <;> rw [h3] <;> decide

theorem seekObligations {l : Launch} {S : CallsSpec false} {c : S.Ctx} {ds x outer}
    (walk : Walked checkpointNoHeapClosure l ds x outer)
    (outside : OrdinaryTravel.OutsideHeap l ds)
    (unlocked : ∀ {p y t}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Running y l.tid t → t.fn ≠ "__lockfile" ∧ t.fn ≠ "__unlockfile")
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (classify : ∀ {o rs r}, S.post c o rs → r ∈ rs → SeekReply r) :
    CallObligations l S c ds x outer := by
  have reply {k acc y z a} (rank : ScopedRank l S c outer k acc y)
      (go : (linuxUserVM image instrs.knows).step y (.reply a) = .next z []) :
      SeekReply (y.machine, .reply a) := by
    obtain ⟨_, _, post, mem⟩ := rankReplyPost noExit rank go
    exact classify post mem
  constructor
  · intro p y z d k acc inside _ rank physical kernel ret go
    have facts : CheckpointWalkStep.Facts l y.machine := ⟨physical.1, physical.2, kernel⟩
    suffices h : CheckpointWalkStep.Facts l z.machine from ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    by_cases hr : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := hr
      have cls := reply rank go
      cases rank with
      | pending _ call _ _ => exact factsAfterSeekReply call.pending facts go cls
      | running _ run _ _ =>
        obtain ⟨_, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user a run.current found user)] at go
        cases go
    · exact CheckpointWalkStep.rankStep CheckpointNoHeapWrites.checkpointNoHeapWrites
        walk inside rank noExit facts ret (fun a h => hr ⟨a, h⟩) go
  · intro p y k acc _ _ rank physical _
    cases rank with
    | running _ run _ _ => exact PipeRow.ofUser physical.2 run.user
    | pending keep call every resume =>
      obtain ⟨a, z, go⟩ := (every _ _ _ call).some
      have cls := reply (.pending keep call every resume) go
      exact ⟨physical.2, fun e h => (seekNotPipe call.pending cls e h).elim⟩
  · intro p y z d k acc inside _ rank _ kernel _ go
    cases d with
    | run i =>
      cases rank with
      | running ag run _ _ =>
        exact CheckpointNoHeapObserve.checkpointNoHeapRunObserved ag run
          ((walk.location inside).running run).fn (unlocked inside run) i
      | pending _ call _ _ =>
        rcases call.pending.any call.agrees (.run i) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
        · rw [rej] at go; cases go
        all_goals contradiction
    | reply a =>
      have cls := reply rank go
      cases rank with
      | pending _ call _ _ => exact seekReplyObserved call.pending kernel.quiet.current cls
      | running _ run _ _ =>
        obtain ⟨_, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user a run.current found user)] at go
        cases go
    | _ => simp [Observed, Composition.callAt, Composition.decodeAt]
  · intro _ _ _ _ _ _ _ _ rank _ _ go _
    exact rankReplyArmed rank go
  · intro _ _ inside
    exact (checkpointNoHeap_siteFacts walk inside).2
  · intro _ _ inside
    exact (checkpointNoHeap_siteFacts walk inside).1
  · intro p _ _ _ inside _ _
    exact ⟨outside.travel ⟨p, rfl⟩ (walk.noEntry checkpointNoHeapClosure_excludesHeap inside),
      walk.notHeapEntry checkpointNoHeapClosure_excludesHeap inside⟩
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingReadOpen.of_user found user
    | pending keep call every resume =>
      obtain ⟨a, z, go⟩ := (every _ _ _ call).some
      obtain ⟨_, _, _, made, _⟩ := reply (.pending keep call every resume) go
      exact PendingReadOpen.of_madeCall_other made (by decide)
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingCallAllowed.of_user found user
    | pending keep call every resume =>
      obtain ⟨a, z, go⟩ := (every _ _ _ call).some
      exact seekReplyCalls (reply (.pending keep call every resume) go)

theorem readerLock {l : Launch} {ds0 H0 fp H ds s v}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds s) (regs : ReaderCallEntry l ds0 v) :
    field s.external fp 140 32 = -1 ∧ NumDisjoint (fp, fileBytes) (word v 4 - 256, 256) := by
  obtain ⟨_, _, _, heap, _, _, _, _, stdio, _⟩ := frame.files
  obtain ⟨_, own, rep, _⟩ := stdio.heapFiles ⟨fp, .checkpoint⟩ (by simp)
  refine ⟨rep.lock, (StdioLayout.fileApart heap.inv own ?_).symm⟩
  have slot : CheckpointSlot l ds0 H0 (atPrefix l ds0) := frame.cut0.extra
  rw [regs.rsp]
  have eqn : readerSp l ds0 - 96 - 256 =
      ((reg (atPrefix l ds0) .rsp + 24) + 968) - BitVec.ofNat 64 1344 := by
    unfold readerSp; bv_omega
  rw [eqn]
  exact slot.locals.heap.window.foreignAt slot.locals.layout.stackForeign (by decide) (by decide)

theorem stackFloor {l : Launch} {ds0 H0 ph ds s v}
    (frame : ReaderFrame l ds0 H0 ph ds s) (regs : ReaderCallEntry l ds0 v)
    (stack : word v 4 = reg s .rsp) :
    0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg s .rsp).toNat := by
  change 0x401000 + 248 + 8 ≤ _
  rw [← stack, regs.rsp]
  have low := frame.statics.floor
  have enough : (96 : BitVec 64) ≤ readerSp l ds0 := BitVec.le_def.mpr (by change 96 ≤ _; omega)
  rw [BitVec.toNat_sub_of_le enough]
  change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
  omega

end ProvableZdr.Llama2c.Parts.Checkpoint.ReaderSeek

namespace ProvableZdr.Llama2c.Parts.Checkpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSeekReply Llama2c.ReadCheckpoint.CheckpointCallTrace

open Basic
open Mallocng.ScratchDepth.Interior (running_relation)
set_option maxRecDepth 24000

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointFseekObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointFseekObligationsType l := by
  intro ds0 H0 fp H a v ds x t outer frame pre file args regs noLock entry
  have stack : word v 4 = reg x.machine .rsp := by
    have enter := entry.enter
    have run := entry.running
    rw [Thread.enterFn_of_func Fseek.Public.lookup] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.fseek.live 0); decide +kernel)).2
  obtain ⟨_, _, one, _, _⟩ := entry.kernel.staged
  have walk := fseekWalked (entry := ds) pre entry.kernel.quiet.current entry.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only (ReaderSeek.stackFloor frame regs stack)
    entry.kernel.socketAbsent one.zombies
  have pin : word v 7 = fp := by rw [← args]; exact file
  obtain ⟨lock, apart⟩ := ReaderSeek.readerLock frame regs
  apply ReaderSeek.seekObligations walk frame.outside
    (noLock (f := "fseek") (by decide) pin lock apart entry (.fseek args pre)) (fun _ _ h => h)
  intro o rs r post mem
  obtain ⟨nominal, original, _⟩ := post
  exact fseekReplyClass pre original mem

end ProvableZdr.Llama2c.Parts.Checkpoint
