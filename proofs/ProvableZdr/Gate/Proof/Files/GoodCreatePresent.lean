import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Files.ChildOpenMetadata
import ProvableZdr.Gate.Proof.Files.WeightsResultHistory
import ProvableZdr.Gate.Proof.Files.ModelPresent
import LinuxUserProofs.VM.Reply

/-! # A successful exclusive create of PID 1 installs inode 7

PID 1's `open(path, 0x800c1, mode)` returning `n ≥ 0` created a regular inode at the
kernel's fresh file identity, which moves the allocation cursor past the old cursor.
`OnlyModelFile` allows the cursor to move only from 7 to 8, so the new inode is 7. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Copy of the private `open_retry_effect` (`MetadataOpen.lean`), keeping the returned value. -/
private theorem open_retry_value (request : Open.Request) {ctx last : Context} {v}
    (ran : (growingStacks request.execute).run ctx = .ok (v,last)) :
    ∃ (k : KernelData) (rs : Open.Resources) (choice : Open.Choice k rs request),
      k.fileSystem = ctx.kernel.fileSystem ∧ last.kernel = (Open.effect k rs request choice).kernel ∧
      v = (Open.effect k rs request choice).value := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · obtain ⟨k,rs,choice,tree,effect,value⟩ := ih _ _ ran
        refine ⟨k,rs,choice,?_,effect,value⟩
        unfold StackGrowth.grow at tree
        split at tree <;> exact tree
      · contradiction
    · rename_i value next ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨rs,choice,_,effect,returned⟩ := open_run_effect ok
      exact ⟨_,rs,choice,rfl,effect,returned⟩
    · contradiction

/-- The dispatched open's committed effect, its filesystem source and its return value. -/
private theorem open_dispatch_value {k raw answers cpu result}
    (dispatch : Syscalls.execute k 2 raw answers cpu = .ok result) :
    ∃ (inner : KernelData) (rs : Open.Resources)
      (choice : Open.Choice inner rs (Open.Arguments.decode raw).toRequest),
      inner.fileSystem = k.fileSystem ∧ result.kernel.fileSystem =
        (Open.effect inner rs (Open.Arguments.decode raw).toRequest choice).kernel.fileSystem ∧
      result.outcome = .returns (Open.effect inner rs (Open.Arguments.decode raw).toRequest choice).value := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨_,_,_,_,ran,out,sweep,endState⟩ := dispatch_return which dispatch
  obtain ⟨inner,rs,choice,tree,effect,value⟩ := open_retry_value _ ran
  refine ⟨inner,rs,choice,tree,?_,value ▸ out⟩
  exact (congrArg KernelData.fileSystem endState).trans
    ((driver_frame sweep).2.1.trans (congrArg KernelData.fileSystem effect))

/-- An exclusive create that returns a non-negative value created a regular inode at the
inner kernel's fresh identity. -/
private theorem exclusive_created {k : KernelData} {rs : Open.Resources} {raw : RawArguments}
    (flags : raw.arg2 = 0x800c1)
    (choice : Open.Choice k rs (Open.Arguments.decode raw).toRequest)
    (pos : 0 ≤ (Open.effect k rs _ choice).value.toInt) :
    ∃ parent name md, (Open.effect k rs _ choice).kernel.fileSystem =
      k.fileSystem.createRegular parent name md k.freshFile := by
  have pathOnly : (Open.Arguments.decode raw).toRequest.pathOnly = false := by
    simp only [Open.Arguments.decode, flags, Open.Arguments.toRequest, Open.Request.build,
      Open.Request.pathOnly, Open.Request.creates, Open.Request.exclusive]; decide
  have creates : (Open.Arguments.decode raw).toRequest.creates = true := by
    simp only [Open.Arguments.decode, flags, Open.Arguments.toRequest, Open.Request.build,
      Open.Request.pathOnly, Open.Request.creates, Open.Request.exclusive]; decide
  have exclusive : (Open.Arguments.decode raw).toRequest.exclusive = true := by
    simp only [Open.Arguments.decode, flags, Open.Arguments.toRequest, Open.Request.build,
      Open.Request.pathOnly, Open.Request.creates, Open.Request.exclusive]; decide
  cases choice with
  | openedExisting reserve path copied file md target after opened kernel opening =>
    unfold Open.lookup at target
    simp only [pathOnly, creates, exclusive, Bool.false_eq_true, Bool.and_self, ↓reduceIte] at target
    repeat first | contradiction | split at target
  | created => exact ⟨_, _, _, rfl⟩
  | failed err failure =>
    exfalso
    change 0 ≤ err.result.toInt at pos
    have big := LinuxUserProofs.VM.Syscalls.Errno.result_toNat err
    have small := err.property
    rw [BitVec.toInt_eq_toNat_cond, big] at pos
    split at pos <;> omega

/-- PID 1's exclusive create returning a non-negative value creates inode 7 as a new regular
file. -/
theorem good_create_effect {s u : KernelState} {answers es c n}
    (process : Pid1ProcessFacts s.external) (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1) (result : c.result = some n) (pos : 0 ≤ n)
    (only : OnlyModelFile ⟨s, .reply answers, u, es⟩) :
    ∃ fs parent name md, u.external.fileSystem = FileSystem.createRegular fs parent name md 7 := by
  obtain ⟨r,dispatch,complete⟩ := pid1_dispatch process step observed pid
  rw [nr] at dispatch
  obtain ⟨tasks,_,v,out⟩ := open_dispatch_tables dispatch
  have quietR : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false :=
    fun _ got => quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)
  have frame := quiet_complete_frame out quietR complete
  obtain ⟨inner,rs,choice,tree,effect,returned⟩ := open_dispatch_value dispatch
  have value := quiet_reply_result observed pid returned quietR complete
  rw [result] at value
  have nonneg : 0 ≤ (Open.effect inner rs _ choice).value.toInt := by
    rw [← Option.some.inj value]; exact pos
  obtain ⟨parent,name,md,created⟩ := exclusive_created flags choice nonneg
  have after : u.external.fileSystem = inner.fileSystem.createRegular parent name md inner.freshFile :=
    frame.filesystem.trans (effect.trans created)
  have cursor : s.external.fileSystem.nextFile ≤ inner.freshFile := by
    have := (privconst% ProvableZdr.Gate.Proof.Files.ChildOpenMetadata ProvableZdr.Gate.Proof.Files.cursor_le_fresh) inner
    rwa [tree] at this
  have moved : u.external.fileSystem.nextFile = inner.freshFile + 1 := by rw [after]; rfl
  have seven : inner.freshFile = 7 := by
    rcases only.2.2.1 with same | ⟨_, eight, _⟩
    · change u.external.fileSystem.nextFile = s.external.fileSystem.nextFile at same
      rw [← same, moved] at cursor
      exact absurd cursor (Nat.not_succ_le_self _)
    · change u.external.fileSystem.nextFile = 8 at eight
      exact Nat.succ.inj (moved.symm.trans eight)
  exact ⟨inner.fileSystem, parent, name, md, by rw [after, seven]⟩

end ProvableZdr.Gate.Proof.Files
