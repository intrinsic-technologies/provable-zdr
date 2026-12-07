import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowRead

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk

private theorem ofRead {α : Type} {k : KernelData} {a : SysM α} (read : Reads a) : SetterFrame.From k a :=
  fun h got => read got ▸ h

private theorem mapped {α β : Type} {k : KernelData} (f : α → β) {a : SysM α} (op : SetterFrame.From k a) :
    SetterFrame.From k (f <$> a) := by
  intro ctx last v base ran
  rw [StateT.run_map] at ran
  cases h : a.run ctx with
  | error stop => rw [h] at ran; cases ran
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [h] at ran
    cases ran
    exact op base h

local macro "read_frame_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply SetterFrame.From.of_action (SetterFrame.ret _)
  | with_reducible apply SetterFrame.From.of_action (SetterFrame.stop _)
  | with_reducible exact ofRead Reads.getState
  | with_reducible exact ofRead Reads.task
  | with_reducible exact ofRead Reads.answer
  | with_reducible apply SetterFrame.From.branch
  | with_reducible refine SetterFrame.From.seq ?_ (fun _ => ?_)
  | split)

private theorem device {k} (call : String) (metadata : FileMetadata) :
    SetterFrame.From k (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' read_frame_step

/-- lean-x86: a regular `O_DIRECT` transfer is a gap; the check throws or returns. -/
private theorem direct {k k' table} (call : String) (file : FileContext k' table) :
    SetterFrame.From k (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' read_frame_step

private theorem choice {k} (call : String) (pos : TransferPosition) (ctx : ReadTransferContext)
    (reg : Option (ReadRegularContext k ctx)) : SetterFrame.From k (readTransferChoice call pos k ctx reg) := by
  unfold readTransferChoice
  repeat' read_frame_step

private theorem readFile {k table} (d : DescriptorContext k table) (space : AddressSpace) (addr count : BitVec 64) :
    SetterFrame.From k (Read.executeFile d space addr count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply mapped
    | with_reducible apply SetterFrame.RegularRead.read_effect
    | with_reducible apply device
    | with_reducible apply direct
    | with_reducible apply choice
    | with_reducible apply ofRead (Reads.access ..)
    | read_frame_step

private theorem checkedIov {k} (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) :
    SetterFrame.From k (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => exact SetterFrame.From.of_action (SetterFrame.ret _)
  | cons b bs ih =>
    cases n with
    | zero => exact SetterFrame.From.of_action (SetterFrame.ret _)
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ofRead (Reads.access ..) | with_reducible apply ih | read_frame_step

private theorem choiceV {k table} (c : Readv.Context k table) (reg : Option (ReadIovecRegularContext k c.toTransfer)) :
    SetterFrame.From k (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' read_frame_step

private theorem readvFile {k table} (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    SetterFrame.From k (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply SetterFrame.RegularRead.readv_effect
    | with_reducible apply ofRead (Reads.importIovecs ..)
    | with_reducible apply device
    | with_reducible apply direct
    | with_reducible apply checkedIov
    | with_reducible apply choiceV
    | read_frame_step


private theorem readBody {sink} (args : Read.Arguments) {ctx last : Context} {out}
    (files : SinkFrame.Descriptors ctx.kernel sink) (ran : (Read.execute args).run ctx = .ok (out,last)) :
    SetterFrame ctx.kernel last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowRead ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame.Reads.front) ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ SetterFrame.refl _
  · rename_i d
    obtain ⟨test,c,checked,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ checked).trans same
    have before : SetterFrame ctx.kernel c.kernel := eq ▸ SetterFrame.refl _
    cases test <;> dsimp only at tail
    · cases tail; exact before
    · have kinds := (files found d.descriptorPresent d.openFilePresent).1
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact readFile d _ _ _ before tail
        | exact before.trans (SetterFrame.PipeIO.read _ _ _ _ _ tail)
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody {sink} (args : Readv.Arguments) {ctx last : Context} {out}
    (files : SinkFrame.Descriptors ctx.kernel sink) (ran : (Readv.execute args).run ctx = .ok (out,last)) :
    SetterFrame ctx.kernel last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowRead ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame.Reads.front) ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ SetterFrame.refl _
  · rename_i d
    obtain ⟨test,c,checked,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ checked).trans same
    have before : SetterFrame ctx.kernel c.kernel := eq ▸ SetterFrame.refl _
    cases test <;> dsimp only at tail
    · cases tail; exact before
    · have kinds := (files found d.descriptorPresent d.openFilePresent).1
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact mapped _ (readvFile d _ _ _) before tail
        | exact before.trans (SetterFrame.PipeIO.read_vector _ _ _ _ _ tail)
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

theorem reads {k nr raw answers cpu r sink} (files : SinkFrame.Descriptors k sink) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SetterFrame k r.kernel := by
  have stable (k id addr count perm kind) (f : SinkFrame.Descriptors k sink) :
      SinkFrame.Descriptors (StackGrowth.grow k id addr count perm kind) sink := by
    unfold StackGrowth.grow
    split <;> exact @f
  rcases number with rfl | rfl
  · exact ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.site_dispatch)
      (op := fun a => Read.execute (.decode a)) (ok := fun _ => True) rfl stable
      (fun f inner => ⟨readBody _ @f inner,trivial⟩) @files ran).1
  · exact ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.site_dispatch)
      (op := fun a => Readv.execute (.decode a)) (ok := fun _ => True) rfl stable
      (fun f inner => ⟨readvBody _ @f inner,trivial⟩) @files ran).1

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
