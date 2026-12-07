import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.BufferAction
import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked.BufferAction
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Sub.IoRetry.GrewWalk
variable {base : KernelData}

/-- A primitive with an arbitrary reported space cannot report a growth error.
Its generic state frame still applies to the copy and region facts. -/
theorem quietPacket {α : Type} {op : SysM α} (frame : ∀ sp, Own sp (CopyStep base) op) : BufferAction base op := by
  refine ⟨(frame ⟨0⟩).ok,?_⟩
  intro c i a n r old fail
  have no := (frame ⟨i+1⟩).grew old fail
  exact False.elim (Nat.ne_add_one _ no)

macro "buffer_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply BufferAction.access
  | with_reducible apply BufferAction.getState
  | with_reducible apply BufferAction.answer
  | with_reducible apply BufferAction.ret
  | with_reducible exact BufferAction.ofQuiet (Files.WriteActions.KernelKeeps.stop _) Files.NoGrowth.invalid
  | exact BufferAction.ofQuiet (Files.WriteActions.KernelKeeps.stop _) (Files.NoGrowth.gap _)
  | exact BufferAction.ofQuiet (Files.WriteActions.KernelKeeps.stop _) (Files.NoGrowth.invariant _)
  | (solve | with_reducible apply BufferAction.stop; intro _ _ _ _ he; cases he)
  | (with_reducible apply BufferAction.quietPacket <;> intro _ <;>
      first | apply Own.space | apply Own.task | apply Own.curr | apply Own.outcomeErrors
            | apply Own.succeeds | apply Own.requires | apply Own.ignoredResult Own.answer)
  | with_reducible apply BufferAction.map
  | with_reducible refine BufferAction.bind ?_ (fun _ => ?_)
  | with_reducible refine BufferAction.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine BufferAction.range _ _ _ (fun _ _ => ?_)
  | split)

theorem readBytes (addr : BitVec 64) (n : Nat) : BufferAction base (readUserBytes addr n) := by
  unfold readUserBytes
  repeat' buffer_step

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial. -/
theorem ended (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    BufferAction base (writeUserBytesEnd addr bytes n full) := by
  have short (n m) : BufferAction base (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' buffer_step
  unfold writeUserBytesEnd
  repeat' first
    | (apply quietPacket; intro sp; apply Own.put; exact CopyStep.trans (by assumption) (.store (.copy (by assumption))))
    | with_reducible apply short
    | (with_reducible apply inspect; intro c held)
    | buffer_step

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
theorem scatterCount (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    BufferAction base (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | buffer_step

theorem readBuffers (bs : List UserBuffer) (n : Nat) (fault : Option Nat) :
    BufferAction base (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' buffer_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    BufferAction base (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact ret _
  | cons b rest ih =>
    cases count with
    | zero => exact ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ih | buffer_step

theorem importIovecs (vector : BitVec 64) (count : Nat) : BufferAction base (importUserIovecs vector count) := by
  have alloc : BufferAction base (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read peekError? peekAnswer?
    repeat' buffer_step
  have loop (n : Nat) (xs : List Iovec) : BufferAction base (copyIovecs.loop vector.toNat n xs) := by
    induction n generalizing xs with
    | zero => exact ret _
    | succ n ih =>
      simp only [copyIovecs.loop]
      repeat' first | with_reducible apply readBytes | with_reducible apply ih | buffer_step
  have copied : BufferAction base (copyIovecs vector.toNat count) := by
    unfold copyIovecs
    repeat' first | with_reducible apply loop | buffer_step
  unfold importUserIovecs
  repeat' first | with_reducible exact alloc | with_reducible exact copied | buffer_step

theorem block (w : Wait) : BufferAction base (Syscalls.block w) := by
  apply quietPacket
  intro sp
  unfold Syscalls.block getSyscallEntry
  repeat' first
    | (apply Own.changeTask; intro _ _ _ h _; exact h.trans (.tables rfl))
    | with_reducible apply Own.task
    | own_packet

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked.BufferAction
