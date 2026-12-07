import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Buffers
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIORegular

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked.BufferAction
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
variable {base k : KernelData}

private theorem offset {u : KernelData} (kept : CopyStep base u) (id file n) :
    CopyStep base (u.setOpenFileOffset id file n) := kept.trans (.tables rfl)

private theorem copiedIovecs {buffers bytes u} (copied : writeIovecBytes k buffers bytes = some u) : CopyStep k u :=
  .store ((privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIORegular
    ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO.iovecs) copied)

private theorem deviceGap (call : String) (metadata : FileMetadata) :
    BufferAction base (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' buffer_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : BufferAction base (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' buffer_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    BufferAction base (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' buffer_step

private theorem readEffect {table : FileTable} (s : CopyStep base k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    BufferAction base (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply effect; exact offset (s.trans (.store (.copy (by assumption)))) _ _ _)
    | (apply effect; exact s.trans (.store (.copy (by assumption))))
    | buffer_step

theorem readFile {table : FileTable} (s : CopyStep base k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    BufferAction base (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply access
    | buffer_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    BufferAction base (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' buffer_step

private theorem readvEffect {table : FileTable} (s : CopyStep base k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    BufferAction base (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply effect; exact offset (s.trans (copiedIovecs (by assumption))) _ _ _)
    | (apply effect; exact s.trans (copiedIovecs (by assumption)))
    | buffer_step

theorem readvFile {table : FileTable} (s : CopyStep base k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    BufferAction base (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply BufferAction.importIovecs
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | buffer_step


theorem pipeOf (id : PipeId) : BufferAction base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' buffer_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : BufferAction base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  exact ofQuiet (by rintro _ _ _ held ⟨⟩; exact held.trans (.tables rfl)) (by rintro _ _ _ _ _ ⟨⟩)

theorem notifyReaders (id : PipeId) : BufferAction base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  exact ofQuiet (by rintro _ _ _ held ⟨⟩; exact held.trans (.tables rfl)) (by rintro _ _ _ _ _ ⟨⟩)

theorem notifyWriters (id : PipeId) : BufferAction base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  exact ofQuiet (by rintro _ _ _ held ⟨⟩; exact held.trans (.tables rfl)) (by rintro _ _ _ _ _ ⟨⟩)

/-- The pipe read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : BufferAction base readCount := by
  unfold readCount
  repeat' buffer_step

private theorem drop {α : Type} {op : SysM α} (kept : BufferAction base op) :
    BufferAction base (discard op) := by
  show BufferAction base (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | buffer_step

private theorem chosen (available count : Nat) : BufferAction base (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' buffer_step

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) :
    BufferAction base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact replyCount
    | with_reducible apply drop
    | with_reducible apply chosen
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply BufferAction.block
    | buffer_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    BufferAction base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | buffer_step

theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    BufferAction base (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    BufferAction base (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply readIterator | with_reducible apply BufferAction.importIovecs | buffer_step


end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked.BufferAction
