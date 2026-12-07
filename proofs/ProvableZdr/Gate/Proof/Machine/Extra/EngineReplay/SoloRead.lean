import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTransfer
import ProvableZdr.Gate.Proof.Machine.ProcessRead

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

abbrev Keeps (tid : Tid) {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps (SoloTransfer tid) op

variable {tid : Tid} {k : KernelData}

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid (f x a)) : Keeps tid (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps tid (f i a)) : Keeps tid (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

macro "solo_io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.getState
  | with_reducible exact Procs.action_read Walk.Reads.task
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps tid a) :
    Keeps tid (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

private theorem deviceGap (call : String) (metadata : FileMetadata) :
    Keeps tid (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' solo_io_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps tid (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' solo_io_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps tid (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' solo_io_step

private theorem readEffect {table : FileTable} (s : SoloTransfer tid k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps tid (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.offset_after (Quiet.copy (by assumption)) context.openFilePresent _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.copy (by assumption)))
    | solo_io_step

theorem readFile {table : FileTable} (s : SoloTransfer tid k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps tid (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply Procs.action_read (Reads.access ..)
    | solo_io_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps tid (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | solo_io_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps tid (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' solo_io_step

private theorem readvEffect {table : FileTable} (s : SoloTransfer tid k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps tid (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) context.openFilePresent _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.iovecs (by assumption)))
    | solo_io_step

theorem readvFile {table : FileTable} (s : SoloTransfer tid k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps tid (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | solo_io_step


/-- One copy-out (`writeUserBytesEnd`, lean-x86), complete or faulted part way. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  exact h.memory (Procs.MemoryFrame.writeEnd ran)

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps tid (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | solo_io_step

/-- The pipe read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : Keeps tid readCount := by
  unfold readCount
  repeat' solo_io_step

private theorem drop {α : Type} {op : SysM α} (kept : Keeps tid op) : Keeps tid (discard op) := by
  show Keeps tid (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | solo_io_step

private theorem chosen (available count : Nat) : Keeps tid (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' solo_io_step

theorem pipeOf (id : PipeId) : Keeps tid
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply Procs.action_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps tid
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet Quiet.same

theorem notifyReaders (id : PipeId) : Keeps tid
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet (Quiet.notifyPipeReaders ..)

theorem notifyWriters (id : PipeId) : Keeps tid
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet (Quiet.notifyPipeWriters ..)

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) :
    Keeps tid ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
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
    | with_reducible apply SoloTransfer.block
    | solo_io_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    Keeps tid ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | solo_io_step

theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    Keeps tid (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    Keeps tid (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply readIterator | with_reducible apply Procs.action_read (Reads.importIovecs ..) | solo_io_step


/-- Pipe transfers can return, block, or exit after fatal signal delivery. -/
def Ordinary (op : SysM Outcome) : Prop :=
  ∀ {c last out}, op.run c = .ok (out,last) → NoRestore out

theorem Ordinary.bindAny {α : Type} (op : SysM α) (f : α → SysM Outcome)
    (good : ∀ v, Ordinary (f v)) : Ordinary (op >>= f) := by
  intro c last out ran
  obtain ⟨v,_,_,rest⟩ := run_bind_ok ran
  exact good v rest

theorem Ordinary.ret (v : BitVec 64) : Ordinary (pure (.returns v) : SysM Outcome) := by
  rintro _ _ _ ⟨⟩; exact ⟨fun _ _ => nofun,fun _ _ => nofun⟩

theorem Ordinary.exit : Ordinary (pure .exits : SysM Outcome) := by
  rintro _ _ _ ⟨⟩; exact ⟨fun _ _ => nofun,fun _ _ => nofun⟩

theorem Ordinary.stop (e : Stop) : Ordinary (throw e : SysM Outcome) := by rintro _ _ _ ⟨⟩

theorem Ordinary.block (w : Wait) : Ordinary (Syscalls.block w) := fun ran => (Yields.blocking w ran).2

theorem Ordinary.branch (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (left : Ordinary yes) (right : Ordinary no) : Ordinary (if c then yes else no) := by
  split <;> assumption

macro "solo_outcome_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Ordinary.ret
  | with_reducible exact Ordinary.exit
  | with_reducible apply Ordinary.stop
  | with_reducible apply Ordinary.block
  | with_reducible apply Ordinary.branch
  | with_reducible refine Ordinary.bindAny _ _ (fun _ => ?_)
  | split)

private theorem readVectorOutcome (f opened id buf n) : Ordinary (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true,ite_false]
  repeat' solo_outcome_step
  intro c last out ran
  exact ((privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.readIterator) f opened id _ _ ran).2

private theorem transferRows {ctx : Context} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : SoloFileRows tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) :
    (∃ p, d.openFile.target = .pipe p) ∨ ∃ i, d.openFile.target = .file i := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,
    Option.bind_eq_some_iff] at found
  obtain ⟨_,row,tableAt⟩ := found
  exact files row tableAt d.descriptorPresent d.openFilePresent

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : SoloTransfer tid ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : SoloTransfer tid last.kernel ∧ NoRestore out := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : SoloTransfer tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · have kinds := transferRows cur files found d
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact ⟨readFile h d _ _ _ after tail,(Transfers.readFile (.refl _) d _ _ _ (eq ▸ Handled.refl _) tail).2⟩
        | exact ⟨pipeScalar _ _ _ _ _ after tail,(Transfers.pipeRead _ _ _ _ _ tail).2⟩
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : SoloTransfer tid ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : SoloTransfer tid last.kernel ∧ NoRestore out := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : SoloTransfer tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · have kinds := transferRows cur files found d
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact ⟨map _ (readvFile h d _ _ _) after tail,
            (Transfers.Ends.returning (Transfers.readvFile (.refl _) d _ _ _) (eq ▸ Handled.refl _) tail).2⟩
        | exact ⟨pipeVector _ _ _ _ _ after tail,readVectorOutcome _ _ _ _ _ tail⟩
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])


set_option maxHeartbeats 700000 in
theorem readReply {tid k nr raw ans cpu r} (h : SoloRaw tid k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : SoloTransfer tid r.kernel ∧ NoRestore r.outcome := by
  rcases number with rfl | rfl
  · apply Walk.dispatch_rel (handler := fun a => growingStacks (Read.execute (.decode a)))
      (R := SoloTransfer tid) (post := NoRestore) rfl _ SoloTransfer.quiet ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloTransfer tid u ∧ NoRestore out) _ body
    intro c last v grows inner
    exact readBody _ (.inl (h.quiet grows.quiet)) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner
  · apply Walk.dispatch_rel (handler := fun a => growingStacks (Readv.execute (.decode a)))
      (R := SoloTransfer tid) (post := NoRestore) rfl _ SoloTransfer.quiet ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloTransfer tid u ∧ NoRestore out) _ body
    intro c last v grows inner
    exact readvBody _ (.inl (h.quiet grows.quiet)) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner

end ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO
