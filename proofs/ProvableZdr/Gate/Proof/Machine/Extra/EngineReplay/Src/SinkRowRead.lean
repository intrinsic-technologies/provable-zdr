import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowCalls
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame.Reads
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

private abbrev Keeps (tid : Tid) (sink : PipeId) (row : LinuxUser.Pipe) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (Held tid sink row) op

variable {tid : Tid} {sink : PipeId} {row : LinuxUser.Pipe} {k : KernelData}

private theorem offsetAfter {u id file} (h : Held tid sink row k)
    (found : k.openFiles.openFiles.get? id = some file) (m : Procs.MemoryFrame k u) (n : Nat) :
    Held tid sink row (u.setOpenFileOffset id file n) := by
  apply (h.memory m).offset _ n
  cases m; exact found

private theorem blockHeld (w : Wait) : Keeps tid sink row (Syscalls.block w) := by
  intro c after val h ran
  obtain ⟨_,id,t,e,_,found,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact h.setTask found _ rfl

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid sink row (f x a)) : Keeps tid sink row (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps tid sink row (f i a)) : Keeps tid sink row (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

local macro "sink_read_step" : tactic => `(tactic| (try dsimp only) <;> first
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

private theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps tid sink row a) :
    Keeps tid sink row (f <$> a) := by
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
    Keeps tid sink row (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' sink_read_step

/-- lean-x86: `read`/`readv` stop at a gap on an `O_DIRECT` regular description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps tid sink row (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' sink_read_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps tid sink row (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' sink_read_step

private theorem readEffect {table : FileTable} (s : Held tid sink row k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps tid sink row (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (Procs.MemoryFrame.copy (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (Procs.MemoryFrame.copy (by assumption)))
    | sink_read_step

private theorem readFile {table : FileTable} (s : Held tid sink row k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps tid sink row (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply Procs.action_read (Reads.access ..)
    | sink_read_step

private theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps tid sink row (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | sink_read_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps tid sink row (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' sink_read_step

private theorem readvEffect {table : FileTable} (s : Held tid sink row k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps tid sink row (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (Procs.MemoryFrame.iovecs (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (Procs.MemoryFrame.iovecs (by assumption)))
    | sink_read_step

private theorem readvFile {table : FileTable} (s : Held tid sink row k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps tid sink row (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | sink_read_step


private theorem counted (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid sink row (writeUserBytesWithCount address bytes n full) := by
  intro c last ok h ran
  let input := {c with answers := .value n :: c.answers}
  have whole : (writeUserBytes address bytes full).run input = .ok (ok, last) := ran
  exact h.memory (Procs.MemoryFrame.write (ctx := input) whole)

/-- On lean-x86 the scatter copies each buffer with `writeUserBytesEnd`, whose run is
`writeUserBytesWithCount`'s with the end in place of the completion flag. -/
private theorem copiedEnd (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid sink row (writeUserBytesEnd address bytes n full) := by
  intro c last ended h ran
  have whole : (writeUserBytesWithCount address bytes n full).run c =
      .ok (ended == .completed, last) := by
    unfold writeUserBytesWithCount
    rw [StateT.run_bind, ran]
    rfl
  exact counted address bytes n full h whole

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps tid sink row (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply copiedEnd | sink_read_step

private theorem readCountKeeps : Keeps tid sink row readCount := by
  unfold readCount
  repeat' sink_read_step

private theorem discardKeeps {α : Type} {a : SysM α} (kept : Keeps tid sink row a) :
    Keeps tid sink row (discard a) := by
  change Keeps tid sink row ((fun _ : α => PUnit.unit) <$> a)
  exact map _ kept

private theorem ofCountKeeps (available count : Nat) :
    Keeps tid sink row (Syscalls.Pipe.ReadChoice.ofCount available count) := by
  unfold Syscalls.Pipe.ReadChoice.ofCount
  repeat' sink_read_step

private theorem pipeOf (id : PipeId) : Keeps tid sink row
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply Procs.action_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) (other : id ≠ sink) : Keeps tid sink row
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro c _ _ h ⟨⟩
  refine ⟨?_,h.reader,h.quiet⟩
  simpa [KernelData.pipe?,Std.TreeMap.getElem?_insert,other] using h.queue

private theorem notifyReaders (id : PipeId) : Keeps tid sink row
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro c _ _ h ⟨⟩
  rcases h.reader with ⟨rd,f,found,target,read⟩ | outside
  · exact ⟨h.queue,.inl ⟨rd,f,ProvableZdr.Gate.Contracts.Sink.pipe_mapEpolls _ _ found target, target,read⟩,h.quiet⟩
  · exact ⟨h.queue,.inr outside,h.quiet⟩

private theorem notifyWriters (id : PipeId) : Keeps tid sink row
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro c _ _ h ⟨⟩
  rcases h.reader with ⟨rd,f,found,target,read⟩ | outside
  · exact ⟨h.queue,.inl ⟨rd,f,ProvableZdr.Gate.Contracts.Sink.pipe_mapEpolls _ _ found target, target,read⟩,h.quiet⟩
  · exact ⟨h.queue,.inr outside,h.quiet⟩

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) (other : id ≠ sink) :
    Keeps tid sink row ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply readCountKeeps
    | (with_reducible apply discardKeeps; exact scatterCount _ _ _)
    | with_reducible apply ofCountKeeps
    | with_reducible exact setPipe _ _ other
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply blockHeld
    | sink_read_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (other : id ≠ sink) :
    Keeps tid sink row ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible exact readPass _ _ _ _ _ _ other | with_reducible apply pipeOf | sink_read_step

private theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) (other : id ≠ sink) :
    Keeps tid sink row (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  exact readIterator _ _ _ _ _ other

private theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) (other : id ≠ sink) :
    Keeps tid sink row (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible exact readIterator _ _ _ _ _ other | with_reducible apply Procs.action_read (Reads.importIovecs ..) | sink_read_step


private theorem front {ctx last : Context} {out : Outcome} {fd : Nat}
    {tail : (t : FileTable) → AddressSpace → Option (DescriptorContext ctx.kernel t) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      descriptorContext? ctx.kernel table fd >>= fun d => tail table space d).run ctx = .ok (out,last)) :
    ∃ table space d mid, ctx.kernel.currentFileTable? = some table ∧ mid.kernel = ctx.kernel ∧
      (∀ x, d = some x → x.descriptor = fd) ∧ (tail table space d).run mid = .ok (out,last) := by
  obtain ⟨table,c1,tr,rest⟩ := run_bind_ok ran
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tr
  obtain ⟨space,c2,sr,rest⟩ := run_bind_ok rest
  obtain ⟨d,mid,dr,after⟩ := run_bind_ok rest
  refine ⟨table,space,d,mid,found,(Walk.Reads.descriptor _ _ _ dr).trans (Walk.Reads.space sr),?_,after⟩
  rintro x rfl
  unfold descriptorContext? at dr
  split at dr
  · cases dr
  · split at dr
    · cases dr
    · cases dr; rfl

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : Held tid sink row ctx.kernel) (files : Descriptors ctx.kernel sink) (fd : args.descriptor.toNat ∈ [0,3,4])
    (ran : (Read.execute args).run ctx = .ok (out,last)) : Held tid sink row last.kernel ∧ NoRestore out := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : Held tid sink row c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · obtain ⟨kinds,off⟩ := files found d.descriptorPresent d.openFilePresent
      have other {p : PipeId} (target : d.openFile.target = .pipe p) : p ≠ sink :=
        fun eq => off (number d rfl ▸ fd) (eq ▸ target)
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact ⟨readFile h d _ _ _ after tail,(Transfers.readFile (.refl _) d _ _ _ (eq ▸ Handled.refl _) tail).2⟩
        | exact ⟨pipeScalar _ _ _ _ _ (other (by assumption)) after tail,
            (Transfers.pipeRead _ _ _ _ _ tail).2⟩
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : Held tid sink row ctx.kernel) (files : Descriptors ctx.kernel sink) (fd : args.descriptor.toNat ∈ [0,3,4])
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : Held tid sink row last.kernel ∧ NoRestore out := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : Held tid sink row c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · obtain ⟨kinds,off⟩ := files found d.descriptorPresent d.openFilePresent
      have other {p : PipeId} (target : d.openFile.target = .pipe p) : p ≠ sink :=
        fun eq => off (number d rfl ▸ fd) (eq ▸ target)
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact ⟨map _ (readvFile h d _ _ _) after tail,
            (Transfers.Ends.returning (Transfers.readvFile (.refl _) d _ _ _) (eq ▸ Handled.refl _) tail).2⟩
        | exact ⟨pipeVector _ _ _ _ _ (other (by assumption)) after tail,
            (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
              ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.readVectorOutcome) _ _ _ _ _ tail⟩
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])


theorem reply {nr raw ans cpu r} (h : Held tid sink row k) (files : Descriptors k sink)
    (fd : (raw.arg1.setWidth 32).toNat ∈ [0,3,4]) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  rcases number with rfl | rfl
  · apply dispatch (handler := fun a => growingStacks (Read.execute (.decode a))) rfl _ ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun o u => Held tid sink row u ∧ NoRestore o) _ body
    intro c after val growth inner
    exact readBody _ (h.grown growth) (files.grown growth) fd inner
  · apply dispatch (handler := fun a => growingStacks (Readv.execute (.decode a))) rfl _ ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun o u => Held tid sink row u ∧ NoRestore o) _ body
    intro c after val growth inner
    exact readvBody _ (h.grown growth) (files.grown growth) fd inner

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame.Reads
