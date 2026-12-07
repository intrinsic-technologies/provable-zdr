import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles

/-! # The file rows across `read` and `readv`

`FileFrame.Held tid source` (`ReplyFiles.lean`) names one pipe the
step must keep. A `read` or `readv` whose descriptor reaches a regular file, or a pipe other than
`source`, keeps it: the walk below follows the file and pipe bodies. A descriptor that is absent,
not readable, or (for `read`) given a destination outside the user range returns before the body
(`ReadKind`). The input pipe's own read keeps the frame for any other `source`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk

set_option autoImplicit false

variable {tid : Tid} {source : PipeId} {base k u : KernelData}

local macro "netFront" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.front)
local macro "netOffsetAfter" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.offsetAfter)
local macro "netDeviceGap" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.deviceGap)
local macro "netReadvFile" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.readvFile)
local macro "netBlock" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.blockHeld)
local macro "netSetPipe" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.setPipe)
local macro "netNotifyReaders" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.notifyReaders)
local macro "netNotifyWriters" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.notifyWriters)
local macro "netPipeOf" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFiles
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame.pipeReadState)
local macro "readIteratorYields" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.readIterator)

private theorem loopKeeps {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid source base (f x a)) : Keeps tid source base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

local macro "file_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.getState
  | with_reducible exact Procs.action_read Walk.Reads.task
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loopKeeps _ _ _ (fun _ _ => ?_)
  | split)

private theorem mapKeeps {α β} (f : α → β) {a : SysM α} (kept : Keeps tid source base a) :
    Keeps tid source base (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

/-! ## A pipe other than `source` -/

private theorem counted (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid source base (writeUserBytesWithCount addr bytes n full) := by
  intro ctx last v h ran
  exact h.memory (Procs.MemoryFrame.of_stores (Quiet.Retry.writeCountEdits ran))

/-- On lean-x86 the scatter copies with `writeUserBytesEnd`, whose run is
`writeUserBytesWithCount`'s with the end in place of the completion flag. -/
private theorem countedEnd (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid source base (writeUserBytesEnd addr bytes n full) := by
  intro ctx last ended h ran
  have whole : (writeUserBytesWithCount addr bytes n full).run ctx = .ok (ended == .completed, last) := by
    unfold writeUserBytesWithCount
    rw [StateT.run_bind, ran]
    rfl
  exact counted addr bytes n full h whole

private theorem scatterKeeps (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps tid source base (scatterWithCount buffers bytes count) := by
  unfold scatterWithCount
  repeat' first
    | with_reducible apply countedEnd
    | file_step

private theorem readCountKeeps : Keeps tid source base readCount := by
  unfold readCount
  repeat' file_step

private theorem ofCountKeeps (available count : Nat) :
    Keeps tid source base (Syscalls.Pipe.ReadChoice.ofCount available count) := by
  unfold Syscalls.Pipe.ReadChoice.ofCount
  repeat' file_step

private theorem readPassKeeps (file : OpenFileId) (opened : OpenFile) {id : PipeId}
    (buffers : List UserBuffer) (n : Nat) (first : Bool) (other : id ≠ source) :
    Keeps tid source base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible exact Procs.action_read (netPipeOf _)
    | with_reducible apply netBlock
    | (with_reducible apply Files.WriteActions.KernelKeeps.discarded; exact scatterKeeps _ _ _)
    | with_reducible apply readCountKeeps
    | with_reducible apply ofCountKeeps
    | with_reducible exact netSetPipe _ _ other
    | with_reducible apply netNotifyWriters
    | with_reducible apply netNotifyReaders
    | file_step

private theorem readIteratorKeeps (file : OpenFileId) (opened : OpenFile) {id : PipeId}
    (buffers : List UserBuffer) (n : Nat) (other : id ≠ source) :
    Keeps tid source base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible exact readPassKeeps _ _ _ _ _ other
    | with_reducible exact Procs.action_read (netPipeOf _)
    | file_step

theorem pipeReadKeeps (file : OpenFileId) (opened : OpenFile) {id : PipeId} (buffer count : BitVec 64)
    (other : id ≠ source) : Keeps tid source base (Pipe.read file opened id buffer count) := by
  unfold Pipe.read
  exact readIteratorKeeps _ _ _ _ other

theorem pipeVectorKeeps (file : OpenFileId) (opened : OpenFile) {id : PipeId} (address : BitVec 64)
    (count : BitVec 32) (other : id ≠ source) :
    Keeps tid source base (Pipe.vector file opened id address count false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true,↓reduceIte]
  repeat' first
    | with_reducible exact readIteratorKeeps _ _ _ _ other
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | file_step

theorem pipeVectorEnds (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64)
    (count : BitVec 32) {ctx last : Context} {out : Outcome}
    (ran : (Pipe.vector file opened id address count false).run ctx = .ok (out,last)) : NoRestore out := by
  unfold Pipe.vector at ran
  simp only [Bool.false_eq_true,↓reduceIte] at ran
  obtain ⟨x,mid,_,rest⟩ := run_bind_ok ran
  cases x <;> dsimp only at rest
  · cases rest; exact ⟨fun _ _ => nofun,fun _ _ => nofun⟩
  · cases rest; exact ⟨fun _ _ => nofun,fun _ _ => nofun⟩
  · exact (readIteratorYields _ _ _ _ _ rest).2

/-! ## A regular file -/

private theorem readChoiceKeeps (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps tid source base (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' file_step

private theorem readEffectKeeps {table : FileTable} (s : Held tid source base k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps tid source base (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect
       exact netOffsetAfter s context.openFilePresent (Procs.MemoryFrame.copy (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (Procs.MemoryFrame.copy (by assumption)))
    | file_step

theorem readFileKeeps {table : FileTable} (s : Held tid source base k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps tid source base (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply mapKeeps
    | with_reducible apply readEffectKeeps s
    | with_reducible apply netDeviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply readChoiceKeeps
    | with_reducible apply Procs.action_read (Reads.access ..)
    | file_step

/-! ## The calls -/

/-- What `read` or `readv` of descriptor `fd` reaches past its checks (`range` is the scalar
call's `access_ok`): a regular file, or a pipe other than `source`. -/
def ReadKind (source : PipeId) (fd : Nat) (range : Prop) (k : KernelData) : Prop :=
  ∀ {table : FileTable}, k.currentFileTable? = some table → ∀ {slot : DescriptorEntry} {f : OpenFile},
    table.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    f.Readable → range → (∃ i, f.target = .file i) ∨ ∃ p, f.target = .pipe p ∧ p ≠ source

theorem ReadKind.mono {fd : Nat} {range range' : Prop} (h : ReadKind source fd range k)
    (imp : range' → range) : ReadKind source fd range' k := by
  intro table tab slot f slotAt fileAt readable r
  exact h tab slotAt fileAt readable (imp r)

theorem ReadKind.grown {fd : Nat} {range : Prop} (h : ReadKind source fd range k)
    (g : KernelFrame.Grows k u) : ReadKind source fd range u := by
  apply g.induct_state (A := ReadKind source fd range) h
  intro v id a n reg _ prev
  unfold StackGrowth.grow
  split <;> exact prev

theorem readBody (args : Read.Arguments) {ctx last : Context} {out : Outcome}
    (h : Held tid source base ctx.kernel)
    (kind : ReadKind source args.descriptor.toNat
      (AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true) ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : Held tid source base last.kernel ∧ NoRestore out := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := netFront ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : Held tid source base c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · rename_i access
      have slot : table.descriptors.get? args.descriptor.toNat = some d.entry := by
        rw [← number d rfl]; exact d.descriptorPresent
      try simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      rcases kind found slot d.openFilePresent access.readable access.inUserRange with ⟨i,file⟩ | ⟨p,pipe,other⟩
      · split at tail <;> first
          | exact ⟨readFileKeeps h d _ _ _ after tail,
              (Transfers.readFile (Handled.refl _) d _ _ _ (eq ▸ Handled.refl _) tail).2⟩
          | (rename_i target; rw [file] at target; contradiction)
          | (rename_i id' target; rw [file] at target; contradiction)
          | (rename_i id' target _; rw [file] at target; contradiction)
      · split at tail <;> first
          | (rename_i id' target; rw [pipe] at target; cases target
             exact ⟨pipeReadKeeps _ _ _ _ other after tail,(Transfers.pipeRead _ _ _ _ _ tail).2⟩)
          | (rename_i target; rw [pipe] at target; contradiction)
          | (rename_i id' target; rw [pipe] at target; contradiction)
          | (rename_i id' target _; rw [pipe] at target; contradiction)

theorem readvBodyAt (args : Readv.Arguments) {ctx last : Context} {out : Outcome}
    (h : Held tid source base ctx.kernel) (kind : ReadKind source args.descriptor.toNat True ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : Held tid source base last.kernel ∧ NoRestore out := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := netFront ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : Held tid source base c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · rename_i access
      have slot : table.descriptors.get? args.descriptor.toNat = some d.entry := by
        rw [← number d rfl]; exact d.descriptorPresent
      try simp only [pure_bind] at tail
      unfold FileOperations.readv at tail
      rcases kind found slot d.openFilePresent access.readable trivial with ⟨i,file⟩ | ⟨p,pipe,other⟩
      · split at tail <;> first
          | exact ⟨mapKeeps _ (netReadvFile h d _ _ _) after tail,
              (Transfers.Ends.returning (Transfers.readvFile (.refl _) d _ _ _) (eq ▸ Handled.refl _) tail).2⟩
          | (rename_i target; rw [file] at target; contradiction)
          | (rename_i id' target; rw [file] at target; contradiction)
      · split at tail <;> first
          | (rename_i id' target; rw [pipe] at target; cases target
             exact ⟨pipeVectorKeeps _ _ _ _ other after tail,pipeVectorEnds _ _ _ _ _ tail⟩)
          | (rename_i target; rw [pipe] at target; contradiction)
          | (rename_i id' target; rw [pipe] at target; contradiction)

theorem readReplyAt {raw ans cpu r} (h : Held tid source k k)
    (kind : ReadKind source (raw.arg1.setWidth 32).toNat
      (AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true) k)
    (ran : Syscalls.execute k 0 raw ans cpu = .ok r) : Held tid source k r.kernel ∧ NoRestore r.outcome := by
  apply dispatch (handler := fun a => growingStacks (Read.execute (.decode a))) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun o u => Held tid source k u ∧ NoRestore o) _ body
  intro c after val growth inner
  exact readBody _ (h.grown growth) (kind.grown growth) inner

theorem readvReplyAt {raw ans cpu r} (h : Held tid source k k)
    (kind : ReadKind source (raw.arg1.setWidth 32).toNat True k)
    (ran : Syscalls.execute k 19 raw ans cpu = .ok r) : Held tid source k r.kernel ∧ NoRestore r.outcome := by
  apply dispatch (handler := fun a => growingStacks (Readv.execute (.decode a))) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun o u => Held tid source k u ∧ NoRestore o) _ body
  intro c after val growth inner
  exact readvBodyAt _ (h.grown growth) (kind.grown growth) inner

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.VM Walk

set_option autoImplicit false

/-- An accepted reply to `read` or `readv` whose descriptor `ReadKind` classifies against `source`
keeps the engine's file rows with that `source`. -/
theorem readRows {k u : KernelState} {tid t e} (source : PipeId) {answers events}
    (pending : StartupCall.Pending k tid t e)
    (plain : ∀ fd f, descriptorFile? k tid fd = some f → (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i)
    (nr : Engine.syscallNumber e.context = 0 ∨ Engine.syscallNumber e.context = 19)
    (kind : FileFrame.ReadKind source ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
      (Engine.syscallNumber e.context = 0 → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
        (Engine.syscallArguments e.context).arg3.toNat = true) k.external)
    (step : Engine.step P k (.reply answers) = .next u events) : FileRows tid source k u := by
  have entry : PendingEntry k tid t e := ⟨pending.current,pending.found,pending.phase,pending.filters⟩
  obtain ⟨r,exec,_⟩ := entry.accepted step
  have ran : Syscalls.execute k.external (Engine.syscallNumber e.context) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok r := by
    simpa only [VM.syscallNumber_eq] using exec
  obtain ⟨ref,pend,task,saved⟩ := pendingSyscall?_of pending.current pending.found pending.phase
  have finish : Engine.completeSyscall P k tid r = .next u events := by
    simpa only [Engine.step,pending.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false,pend,Engine.replySyscall,Engine.seccompVerdict,task,pending.filters,saved,
      VM.syscallNumber_eq,exec] using step
  have h : FileFrame.Held tid source k.external k.external := FileFrame.Held.init pending
  suffices framed : FileFrame.Held tid source k.external r.kernel ∧ NoRestore r.outcome from
    (FileFrame.complete framed.1 framed.2 finish).toFileRows plain
  rcases nr with rd | rv
  · exact FileFrame.readReplyAt h (kind.mono fun range _ => range) (rd ▸ ran)
  · refine FileFrame.readvReplyAt h (kind.mono fun _ zero => ?_) (rv ▸ ran)
    rw [rv] at zero; exact absurd zero (by decide)

/-- Rows of the two successors under any pipes, with the input layout supplied separately. -/
theorem FilePair.ofRows {run : ChildRun} {j s u v : KernelState} {a b : PipeId} (pair : FilePair run j s)
    (J : FileRows run.tid a j u) (S : FileRows run.tid b s v) (layout : StdinReadLayout run u v) :
    FilePair run u v := by
  refine ⟨fun fd mem => ?_,?_,layout⟩
  · have old := pair.targets fd mem
    have same := congrArg (Option.map (jointTarget run)) (S.targets fd)
    simp only [Option.map_map] at same
    exact (J.targets fd).trans (old.trans same.symm)
  · intro ut vt x y atU atV tabU tabV
    have oldJ := J.table
    rw [atU,Option.bind_some,tabU] at oldJ
    obtain ⟨jt,atJ,tabJ⟩ := Option.bind_eq_some_iff.mp oldJ.symm
    have oldS := S.table
    rw [atV,Option.bind_some,tabV] at oldS
    obtain ⟨st,atS,tabS⟩ := Option.bind_eq_some_iff.mp oldS.symm
    exact pair.slots atJ atS tabJ tabS

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
