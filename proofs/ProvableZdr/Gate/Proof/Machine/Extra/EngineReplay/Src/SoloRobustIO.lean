import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustExit

/-! `SoloRobust` through the read and write transfers. These follow `SoloRead` and
`SoloWrite` walks. A transfer edits descriptors, pipes, memory or the caller's phase (it may park
on a pipe), none of which touch a robust head. A write that meets a reader-less pipe may take
the synchronous SIGPIPE group-fatal path, which `soloFatalR` covers. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloIOR
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

local macro "lx_notifyAfterWrite%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))
local macro "lx_notifyReaders%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
local macro "lx_notifyWriters%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))
local macro "lx_pipeOf%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))
local macro "lx_readIterator%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))
local macro "lx_readPass%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))
local macro "lx_setPipe%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))
local macro "lx_writePass%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))

abbrev Keeps {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps SoloRobust op

variable {tid : Tid} {k : KernelData}

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps (f i a)) : Keeps (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

macro "robust_io_step" : tactic => `(tactic| (try dsimp only) <;> first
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

theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps a) :
    Keeps (f <$> a) := by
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
    Keeps (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' robust_io_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' robust_io_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' robust_io_step

private theorem readEffect {table : FileTable} (s : SoloRobust k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.offset_after (Quiet.copy (by assumption)) context.openFilePresent _) (SoloNotify.offset (SoloNotify.copy (by assumption)) _ _ _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.copy (by assumption)) (SoloNotify.copy (by assumption)))
    | robust_io_step

theorem readFile {table : FileTable} (s : SoloRobust k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply Procs.action_read (Reads.access ..)
    | robust_io_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | robust_io_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' robust_io_step

private theorem readvEffect {table : FileTable} (s : SoloRobust k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) context.openFilePresent _) (SoloNotify.offset (SoloNotify.iovecs (by assumption)) _ _ _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.quiet (Quiet.iovecs (by assumption)) (SoloNotify.iovecs (by assumption)))
    | robust_io_step

theorem readvFile {table : FileTable} (s : SoloRobust k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | robust_io_step


/-- One copy-out (`writeUserBytesEnd`, lean-x86), complete or faulted part way. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  exact h.memory (Procs.MemoryFrame.writeEnd ran)

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | robust_io_step

/-- The pipe read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : Keeps readCount := by
  unfold readCount
  repeat' robust_io_step

private theorem drop {α : Type} {op : SysM α} (kept : Keeps op) : Keeps (discard op) := by
  show Keeps (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | robust_io_step

private theorem chosen (available count : Nat) : Keeps (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' robust_io_step

theorem pipeOf (id : PipeId) : Keeps
    ((lx_pipeOf%) id) := by
  apply Procs.action_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps
    ((lx_setPipe%) id p) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet Quiet.same rfl

theorem notifyReaders (id : PipeId) : Keeps
    ((lx_notifyReaders%) id) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet (Quiet.notifyPipeReaders ..) rfl

theorem notifyWriters (id : PipeId) : Keeps
    ((lx_notifyWriters%) id) := by
  rintro _ _ _ h ⟨⟩; exact h.quiet (Quiet.notifyPipeWriters ..) rfl

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) :
    Keeps ((lx_readPass%) f opened id bs n first) := by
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
    | with_reducible apply SoloRobust.block
    | robust_io_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    Keeps ((lx_readIterator%) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | robust_io_step

theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    Keeps (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    Keeps (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply readIterator | with_reducible apply Procs.action_read (Reads.importIovecs ..) | robust_io_step


private theorem transferRows {ctx : Context} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : SoloFileRows tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) :
    (∃ p, d.openFile.target = .pipe p) ∨ ∃ i, d.openFile.target = .file i := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,
    Option.bind_eq_some_iff] at found
  obtain ⟨_,row,tableAt⟩ := found
  exact files row tableAt d.descriptorPresent d.openFilePresent

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : SoloRobust ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : SoloRobust last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : SoloRobust c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows cur files found d
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact readFile h d _ _ _ after tail
        | exact pipeScalar _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : SoloRobust ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : SoloRobust last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : SoloRobust c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows cur files found d
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact map _ (readvFile h d _ _ _) after tail
        | exact pipeVector _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])


set_option maxHeartbeats 700000 in
theorem readReplyR {tid k nr raw ans cpu r} (h : SoloRobust k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : SoloRobust r.kernel := by
  rcases number with rfl | rfl
  · apply (dispatchN (handler := fun a => growingStacks (Read.execute (.decode a)))
      (R := SoloRobust) (post := fun _ => True) rfl _ SoloRobust.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloRobust u ∧ True) _ body
    intro c last v grows inner
    exact ⟨readBody _ (h.quiet grows.quiet (SoloNotify.grows grows)) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner,trivial⟩
  · apply (dispatchN (handler := fun a => growingStacks (Readv.execute (.decode a)))
      (R := SoloRobust) (post := fun _ => True) rfl _ SoloRobust.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloRobust u ∧ True) _ body
    intro c last v grows inner
    exact ⟨readvBody _ (h.quiet grows.quiet (SoloNotify.grows grows)) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner,trivial⟩

private theorem pipeSignal {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (target : Tid) (receiver : Task) :
    Files.WriteActions.KernelKeeps (SoloRawR tid) (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out old ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have base : SoloRawR tid mid.kernel := eq ▸ old
  cases delivery with
  | dropped => cases tail; exact base
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨⟨⟨base.1.1.1.modifyTask target _ (fun _ => rfl),base.1.1.2.1.modify target _ (fun _ ok => ok),base.1.1.2.2⟩,?_⟩,
      base.2.modifySame target _ (fun _ => rfl) (fun _ => rfl)⟩
    intro t tab fd slot f row atTable desc hit
    rw [task?_modifyTask] at row
    split at row
    · subst target
      obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
      exact base.1.2 found atTable desc hit
    · exact base.1.2 row atTable desc hit
  | fatal =>
    obtain ⟨caller,next,read,fatal⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    exact soloFatalR ordinary _ _ base fatal

private theorem notifyAfter (id : PipeId) (first : Bool) : Keeps
    ((lx_notifyAfterWrite%) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | robust_io_step

private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible exact Procs.action_read Reads.space | robust_io_step

private theorem pipeReadState (id : PipeId) : Reads
    ((lx_pipeOf%) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem discardAnswer : Keeps (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

private theorem peeked (count : Nat) : Keeps (peekAnswers count) := by
  unfold peekAnswers
  repeat' robust_io_step

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice (chunks : Nat) : Keeps (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | robust_io_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id bs n written first)
    {c last : Context} {out} (h : SoloRawR tid c.kernel)
    (ran : ((lx_writePass%)
      file opened id bs n written first).run c = .ok (out,last)) : SoloRobust last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have base : SoloRawR tid mid.kernel := pipeReadState id got ▸ h
  have tail := Transfers.run_get_bind rest
  change (ite ((!mid.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run mid = .ok (out,last) at tail
  by_cases missing : (!mid.kernel.pipeHasReader id) = true
  · rw [ite_eq_left missing] at tail
    obtain ⟨who,c1,select,afterSelection⟩ := run_bind_ok tail
    obtain ⟨sameSelection,_⟩ := run_getCurrent select
    subst c1
    obtain ⟨task,c2,read,afterTask⟩ := run_bind_ok afterSelection
    obtain ⟨sameTask,_⟩ := run_getCurrentTask read
    subst c2
    obtain ⟨sent,c3,signal,afterSignal⟩ := run_bind_ok afterTask
    have after := pipeSignal ordinary who task base signal
    obtain ⟨_,c4,notify,finish⟩ := run_bind_ok afterSignal
    have held := notifyAfter id first after.2 notify
    split at finish <;> cases finish <;> exact held
  · rw [ite_eq_right missing] at tail
    have keep : ∀ {α} {op : SysM α} {v}, Keeps op → op.run mid = .ok (v,last) → SoloRobust last.kernel :=
      fun kept acted => kept base.2 acted
    apply keep _ tail
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply writeChoice
      | with_reducible apply setPipe
      | with_reducible apply notifyAfter
      | with_reducible apply notifyReaders
      | with_reducible apply SoloRobust.block
      | with_reducible exact discardAnswer
      | robust_io_step

private theorem writeScalar {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : SoloRawR tid c.kernel) (ran : (Pipe.write file opened id buf n).run c = .ok (out,last)) :
    SoloRobust last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact h.2
  · exact writePass ordinary _ _ _ _ _ _ _ h ran

private theorem writeVector {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : SoloRawR tid c.kernel) (ran : (Pipe.vector file opened id buf n true).run c = .ok (out,last)) :
    SoloRobust last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have after : SoloRawR tid mid.kernel := Reads.importIovecs _ _ got ▸ h
  cases v <;> dsimp only at rest
  · cases rest; exact after.2
  · cases rest; exact after.2
  · exact writePass ordinary _ _ _ _ _ _ _ after rest

/-- At a safe solo cut the engine can write only to a pipe. Both regular
descriptions are read-only, independently of their descriptor numbers. -/
private def WritablePipes (tid : Tid) (k : KernelData) : Prop :=
  ∀ {t tab fd slot f}, k.task? tid = some t → k.fileTable? t.fileTable = some tab →
    tab.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    f.Writable → ∃ p, f.target = .pipe p

private theorem WritablePipes.atPrefix {loaded tid ports past s} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    WritablePipes tid s.external := by
  have cut := (extend_solo_prefix hist prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  intro t tab fd slot f row atTab desc hit writable
  have seen : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
    simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,row,atTab,desc,Option.bind_some,hit]
  rcases opened _ _ seen with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨_,ro⟩
  · exact ⟨_,hp⟩
  · exact ⟨_,hp⟩
  · rcases writable.2 with one | two <;> omega

private theorem WritablePipes.grows {tid k u} (h : WritablePipes tid k) (g : KernelFrame.Grows k u) :
    WritablePipes tid u := by
  apply g.induct_state (A := WritablePipes tid) @h
  intro v id start count region hit old
  unfold StackGrowth.grow
  split <;> exact old

private theorem writableTarget {ctx : Context} {tid} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : WritablePipes tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) (access : WriteAccess d) : ∃ p, d.openFile.target = .pipe p := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨_,row,atTable⟩ := found
  exact files row atTable d.descriptorPresent d.openFilePresent access.writable

private theorem writeBody {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Write.Arguments) {ctx last : Context} {out}
    (h : SoloRawR tid ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : SoloRobust last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : SoloRawR tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access.toWriteAccess
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | exact writeScalar ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

private theorem writevBody {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Writev.Arguments) {ctx last : Context} {out}
    (h : SoloRawR tid ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : SoloRobust last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : SoloRawR tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | exact writeVector ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)


set_option maxHeartbeats 700000 in
theorem writeReplyR {loaded tid ports past s nr raw ans cpu r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloRawR tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : s.external.current = some tid) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw ans cpu = .ok r) : SoloRobust r.kernel := by
  have files : WritablePipes tid s.external := WritablePipes.atPrefix safe hist before
  rcases number with rfl | rfl
  · apply (dispatchN (handler := fun a => growingStacks (Write.execute (.decode a)))
      (R := SoloRobust) (post := fun _ => True) rfl _ SoloRobust.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloRobust u ∧ True) _ body
    intro c last v grows inner
    exact ⟨writeBody ordinary _ (h.quiet grows.quiet (SoloNotify.grows grows)) (files.grows grows) (grows.quiet.current.trans cur) inner,trivial⟩
  · apply (dispatchN (handler := fun a => growingStacks (Writev.execute (.decode a)))
      (R := SoloRobust) (post := fun _ => True) rfl _ SoloRobust.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloRobust u ∧ True) _ body
    intro c last v grows inner
    exact ⟨writevBody ordinary _ (h.quiet grows.quiet (SoloNotify.grows grows)) (files.grows grows) (grows.quiet.current.trans cur) inner,trivial⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloIOR
