import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSiteReturn

/-!
# A blocked allowed call parks the standalone caller

`soloBlockedParks : SoloBlockedParks` (the claim in `Src/SoloSiteReturn.lean`).

The model returns `.blocked` only from `Syscalls.block`, which sets the current task's phase to
`.blocked entry wait`, and from `execve`'s yield, which no allowed number reaches. A pending call
has its caller selected, so `block` parks the caller. The allowed numbers split as in
`siteRawShape`:
- open, close, ioctl, arch_prctl and the basic calls return (`soloOpen`, …), and `exit_group`
  exits (`soloExitGroup`);
- read and readv (`readParks`) and write and writev (`writeParks`) can block only on a pipe, where
  `block` is the pass's last action. A regular file never blocks (`Never`).

`Parks tid op` is the joint fact: from a `SoloTransfer` kernel, a run of `op` that answers
`.blocked` leaves the caller parked. It follows the handler with the `SoloIO.Keeps` frames of
`SoloIO.readReply` and `SoloIO.writeReply` for the steps before the last.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloBlockedParks
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

/-- The caller is parked on a wait. -/
def Parked (tid : Tid) (k : KernelData) : Prop :=
  ∃ t e w, k.task? tid = some t ∧ t.phase = .blocked e w

/-! ## Handlers that never block -/

/-- No successful run answers `.blocked`. -/
def Never (op : SysM Outcome) : Prop :=
  ∀ {c last : Context}, op.run c ≠ .ok (.blocked,last)

theorem Never.bind {α} {a : SysM α} {f : α → SysM Outcome} (tail : ∀ x, Never (f x)) : Never (a >>= f) := by
  intro c last ran
  obtain ⟨x,_,_,done_⟩ := run_bind_ok ran
  exact tail x done_

theorem Never.returns (v : BitVec 64) : Never (pure (.returns v)) := by rintro _ _ ⟨⟩
theorem Never.exits : Never (pure .exits) := by rintro _ _ ⟨⟩
theorem Never.throws (err : Stop) : Never (throw err) := by rintro _ _ ⟨⟩
theorem Never.branch (c : Prop) [Decidable c] (a b : SysM Outcome) (l : Never a) (r : Never b) :
    Never (if c then a else b) := by split <;> assumption

theorem Never.mapReturns (body : SysM (BitVec 64)) : Never (Outcome.returns <$> body) := by
  intro c last ran
  rw [StateT.run_map] at ran
  cases result : body.run c with
  | error stop => rw [result] at ran; cases ran
  | ok pair => obtain ⟨v,mid⟩ := pair; rw [result] at ran; cases ran

macro "never_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Never.returns _
  | with_reducible exact Never.exits
  | with_reducible apply Never.throws
  | with_reducible apply Never.mapReturns
  | with_reducible apply Never.branch
  | with_reducible refine Never.bind (fun _ => ?_)
  | split)

/-! ## Handlers whose blocked answer parks the caller -/

/-- From a `SoloTransfer` kernel, a run of `op` that answers `.blocked` parks the caller. -/
def Parks (tid : Tid) (op : SysM Outcome) : Prop :=
  ∀ {c last : Context}, SoloTransfer tid c.kernel → op.run c = .ok (.blocked,last) → Parked tid last.kernel

theorem Parks.ofNever {tid} {op : SysM Outcome} (never : Never op) : Parks tid op :=
  fun _ ran => (never ran).elim

theorem Parks.bind {tid α} {a : SysM α} {f : α → SysM Outcome} (first : SoloIO.Keeps tid a)
    (rest : ∀ x, Parks tid (f x)) : Parks tid (a >>= f) := by
  intro c last h ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  exact rest x (first h left) right

theorem Parks.returns {tid} (v : BitVec 64) : Parks tid (pure (.returns v)) := Parks.ofNever (Never.returns v)
theorem Parks.exits {tid} : Parks tid (pure .exits) := Parks.ofNever Never.exits
theorem Parks.throws {tid} (err : Stop) : Parks tid (throw err) := Parks.ofNever (Never.throws err)
theorem Parks.branch {tid} (c : Prop) [Decidable c] (a b : SysM Outcome) (l : Parks tid a) (r : Parks tid b) :
    Parks tid (if c then a else b) := by split <;> assumption

/-- `block` parks the selected task, which a `SoloTransfer` kernel names as the caller. -/
theorem Parks.blocking {tid} (w : Wait) : Parks tid (Syscalls.block w) := by
  intro c last held ran
  obtain ⟨_,id,t,e,sel,row,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  have who : id = tid := held.elim (fun h => (h.1.1.owner _ _ row).1)
    (fun ⟨_,_,_,same,_,_⟩ => Option.some.inj (sel.symm.trans same))
  subst id
  exact ⟨_,e,w,by rw [eq,task?_setTask,ite_eq_left rfl],rfl⟩

/-- `return ← op`. -/
theorem Parks.bindRet {tid} {a : SysM Outcome} (first : Parks tid a) : Parks tid (a >>= fun x => pure x) := by
  intro c last h ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  cases right
  exact first h left

macro "parks_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Parks.blocking _
  | with_reducible refine Parks.bindRet (Parks.blocking _)
  | with_reducible exact Parks.returns _
  | with_reducible exact Parks.exits
  | with_reducible apply Parks.throws
  | with_reducible apply Parks.branch
  | with_reducible refine Parks.bind ?_ (fun _ => ?_)
  | split)

/-! ## Pipe reads -/

private theorem readPass {tid} (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) :
    Parks tid ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | parks_step
    | with_reducible apply SoloIO.pipeOf
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.scatterCount)
    -- lean-x86: the reply's count, the discarded copy and the read choice.
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.replyCount)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.drop)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.chosen)
    | with_reducible apply SoloIO.setPipe
    | with_reducible apply SoloIO.notifyReaders
    | with_reducible apply SoloIO.notifyWriters
    | with_reducible apply SoloTransfer.block
    | solo_io_step

private theorem readIterator {tid} (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) :
    Parks tid ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply readPass
    | parks_step
    | with_reducible apply SoloIO.pipeOf
    | solo_io_step

theorem pipeRead {tid} (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    Parks tid (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeReadVector {tid} (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    Parks tid (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible apply readIterator
    | parks_step
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | solo_io_step

theorem readFile {k table} (d : DescriptorContext k table) (space : AddressSpace) (buf n : BitVec 64) :
    Never (Read.executeFile d space buf n) := by
  unfold Read.executeFile
  repeat' never_step

/-- Copy of the private `transferRows` (`SoloRead.lean`). -/
private theorem transferRows {tid} {ctx : Context} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : SoloFileRows tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) :
    (∃ p, d.openFile.target = .pipe p) ∨ ∃ i, d.openFile.target = .file i := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,
    Option.bind_eq_some_iff] at found
  obtain ⟨_,row,tableAt⟩ := found
  exact files row tableAt d.descriptorPresent d.openFilePresent

private theorem readBody {tid} (args : Read.Arguments) {ctx last : Context}
    (h : SoloTransfer tid ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Read.execute args).run ctx = .ok (.blocked,last)) : Parked tid last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : SoloTransfer tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail
    · have kinds := transferRows cur files found d
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact (readFile _ _ _ _ tail).elim
        | exact pipeRead _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody {tid} (args : Readv.Arguments) {ctx last : Context}
    (h : SoloTransfer tid ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Readv.execute args).run ctx = .ok (.blocked,last)) : Parked tid last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : SoloTransfer tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail
    · have kinds := transferRows cur files found d
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact (Never.mapReturns _ tail).elim
        | exact pipeReadVector _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

/-! ## Pipe writes -/

/-- Copy of the private `discardAnswer` (`SoloWrite.lean`). -/
private theorem discardAnswer {tid} : SoloIO.Keeps tid (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass {tid} (file opened id bs n written first) {c last : Context}
    (h : SoloTransfer tid c.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id bs n written first).run c = .ok (.blocked,last)) : Parked tid last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have base : SoloTransfer tid mid.kernel :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.pipeReadState) id got ▸ h
  have tail := Transfers.run_get_bind rest
  change (ite ((!mid.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run mid = .ok (.blocked,last) at tail
  by_cases missing : (!mid.kernel.pipeHasReader id) = true
  · rw [ite_eq_left missing] at tail
    obtain ⟨who,c1,select,afterSelection⟩ := run_bind_ok tail
    obtain ⟨task,c2,read,afterTask⟩ := run_bind_ok afterSelection
    obtain ⟨sent,c3,signal,afterSignal⟩ := run_bind_ok afterTask
    obtain ⟨_,c4,notify,finish⟩ := run_bind_ok afterSignal
    split at finish <;> cases finish
  · rw [ite_eq_right missing] at tail
    revert tail
    suffices parks : Parks tid _ from fun tail => parks base tail
    repeat' first
      | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
          ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.readBuffers)
      | with_reducible apply SoloIO.setPipe
      | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
          ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.notifyAfter)
      | with_reducible apply SoloIO.notifyReaders
      | with_reducible apply SoloTransfer.block
      | with_reducible exact discardAnswer
      -- lean-x86: the write pass's failure choice is read ahead.
      | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
          ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writeChoice)
      -- Keeps steps (and the loop) before any `split`: lean-x86's write loop matches on the
      -- read-ahead `choice` under the `(size, index)` binder, and a `split` there corrupts the term.
      | ((try dsimp only) <;> first
          | with_reducible exact Procs.action_read Walk.Reads.getState
          | with_reducible exact Procs.action_read Walk.Reads.task
          | with_reducible exact Procs.action_read Walk.Reads.answer
          | with_reducible apply Files.WriteActions.KernelKeeps.ret
          | with_reducible apply Files.WriteActions.KernelKeeps.stop
          | with_reducible apply Files.WriteActions.KernelKeeps.branch
          | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
          | with_reducible refine SoloIO.loop _ _ _ (fun _ _ => ?_)
          | with_reducible refine SoloIO.range _ _ _ (fun _ _ => ?_))
      | parks_step
      | solo_io_step

private theorem writeScalar {tid} (file opened id buf n) {c last : Context} (h : SoloTransfer tid c.kernel)
    (ran : (Pipe.write file opened id buf n).run c = .ok (.blocked,last)) : Parked tid last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran
  · exact writePass _ _ _ _ _ _ _ h ran

private theorem writeVector {tid} (file opened id buf n) {c last : Context} (h : SoloTransfer tid c.kernel)
    (ran : (Pipe.vector file opened id buf n true).run c = .ok (.blocked,last)) : Parked tid last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have after : SoloTransfer tid mid.kernel := Reads.importIovecs _ _ got ▸ h
  cases v <;> dsimp only at rest
  · cases rest
  · cases rest
  · exact writePass _ _ _ _ _ _ _ after rest

private theorem writeBody {tid} (args : Write.Arguments) {ctx last : Context}
    (h : SoloTransfer tid ctx.kernel)
    (files : (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes) tid ctx.kernel)
    (cur : ctx.kernel.current = some tid)
    (ran : (Write.execute args).run ctx = .ok (.blocked,last)) : Parked tid last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : SoloTransfer tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail
    · rename_i access
      obtain ⟨id,pipe⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writableTarget) cur files found d access.toWriteAccess
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | exact writeScalar _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

private theorem writevBody {tid} (args : Writev.Arguments) {ctx last : Context}
    (h : SoloTransfer tid ctx.kernel)
    (files : (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes) tid ctx.kernel)
    (cur : ctx.kernel.current = some tid)
    (ran : (Writev.execute args).run ctx = .ok (.blocked,last)) : Parked tid last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : SoloTransfer tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail
    · rename_i access
      obtain ⟨id,pipe⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writableTarget) cur files found d access
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | exact writeVector _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

/-! ## The dispatch -/

/-- `Walk.dispatch_rel` for the joint fact: the driver sweep runs only after a returning handler. -/
theorem dispatchParks {tid k nr raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (.blocked,last) →
      Parked tid last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) (blocked : result.outcome = .blocked) :
    Parked tid result.kernel := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out,ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw,throwThe,MonadExceptOf.throw,Bind.bind,Except.bind] at done
      · cases done; exact ⟨rfl,rfl⟩
    rw [shape.1]
    have isBlocked : out = .blocked := shape.2.symm.trans blocked
    subst isBlocked
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner,mid,bodyRan,rest⟩ := run_bind_ok eq
    cases inner with
    | returns v =>
      have never : ∀ {op : SysM Outcome}, Never op → op.run mid ≠ .ok (.blocked,ctx) := fun n => n
      exact (never (by repeat' never_step) rest).elim
    | blocked =>
      dsimp only at rest
      cases rest
      exact footprint bodyRan
    | exits => dsimp only at rest; cases rest
    | restores _ _ => dsimp only at rest; cases rest
    | executes _ _ => dsimp only at rest; cases rest

set_option maxHeartbeats 700000 in
theorem readParks {tid k nr raw ans cpu r} (h : SoloRaw tid k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) (blocked : r.outcome = .blocked) : Parked tid r.kernel := by
  rcases number with rfl | rfl
  · apply dispatchParks (handler := fun a => growingStacks (Read.execute (.decode a))) rfl _ ran blocked
    intro last body
    apply KernelFrame.stack_retries (Q := fun out u => out = .blocked → Parked tid u) _ body rfl
    intro c last v grows inner isBlocked
    subst isBlocked
    exact readBody _ (.inl (h.quiet grows.quiet)) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner
  · apply dispatchParks (handler := fun a => growingStacks (Readv.execute (.decode a))) rfl _ ran blocked
    intro last body
    apply KernelFrame.stack_retries (Q := fun out u => out = .blocked → Parked tid u) _ body rfl
    intro c last v grows inner isBlocked
    subst isBlocked
    exact readvBody _ (.inl (h.quiet grows.quiet)) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner

set_option maxHeartbeats 700000 in
theorem writeParks {loaded tid ports past s nr raw ans cpu r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloRaw tid s.external) (cur : s.external.current = some tid) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw ans cpu = .ok r) (blocked : r.outcome = .blocked) :
    Parked tid r.kernel := by
  have files : (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes) tid s.external :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes.atPrefix) safe hist before
  rcases number with rfl | rfl
  · apply dispatchParks (handler := fun a => growingStacks (Write.execute (.decode a))) rfl _ ran blocked
    intro last body
    apply KernelFrame.stack_retries (Q := fun out u => out = .blocked → Parked tid u) _ body rfl
    intro c last v grows inner isBlocked
    subst isBlocked
    exact writeBody _ (.inl (h.quiet grows.quiet))
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes.grows) files grows)
      (grows.quiet.current.trans cur) inner
  · apply dispatchParks (handler := fun a => growingStacks (Writev.execute (.decode a))) rfl _ ran blocked
    intro last body
    apply KernelFrame.stack_retries (Q := fun out u => out = .blocked → Parked tid u) _ body rfl
    intro c last v grows inner isBlocked
    subst isBlocked
    exact writevBody _ (.inl (h.quiet grows.quiet))
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes.grows) files grows)
      (grows.quiet.current.trans cur) inner

/-! ## Every allowed number -/

/-- The blocked shape at one allowed number, as `siteRawShape` splits them. -/
theorem parksAt {loaded tid ports past s nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (facts : SoloFacts tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked) :
    Parked tid r.kernel := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRaw tid s.external := ⟨facts,files.nonSocket⟩
  have returning (h : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v) : Parked tid r.kernel := by
    obtain ⟨_,v,out⟩ := h
    rw [out] at blocked
    cases blocked
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSiteReturn
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.siteNumbers) ok with
    read | write | rfl | rfl | rfl | rfl | ⟨rfl,option⟩ | basic
  · exact readParks base files call.selected read ran blocked
  · exact writeParks safe hist before base call.selected write ran blocked
  · obtain ⟨_,out⟩ := soloExitGroup base ordinary ran
    rw [out] at blocked
    cases blocked
  · exact returning (soloOpen base ran)
  · exact returning (soloClose base ran)
  · exact returning (soloIoctl base files call.selected ran)
  · exact returning (soloArch base call option ran)
  · exact returning (soloBasicReply base basic ran)

/-- `SoloBlockedParks`: a blocked outcome of an allowed standalone call parks the caller. -/
theorem soloBlockedParks : SoloBlockedParks := by
  intro loaded tid ports pre s ans call r safe ordinary hist before facts _ ok _ ran blocked
  exact parksAt safe hist before facts ordinary call ok ran blocked

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloBlockedParks
