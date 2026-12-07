import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

private theorem pipeSignal {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (target : Tid) (receiver : Task) :
    Files.WriteActions.KernelKeeps (SoloRaw tid) (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out old ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have base : SoloRaw tid mid.kernel := eq ▸ old
  cases delivery with
  | dropped => cases tail; exact base
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨⟨base.1.1.modifyTask target _ (fun _ => rfl),base.1.2.1.modify target _ (fun _ ok => ok),base.1.2.2⟩,?_⟩
    intro t tab fd slot f row atTable desc hit
    rw [task?_modifyTask] at row
    split at row
    · subst target
      obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
      exact base.2 found atTable desc hit
    · exact base.2 row atTable desc hit
  | fatal =>
    obtain ⟨caller,next,read,fatal⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    exact soloFatalRaw ordinary _ _ base fatal

private theorem notifyAfter (tid : Tid) (id : PipeId) (first : Bool) : Keeps tid
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | solo_io_step

private theorem readBuffers {tid} (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps tid (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible exact Procs.action_read Reads.space | solo_io_step

private theorem pipeReadState (id : PipeId) : Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem discardAnswer {tid} : Keeps tid (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

private theorem peeked {tid} (count : Nat) : Keeps tid (peekAnswers count) := by
  unfold peekAnswers
  repeat' solo_io_step

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice {tid} (chunks : Nat) : Keeps tid (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | solo_io_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id bs n written first)
    {c last : Context} {out} (h : SoloRaw tid c.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id bs n written first).run c = .ok (out,last)) : SoloTransfer tid last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have base : SoloRaw tid mid.kernel := pipeReadState id got ▸ h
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
    have held := notifyAfter tid id first (.inl after) notify
    split at finish <;> cases finish <;> exact held
  · rw [ite_eq_right missing] at tail
    have keep : ∀ {α} {op : SysM α} {v}, Keeps tid op → op.run mid = .ok (v,last) → SoloTransfer tid last.kernel :=
      fun kept acted => kept (.inl base) acted
    apply keep _ tail
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply writeChoice
      | with_reducible apply setPipe
      | with_reducible apply notifyAfter
      | with_reducible apply notifyReaders
      | with_reducible apply SoloTransfer.block
      | with_reducible exact discardAnswer
      | solo_io_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem writeOutcome (f opened id bs n written first) : Ordinary
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) f opened id bs n written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' solo_outcome_step


private theorem writeScalar {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : SoloRaw tid c.kernel) (ran : (Pipe.write file opened id buf n).run c = .ok (out,last)) :
    SoloTransfer tid last.kernel ∧ NoRestore out := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact ⟨.inl h,fun _ _ => nofun,fun _ _ => nofun⟩
  · exact ⟨writePass ordinary _ _ _ _ _ _ _ h ran,writeOutcome _ _ _ _ _ _ _ ran⟩

private theorem writeVector {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : SoloRaw tid c.kernel) (ran : (Pipe.vector file opened id buf n true).run c = .ok (out,last)) :
    SoloTransfer tid last.kernel ∧ NoRestore out := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have after : SoloRaw tid mid.kernel := Reads.importIovecs _ _ got ▸ h
  cases v <;> dsimp only at rest
  · cases rest; exact ⟨.inl after,fun _ _ => nofun,fun _ _ => nofun⟩
  · cases rest; exact ⟨.inl after,fun _ _ => nofun,fun _ _ => nofun⟩
  · exact ⟨writePass ordinary _ _ _ _ _ _ _ after rest,writeOutcome _ _ _ _ _ _ _ rest⟩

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
    (h : SoloRaw tid ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : SoloTransfer tid last.kernel ∧ NoRestore out := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨.inl (same ▸ h),fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : SoloRaw tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨.inl after,fun _ _ => nofun,fun _ _ => nofun⟩
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access.toWriteAccess
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | exact writeScalar ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

private theorem writevBody {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Writev.Arguments) {ctx last : Context} {out}
    (h : SoloRaw tid ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : SoloTransfer tid last.kernel ∧ NoRestore out := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨.inl (same ▸ h),fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : SoloRaw tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨.inl after,fun _ _ => nofun,fun _ _ => nofun⟩
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | exact writeVector ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)


set_option maxHeartbeats 700000 in
theorem writeReply {loaded tid ports past s nr raw ans cpu r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloRaw tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : s.external.current = some tid) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw ans cpu = .ok r) : SoloTransfer tid r.kernel ∧ NoRestore r.outcome := by
  have files : WritablePipes tid s.external := WritablePipes.atPrefix safe hist before
  rcases number with rfl | rfl
  · apply Walk.dispatch_rel (handler := fun a => growingStacks (Write.execute (.decode a)))
      (R := SoloTransfer tid) (post := NoRestore) rfl _ SoloTransfer.quiet ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloTransfer tid u ∧ NoRestore out) _ body
    intro c last v grows inner
    exact writeBody ordinary _ (h.quiet grows.quiet) (files.grows grows) (grows.quiet.current.trans cur) inner
  · apply Walk.dispatch_rel (handler := fun a => growingStacks (Writev.execute (.decode a)))
      (R := SoloTransfer tid) (post := NoRestore) rfl _ SoloTransfer.quiet ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => SoloTransfer tid u ∧ NoRestore out) _ body
    intro c last v grows inner
    exact writevBody ordinary _ (h.quiet grows.quiet) (files.grows grows) (grows.quiet.current.trans cur) inner

end ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO
