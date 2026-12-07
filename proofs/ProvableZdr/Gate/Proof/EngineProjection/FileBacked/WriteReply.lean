import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.WriteSignal

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay
open BufferAction
open Sub.IoRetry.GrewWalk

private abbrev WritableRows :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes)

private abbrev Phase (tid : Tid) (k : KernelData) := ∀ t, k.task? tid = some t → FatalSource t.phase

private theorem bufferBranch {base α} (p : Prop) [Decidable p] (a b : SysM α)
    (left : BufferAction base a) (right : BufferAction base b) : BufferAction base (if p then a else b) := by
  split <;> assumption

private theorem invalidTail {base α β} (f : α → SysM β) : BufferAction base (throw (.input .invalid) >>= f) := by
  constructor
  · rintro _ _ _ _ ⟨⟩
  · rintro _ _ _ _ _ _ ⟨⟩

private theorem dropped {base} {α : Type} {op : SysM α} (kept : BufferAction base op) :
    BufferAction base (discard op) := by
  show BufferAction base (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | buffer_step

-- lean-x86: a pipe write reads its outcome (`Pipe.WriteChoice.read`) from the reply.
private theorem writeChoice {base} (chunks : Nat) : BufferAction base (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' first | with_reducible exact dropped BufferAction.answer | buffer_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass {base tid c} (old : SoloRaw tid c.kernel) (prior : CopyStep base c.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : Phase tid c.kernel) (file opened id bs n written first) :
    Attempt base c ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id bs n written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  apply Attempt.bindAt (pipeOf id) prior
  intro pipe mid got
  have eq := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
    ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.pipeReadState) id got
  have held : CopyStep base mid.kernel := eq ▸ prior
  apply Attempt.getAt
  change Attempt base mid (ite ((!mid.kernel.pipeHasReader id) = true) _ _)
  by_cases missing : (!mid.kernel.pipeHasReader id) = true
  · rw [ite_eq_left missing]
    apply Attempt.bindAt (quietPacket (fun _ => Own.curr)) held
    intro who c1 selected
    obtain ⟨same,_⟩ := run_getCurrent selected
    subst c1
    apply Attempt.bindAt (quietPacket (fun _ => Own.task)) held
    intro task c2 found
    obtain ⟨same,_⟩ := run_getCurrentTask found
    subst c2
    apply brokenPipe (eq ▸ old) held ordinary (eq ▸ cur) (eq ▸ pending) who task id first _
  · rw [ite_eq_right missing]
    apply Attempt.ofAction _ held
    repeat' first | with_reducible apply invalidTail | with_reducible apply bufferBranch
                  | with_reducible apply BufferAction.readBuffers | with_reducible apply setPipe
                  | with_reducible apply notifyAfter | with_reducible apply notifyReaders
                  | with_reducible apply BufferAction.block | with_reducible apply writeChoice | buffer_step

private theorem scalar {base tid c} (old : SoloRaw tid c.kernel) (prior : CopyStep base c.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : Phase tid c.kernel) (file opened id buf n) :
    Attempt base c (Pipe.write file opened id buf n) := by
  unfold Pipe.write
  dsimp +zetaHave only
  split
  · exact Attempt.ofAction (.ret _) prior
  · exact writePass old prior ordinary cur pending ..

private theorem vector {base tid c} (old : SoloRaw tid c.kernel) (prior : CopyStep base c.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : Phase tid c.kernel) (file opened id buf n) :
    Attempt base c (Pipe.vector file opened id buf n true) := by
  unfold Pipe.vector
  apply Attempt.bindAt (BufferAction.importIovecs ..) prior
  intro imported mid copied
  have eq := Walk.Reads.importIovecs _ _ copied
  have next : CopyStep base mid.kernel := eq ▸ prior
  cases imported <;> dsimp only
  · exact Attempt.ofAction (.ret _) next
  · exact Attempt.ofAction (.ret _) next
  · exact writePass (eq ▸ old) next ordinary (eq ▸ cur) (eq ▸ pending) ..

private theorem writeBody {tid} (a : Write.Arguments) (c : Context)
    (old : SoloRaw tid c.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : Phase tid c.kernel) (files : WritableRows tid c.kernel) : Attempt c.kernel c (Write.execute a) := by
  unfold Write.execute
  apply Attempt.getAt
  dsimp only
  apply Attempt.front
  intro tab sp selected mid found same
  have prior : CopyStep c.kernel mid.kernel := .tables (congrArg memoryTables same)
  cases selected with
  | none => exact Attempt.ofAction (.ret _) prior
  | some d =>
    apply Attempt.bindAt (checkWriteBuf _ _ _ _) prior
    intro checked after test
    have eq := (Transfers.checkedWrite _ _ _ _ test).trans same
    have next : CopyStep c.kernel after.kernel := .tables (congrArg memoryTables eq)
    cases checked with
    | error err => exact Attempt.ofAction (.ret _) next
    | ok access =>
      obtain ⟨id,pipe⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writableTarget) cur files found d access.toWriteAccess
      dsimp only
      try simp only [pure_bind]
      unfold FileOperations.write
      split <;> first
        | exact scalar (eq ▸ old) next ordinary (eq ▸ cur) (eq ▸ pending) ..
        | (rename_i target; rw [pipe] at target; contradiction)

private theorem writevBody {tid} (a : Writev.Arguments) (c : Context)
    (old : SoloRaw tid c.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : Phase tid c.kernel) (files : WritableRows tid c.kernel) : Attempt c.kernel c (Writev.execute a) := by
  unfold Writev.execute
  apply Attempt.getAt
  dsimp only
  apply Attempt.front
  intro tab sp selected mid found same
  have prior : CopyStep c.kernel mid.kernel := .tables (congrArg memoryTables same)
  cases selected with
  | none => exact Attempt.ofAction (.ret _) prior
  | some d =>
    apply Attempt.bindAt (checkWriteVec _ _) prior
    intro checked after test
    have eq := (Transfers.checkedWriteVector _ _ test).trans same
    have next : CopyStep c.kernel after.kernel := .tables (congrArg memoryTables eq)
    cases checked with
    | error err => exact Attempt.ofAction (.ret _) next
    | ok access =>
      obtain ⟨id,pipe⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writableTarget) cur files found d access
      dsimp only
      try simp only [pure_bind]
      unfold FileOperations.writev
      split <;> first
        | exact vector (eq ▸ old) next ordinary (eq ▸ cur) (eq ▸ pending) ..
        | (rename_i target; rw [pipe] at target; contradiction)

theorem writeReply {loaded tid ports past s nr raw ans cpu r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : KernelLayout s.external) (facts : SoloRaw tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw ans cpu = .ok r) (active : r.outcome ≠ .exits) : KernelLayout r.kernel := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  have files : WritableRows tid s.external := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
    ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes.atPrefix) safe hist live
  have phaseAt {u} (g : KernelFrame.Grows s.external u) : Phase tid u := by
    intro t hit
    have src : s.external.task? tid = some t := by simpa only [KernelData.task?, g.quiet.tasks] using hit
    cases Option.some.inj (src.symm.trans row)
    exact .inr (.inr ⟨_,phase⟩)
  rcases number with rfl | rfl
  · apply dispatchLayout (handler := fun a => growingStacks (Write.execute (.decode a))) rfl _ ran active
    intro last out tried keep
    exact attemptRetries h (fun grows => writeBody _ _ (facts.quiet grows.quiet) ordinary
      (grows.quiet.current.trans cur) (phaseAt grows)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes.grows) files grows)) tried keep
  · apply dispatchLayout (handler := fun a => growingStacks (Writev.execute (.decode a))) rfl _ ran active
    intro last out tried keep
    exact attemptRetries h (fun grows => writevBody _ _ (facts.quiet grows.quiet) ordinary
      (grows.quiet.current.trans cur) (phaseAt grows)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.WritablePipes.grows) files grows)) tried keep

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
