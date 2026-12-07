import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.IOFront

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay

private theorem readBody {tid} (a : Read.Arguments) (c : Context)
    (cur : c.kernel.current = some tid) (files : SoloFileRows tid c.kernel) : Attempt c.kernel c (Read.execute a) := by
  unfold Read.execute
  apply Attempt.getAt
  dsimp only
  apply Attempt.front
  intro tab sp selected mid found same
  have prior : CopyStep c.kernel mid.kernel := .tables (congrArg memoryTables same)
  cases selected with
  | none => exact Attempt.ofAction (.ret _) prior
  | some d =>
    apply Attempt.bindAt (checkReadBuf _ _ _ _) prior
    intro checked after test
    have eq := (Transfers.checkedRead _ _ _ _ test).trans same
    have next : CopyStep c.kernel after.kernel := .tables (congrArg memoryTables eq)
    cases checked with
    | error err => exact Attempt.ofAction (.ret _) next
    | ok access =>
      have kinds := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.transferRows) cur files found d
      dsimp only
      try simp only [pure_bind]
      unfold FileOperations.read
      split <;> first
        | exact Attempt.ofAction (BufferAction.readFile (.tables rfl) d _ _ _) next
        | exact Attempt.ofAction (BufferAction.pipeScalar ..) next
        | (rcases kinds with ⟨_,hp⟩ | ⟨_,hp⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody {tid} (a : Readv.Arguments) (c : Context)
    (cur : c.kernel.current = some tid) (files : SoloFileRows tid c.kernel) : Attempt c.kernel c (Readv.execute a) := by
  unfold Readv.execute
  apply Attempt.getAt
  dsimp only
  apply Attempt.front
  intro tab sp selected mid found same
  have prior : CopyStep c.kernel mid.kernel := .tables (congrArg memoryTables same)
  cases selected with
  | none => exact Attempt.ofAction (.ret _) prior
  | some d =>
    apply Attempt.bindAt (checkReadVec _ _) prior
    intro checked after test
    have eq := (Transfers.checkedReadVector _ _ test).trans same
    have next : CopyStep c.kernel after.kernel := .tables (congrArg memoryTables eq)
    cases checked with
    | error err => exact Attempt.ofAction (.ret _) next
    | ok access =>
      have kinds := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.transferRows) cur files found d
      dsimp only
      try simp only [pure_bind]
      unfold FileOperations.readv
      rcases kinds with ⟨id,hp⟩ | ⟨id,hp⟩
      · simp only [hp]; exact Attempt.ofAction (BufferAction.pipeVector ..) next
      · simp only [hp]; exact Attempt.ofAction (BufferAction.map _ (BufferAction.readvFile (.tables rfl) d _ _ _)) next

theorem readReply {k tid raw ans cpu r nr} (layout : KernelLayout k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) (active : r.outcome ≠ .exits) : KernelLayout r.kernel := by
  rcases number with rfl | rfl
  · apply dispatchLayout (handler := fun a => growingStacks (Read.execute (.decode a))) rfl _ ran active
    intro last out tried keep
    exact attemptRetries layout (fun grows => readBody _ _ (grows.quiet.current.trans cur) (files.quiet grows.quiet)) tried keep
  · apply dispatchLayout (handler := fun a => growingStacks (Readv.execute (.decode a))) rfl _ ran active
    intro last out tried keep
    exact attemptRetries layout (fun grows => readvBody _ _ (grows.quiet.current.trans cur) (files.quiet grows.quiet)) tried keep

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
