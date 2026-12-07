import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.CopyFrame
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeFrame
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadHandlers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadOperations
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Quiet.Handlers.Walk

private theorem copyIf {k u : KernelData} {p : Prop} [Decidable p] {a bs}
    (h : (if p then k.copyToUser a bs else none) = some u) : TransferFrame k u := by
  split at h
  · exact TransferFrame.copy h
  · contradiction

local macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| first
    | exact TransferFrame.refl _
    | exact TransferFrame.copy (by assumption)
    | exact copyIf (by assumption)
    | exact TransferFrame.failed _ _ _)

set_option maxHeartbeats 1500000 in
/-- lean-x86: `scatterWithCount` stores each buffer's share with `writeUserBytesEnd`
(`writeUserBytesWithCount` is now its `== .completed`). -/
theorem ended (a bs n full) : Walk.Act TransferFrame (writeUserBytesEnd a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (ended _ _ _ _))

set_option maxHeartbeats 1500000 in
theorem counted (a bs n full) : Walk.Act TransferFrame (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (counted _ _ _ _))

-- lean-x86: `scatterWithCount` also takes the count the reply reports.
private theorem scatter (bs bytes count) :
    Walk.Act TransferFrame (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) :=
  Walk.Act.of_from fun _ => by unfold LinuxUser.Syscalls.Files.scatterWithCount; repeat' jwalk

private theorem liftPipe {α : Type} {op : SysM α} (h : Walk.Act PipeEdit op) :
    Walk.Act TransferFrame op := fun run => (h run).transferFrame

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (scatter _ _ _)
    | with_reducible exact Walk.From.of_act (liftPipe
        ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
          ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit.putPipe) _ _))
    | with_reducible exact Walk.From.of_act (liftPipe
        ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
          ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit.notifyReaders) _))
    | with_reducible exact Walk.From.of_act (liftPipe
        ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
          ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit.notifyWriters) _))
    | with_reducible exact Walk.From.of_act (liftPipe
        ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
          ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit.blockRun) _)))

set_option maxHeartbeats 2000000 in
theorem pipeRead a b c d e : Walk.Act TransferFrame (Pipe.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.read; repeat' jwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pipeRead _ _ _ _ _))

set_option maxHeartbeats 2000000 in
theorem pipeVector f opened id v n : Walk.Act TransferFrame (Pipe.vector f opened id v n false) := by
  intro c last out ran
  unfold Pipe.vector at ran
  obtain ⟨which,mid,imported,tail⟩ := Walk.run_bind_ok ran
  have intact := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs v n.toNat imported
  cases which with
  | failed | empty => cases tail; exact intact ▸ TransferFrame.refl _
  | imported iter =>
    have pass : Walk.Act TransferFrame ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
        f opened id iter.buffers iter.request) := Walk.Act.of_from fun _ => by repeat' jwalk
    exact intact ▸ pass tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadOperations
