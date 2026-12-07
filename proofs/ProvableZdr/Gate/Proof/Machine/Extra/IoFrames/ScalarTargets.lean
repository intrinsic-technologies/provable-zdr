import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferRetries
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.SocketReadBody

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The raw descriptor may select one socket. All other sockets retain their rows. -/
def selectedSocket (raw : RawArguments) (k : KernelData) : Option SocketId := do
  let f ← Quiet.rawFile? k raw
  match f.target with
  | .socket sid => some sid
  | _ => none

def ScalarTargets (fd : Nat) (sid : Option SocketId) (k : KernelData) : Prop :=
  ∀ table entry f, k.currentFileTable? = some table → table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some f →
    Transfers.TransferTarget f.target ∧ (∀ id, f.target = .socket id → sid = some id)

theorem scalarTargets_of_call {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (raw : RawArguments) :
    ScalarTargets (raw.arg1.setWidth 32).toNat (selectedSocket raw s.external) s.external := by
  intro table entry f tab desc opened
  refine ⟨KernelFrame.callerTargets mi call _ _ _ _ tab desc opened,?_⟩
  intro id kind
  simp only [selectedSocket,Quiet.rawFile?,tab,Option.bind_eq_bind,Option.bind_some,desc,opened,kind]

theorem ScalarTargets.grow {fd i k} (s : ScalarTargets fd i k) (id start count perms kind) :
    ScalarTargets fd i (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact s

def SelectedFrame : Option SocketId → KernelData → KernelData → Prop
  | none => TransferFrame
  | some sid => VsockFrame sid

theorem SelectedFrame.neutral (id : Option SocketId) {k u} (frame : TransferFrame k u) : SelectedFrame id k u := by
  cases id with
  | none => exact frame
  | some sid => exact VsockFrame.neutral frame

theorem SelectedFrame.reply {s : KernelState} {tid g u} (call : KernelData.PendingSyscall s.external tid)
    (raw : RawArguments) (only : OnlyVsockSockets s.external) (growth : Sub.IoRetry.Grown call.task.space s.external g)
    (host : g.hostFacts = s.external.hostFacts)
    (frame : SelectedFrame (selectedSocket raw s.external) g u) :
    IoRows s.external u ∧ IoSockets raw s.external u ∧ IoDescriptions s.external u := by
  cases choice : selectedSocket raw s.external with
  | none =>
    rw [choice] at frame
    exact TransferFrame.afterGrowth call growth host frame raw only
  | some id =>
    rw [choice] at frame
    have input : ∃ f, Quiet.rawFile? s.external raw = some f ∧ f.target = .socket id := by
      unfold selectedSocket at choice
      obtain ⟨f,found,tag⟩ := Option.bind_eq_some_iff.mp choice
      refine ⟨f,found,?_⟩
      split at tag <;> first | contradiction | (cases tag; assumption)
    exact ((VsockFrame.neutral (TransferFrame.growth call growth host)).trans frame).reply only input

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
