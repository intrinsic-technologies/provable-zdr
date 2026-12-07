import ProvableZdr.Gate.Proof.Machine.Extra.IoReply

/-! The five cases of the I/O reply obligations. Each case retains the pending call,
its invariant and its exact successful execution. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

abbrev ReplyPost := Outcome → Tid → RawArguments → KernelData → KernelData → Prop

def RowsSocketsDescriptions : ReplyPost := fun outcome _ raw k u =>
  outcome ≠ .exits → IoRows k u ∧ IoSockets raw k u ∧ IoDescriptions k u

def FileSystemAway : ReplyPost := fun _ tid _ k u =>
  ∀ ino, (tid ≠ pid1 ∨ ino ≠ 7) →
    u.fileSystem.metadata.get? ino = k.fileSystem.metadata.get? ino ∧
    u.fileSystem.contents.get? ino = k.fileSystem.contents.get? ino

def ForNumber (n : Nat) (post : ReplyPost) : Prop :=
  ∀ {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → IoSites h s → s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat = n →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    post r.outcome tid (Engine.syscallArguments call.entry.context) s.external r.kernel

structure ByHandler (post : ReplyPost) : Prop where
  read : ForNumber 0 post
  write : ForNumber 1 post
  openFile : ForNumber 2 post
  readv : ForNumber 19 post
  writev : ForNumber 20 post

private theorem split_numbers (post : ReplyPost) :
    (∀ {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid),
      Invariant installed h s w → MachineInv s → IoSites h s → s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      post r.outcome tid (Engine.syscallArguments call.entry.context) s.external r.kernel) ↔ ByHandler post := by
  constructor
  · intro all
    have one {n : Nat} (mem : n ∈ ([0, 1, 2, 19, 20] : List Nat)) : ForNumber n post := by
      intro h s w tid answers r call inv mi sites pending number ran
      exact all call inv mi sites pending (number ▸ mem) ran
    exact ⟨one (by decide), one (by decide), one (by decide), one (by decide), one (by decide)⟩
  · intro cases h s w tid answers r call inv mi sites pending member ran
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with nr | nr | nr | nr | nr
    · exact cases.read call inv mi sites pending nr ran
    · exact cases.write call inv mi sites pending nr ran
    · exact cases.openFile call inv mi sites pending nr ran
    · exact cases.readv call inv mi sites pending nr ran
    · exact cases.writev call inv mi sites pending nr ran

theorem replyFrames_iff : IoReplyFrames ↔ ByHandler RowsSocketsDescriptions :=
  split_numbers RowsSocketsDescriptions

theorem fileSystem_iff : IoFileSystem ↔ ByHandler FileSystemAway :=
  split_numbers FileSystemAway

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
