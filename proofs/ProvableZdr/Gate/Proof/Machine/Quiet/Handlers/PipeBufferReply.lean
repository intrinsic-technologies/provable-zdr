import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferResume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.ReplyCatalogCases

namespace ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Quiet.Handlers

/-- A result of dispatch on one syscall number in the gate census. -/
def ReplyRow (nr : BitVec 64) : Prop :=
  ∀ {s : KernelState} {raw answers cpu result}, MachineInv s →
    Syscalls.execute s.external nr raw answers cpu = .ok result →
    PreservesBuffers s.external result.kernel

private theorem growing {k u : KernelData} (growth : KernelFrame.Grows k u) : u.pipes = k.pipes := by
  induction growth with
  | refl => rfl
  | grow _ _ _ _ _ _ ih =>
    unfold StackGrowth.grow
    split <;> exact ih

private theorem stored_pipes {k u : KernelData} (kept : KernelFrame.Stored k u) : u.pipes = k.pipes :=
  by
    have equal := congrArg KernelData.pipes kept.fields
    exact equal

/-- Completion preserves the table. A reply to an exiting task can release pipes,
and a reply to a starting task only grows the stack and performs the TID store. -/
theorem reply_of_rows (rows : ∀ n : BitVec 64, n.toNat ∈ gateReplyNumbers → ReplyRow n)
    {s u : KernelState} {answers es} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external := by
  cases KernelFrame.reply mi step with
  | syscall call result pending ran done_ allowed _ _ _ _ _ _ _ _ _ _ _ stored =>
    exact (rows _ allowed mi ran valid).congr (stored_pipes stored)
  | exit result current found phase ran done_ stage release notify stored =>
    obtain ⟨last, body, kernel⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok ran
    have sub := PipeExit.Rows.advanceExit s.external _ (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P})
      (PipesSub.refl _) body
    apply PipeBuffersValid.congr (stored_pipes stored)
    exact (of_sub sub valid).congr (congrArg KernelData.pipes kernel)
  | start current found phase ran done_ stores noStore started tasks groups stored =>
    obtain ⟨v, growth, edited⟩ := stores.edits
    exact ((valid.congr (growing growth)).congr (Sub.CatalogFrames.PipesEq.of_stores edited)).congr
      (stored_pipes stored)

end ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
