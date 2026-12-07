import ProvableZdr.Llama2c.CallLegs.RowReceipts

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open Spec Spec.Llama2c Concrete

/-- The instruction decision that executes this invocation's native RET.
    A reschedule or expiry at the RET boundary stays inside the invocation. -/
def AllocatorRetDecision {img : Image KernelData} (l : Launch) (stack : List (Frame KernelData))
    (x : State img) (d : Decision) : Prop :=
  ∃ i t out, d = .run i ∧ Running x l.tid t ∧ ReturnThread img stack out t

/-- A physical decision prefix of one invocation. The starting VM, caller
    stack and entry prefix are fixed for the entire walk. The current VM may
    be pending in the kernel. Executing the matching native RET ends the walk. -/
inductive AllocatorInterior {img : Image KernelData} (l : Launch) (G : Image.Instrs engineMachine img)
    (entry : List Decision) (start : State img) (stack : List (Frame KernelData)) :
    List Decision → State img → Prop where
  | entryState (live : (Ladder.trace P l.initial entry).ending = .exhausted)
      (atEntry : atPrefix l entry = start.machine) : AllocatorInterior l G entry start stack entry start
  | step {now x y d} (prior : AllocatorInterior l G entry start stack now x)
      (beforeRet : ¬ AllocatorRetDecision l stack x d)
      (go : (linuxUserVM img G.knows).step x d = .next y []) :
      AllocatorInterior l G entry start stack (now ++ [d]) y

theorem AllocatorInterior.physical {img : Image KernelData} {l : Launch} {G : Image.Instrs engineMachine img}
    {entry start stack now x}
    (h : AllocatorInterior l G entry start stack now x) :
    (Ladder.trace P l.initial now).ending = .exhausted ∧ atPrefix l now = x.machine := by
  induction h with
  | entryState live eqn => exact ⟨live, eqn⟩
  | step prior beforeRet go ih =>
    have next := (step_next go).1
    rw [← ih.2] at next
    exact rowPrefixNext ih.1 next

/-- The allocator implementation establishes this bound once per admitted
    invocation. Its domain includes the entry, the pre-RET instruction and
    all intervening kernel phases. -/
def AllocatorStackBound {img : Image KernelData} (l : Launch) (G : Image.Instrs engineMachine img)
    (entry : List Decision) (start : State img) (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x}, AllocatorInterior l G entry start stack now x →
    (reg (atPrefix l now) .rsp).toNat ≤ (reg (atPrefix l entry) .rsp).toNat

end ProvableZdr.Llama2c.Composition.CallLegs
