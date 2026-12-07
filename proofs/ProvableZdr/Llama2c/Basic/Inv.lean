import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Basic.Space
import ProvableZdr.Spec.Llama2c.TtyLaunch
import ProvableZdr.Linux.CallSteps

/-! Boundary invariant at release function and syscall boundaries. Heap and
stdio predicates can include the workstreams' ghost state by closure. -/
namespace ProvableZdr.Llama2c

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

structure L2Inv (HeapInv StdioInv : KernelData → Prop) (initial current : KernelState)
    (tid : Tid) (pty : TtyId) (checkpoint tokenizer : FileId) : Prop where
  heap : HeapInv current.external
  stdio : StdioInv current.external
  safe : Spec.Llama2c.TtySafe initial current tid pty checkpoint tokenizer
  filesApart : Basic.Space.FilesApart current.external
  mxcsr : current.MXCSR.extractLsb' 7 6 = 63
  fcw : FcwMasked current.FP87_Control
  df : current.RFLAGS.DF = 0

/-- Insert a counted pure call under the caller's stack. It consumes only
instruction steps and leaves the syscall observation accumulator intact. -/
theorem SatisfiesWithin.callSteps {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {B : S.Ctx → Nat} (contract : SatisfiesWithin img f S B)
    {c : S.Ctx} {args : Regs} {k : KernelData} (pre : S.pre c args k)
    (stack : List (Frame KernelData)) {K : Knows} (L : Lifting img K) (tid : Tid)
    {α : Type} (obs : KernelState → Decision → List α) (keep : (KernelData → Prop) → Prop)
    (acc : List α) :
    ∃ t, Thread.enterFn img f args k stack = some t ∧
      CallSteps L tid obs keep (fun seen u => seen = acc ∧
        ∃ o, S.post c o ∧ u.step img = Thread.ret img stack o) (B c) acc t := by
  obtain ⟨o, post, t, n, u, entry, bound, steps, ret⟩ := contract.under pre stack
  refine ⟨t, entry, CallSteps.mono (CallSteps.steps steps (n := 0) (.stop ⟨rfl, o, post, ret⟩)) ?_⟩
  omega

/-- For the invariant-aware game the caller also supplies preservation along
the actual instruction prefixes. A pure contract's final footprint alone does
not establish that an intermediate store preserves the invariant. -/
theorem steps_gameI {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {keep : (KernelData → Prop) → Prop} {inv : KernelData → Prop}
    {Q : List α → Thread KernelData → Prop} {acc : List α} {k n : Nat}
    {t u : Thread KernelData} (steps : StepsN img k t u)
    (prefixInv : ∀ j v, j ≤ k → StepsN img j t v → inv v.cursor.store)
    (tail : Linux.CallStepsI L tid obs keep inv Q n acc u) :
    Linux.CallStepsI L tid obs keep inv Q (k + n) acc t := by
  induction steps with
  | zero => simpa using tail
  | @succ k a b c step rest ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    exact .step step (prefixInv 1 b (by omega) (.succ step (.zero _)))
      (ih (fun j v hj path => prefixInv (j + 1) v (by omega) (.succ step path)) tail)

/-- Use a bounded pure contract directly in the prefix-invariant game. The
preservation premise ranges only over prefixes of its actual pre-return run. -/
theorem SatisfiesWithin.toCallStepsI {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {B : S.Ctx → Nat} (contract : SatisfiesWithin img f S B)
    {c : S.Ctx} {args : Regs} {k : KernelData} (pre : S.pre c args k)
    (stack : List (Frame KernelData)) {K : Knows} (L : Lifting img K) (tid : Tid)
    {α : Type} (obs : KernelState → Decision → List α) (keep : (KernelData → Prop) → Prop)
    (inv : KernelData → Prop) (acc : List α)
    (preserve : ∀ t n u o, Thread.enterFn img f args k stack = some t →
      n ≤ B c → StepsN img n t u → S.post c o → u.step img = Thread.ret img stack o →
      ∀ j v, j ≤ n → StepsN img j t v → inv v.cursor.store) :
    ∃ t, Thread.enterFn img f args k stack = some t ∧
      Linux.CallStepsI L tid obs keep inv (fun seen u => seen = acc ∧
        ∃ o, S.post c o ∧ u.step img = Thread.ret img stack o) (B c) acc t := by
  obtain ⟨o, post, t, n, u, entry, bound, steps, ret⟩ := contract.under pre stack
  refine ⟨t, entry, Linux.CallStepsI.mono (steps_gameI steps
    (preserve t n u o entry bound steps post ret) (n := 0) (.stop ⟨rfl, o, post, ret⟩)) ?_⟩
  omega

end ProvableZdr.Llama2c
