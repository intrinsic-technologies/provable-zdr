import ProvableZdr.Llama2c.ChatLoop.Loop.State

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Output (atAction)

/-- Budget from a loop-limit test with `remaining` model positions still to
    run. The final test and trailing putchar/free have their own allowance. -/
def remainingBudget (body finish : Nat) : Nat → Nat
  | 0 => 5 + finish
  | n+1 => 5 + body + remainingBudget body finish n

/-- At most 511 further model calls follow the first sampled position. Only
    single-position continuations are required. Each one supplies the actual
    model input, greedy finish and output registers at the next limit test. -/
theorem fromLimitWith {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (c : Context) (st : List (Frame KernelData)) (body finish : Nat)
    (S : Nat → Regs → KernelData → Prop)
    (boundWord : ∀ {pos v m}, S pos v m → Readable m (word v 4+44) 4 ∧ memLoad m (word v 4+44) 32 = 512)
    (advancedState : ∀ {pos s v w m}, S pos v m → Output.Limit.Advanced s v w → S pos w m)
    (finishedState : ∀ {pos v w m}, S pos v m → Keep v w → w[22] = v[22] → S pos w m)
    (carry : List α → KernelData → Prop)
    (tailGame : ∀ acc v m, S 512 v m → carry acc m →
      CallsSegment L c.tid obs Q finish acc (Output.Limit.finalLine v m st))
    (one : ∀ pos acc v m, 0 < pos → pos < 512 → S pos v m → carry acc m →
      (word v 5).setWidth 32 = BitVec.ofNat 32 pos → ∀ b,
      (∀ acc' model start sampled w store,
        (ForwardSite.position .subsequent model).toNat = pos →
        ForwardSite.Sampled .subsequent model sampled start → AtLimit .subsequent sampled w →
        S (pos+1) w store → carry acc' store →
        CallsSegment L c.tid obs Q b acc' (atAction .subsequent .next w store st)) →
      CallsSegment L c.tid obs Q (body+b) acc
        (if Output.Limit.wantsUser v then Guide.start .again v m st else Assistant.choose v m st))
    {s pos v m acc} (live : S pos v m) (history : carry acc m)
    (rank : (Output.Limit.position s v).toNat = pos) (started : 0 < pos) (bound : pos ≤ 512) :
    CallsSegment L c.tid obs Q (remainingBudget body finish (512-pos)) acc (atAction s .next v m st) := by
  suffices run : ∀ left, pos+left=512 →
      CallsSegment L c.tid obs Q (remainingBudget body finish left) acc (atAction s .next v m st) by
    exact run _ (by omega)
  intro left
  induction left generalizing s pos v m acc with
  | zero =>
    intro eq
    have done_ : pos = 512 := by omega
    rw [done_] at live rank
    have hit : Output.Limit.position s v = 512 := BitVec.toNat_inj.mp rank
    obtain ⟨rd, wordEq⟩ := boundWord live
    obtain ⟨w, ⟨j, hj, path⟩, last, _⟩ := Output.Limit.release s v m st rd wordEq
    rw [ite_eq_left (beq_iff_eq.mpr hit)] at path
    obtain ⟨kept, df⟩ := last hit
    apply (CallsInvariant.steps (fun loc => ?_) path (tailGame acc w m (finishedState live kept df) history)).mono
      (by change j+finish ≤ 5+finish; omega)
    exact loc "chat" _ (Output.nextLabel s) _ ForwardSite.lookup (by cases s <;> rfl)
  | succ left ih =>
    intro eq
    have short : pos < 512 := by omega
    have more : Output.Limit.position s v ≠ 512 := by
      intro hit; rw [hit] at rank; change 512 = pos at rank; omega
    obtain ⟨rd, wordEq⟩ := boundWord live
    obtain ⟨w, ⟨j, hj, path⟩, _, moved⟩ := Output.Limit.release s v m st rd wordEq
    rw [ite_eq_right (fun h => more (beq_iff_eq.mp h))] at path
    have advanced := moved more
    have turn : Output.Limit.wantsUser w = Output.Limit.wantsUser v := by
      unfold Output.Limit.wantsUser word; rw [advanced.turn]
    rw [← turn] at path
    have ebp : (word w 5).setWidth 32 = BitVec.ofNat 32 pos := by
      rw [advanced.position]
      apply BitVec.toNat_inj.mp
      rw [rank, BitVec.toNat_ofNat]; omega
    have game := one pos acc w m started short (advancedState live advanced) history ebp
      (remainingBudget body finish left) (fun acc' model start sampled result store input sample end_ state kept => by
        have fit : (ForwardSite.position .subsequent model).toNat < 512 := input ▸ short
        have step := (progress sample end_ fit).1
        rw [input] at step
        exact ih state kept step (by omega) (by omega) (by omega))
    apply (CallsInvariant.steps (fun loc => ?_) path game).mono
      (by change j+(body+remainingBudget body finish left) ≤ 5+body+remainingBudget body finish left; omega)
    exact loc "chat" _ (Output.nextLabel s) _ ForwardSite.lookup (by cases s <;> rfl)

/-- Specialization for the original loop-state representation. -/
theorem fromLimit {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (c : Context) (st : List (Frame KernelData)) (body finish : Nat)
    (carry : List α → KernelData → Prop)
    (tailGame : ∀ acc v m, State c 512 v m → carry acc m →
      CallsSegment L c.tid obs Q finish acc (Output.Limit.finalLine v m st))
    (one : ∀ pos acc v m, 0 < pos → pos < 512 → State c pos v m → carry acc m →
      (word v 5).setWidth 32 = BitVec.ofNat 32 pos → ∀ b,
      (∀ acc' model start sampled w store,
        (ForwardSite.position .subsequent model).toNat = pos →
        ForwardSite.Sampled .subsequent model sampled start → AtLimit .subsequent sampled w →
        State c (pos+1) w store → carry acc' store →
        CallsSegment L c.tid obs Q b acc' (atAction .subsequent .next w store st)) →
      CallsSegment L c.tid obs Q (body+b) acc
        (if Output.Limit.wantsUser v then Guide.start .again v m st else Assistant.choose v m st))
    {s pos v m acc} (live : State c pos v m) (history : carry acc m)
    (rank : (Output.Limit.position s v).toNat = pos) (started : 0 < pos) (bound : pos ≤ 512) :
    CallsSegment L c.tid obs Q (remainingBudget body finish (512-pos)) acc (atAction s .next v m st) :=
  fromLimitWith c st body finish (State c) State.boundWord State.advanced State.finished carry tailGame one
    live history rank started bound

end ProvableZdr.Llama2c.ChatLoop.Loop
