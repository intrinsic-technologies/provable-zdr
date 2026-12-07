import ProvableZdr.Llama2c.ChatLoop.Loop.PipeSelect

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Composition

/-- Compose first and later token selection with the 512-position pipe loop.
    The model/output continuation returns the physical state of the next visit. -/
theorem fromFirstPipeCount {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (l : Launch) (c : Context) (st : List (Frame KernelData))
    (persistent : KernelData → Prop) (logged : List α → Prop) (modelOutput prompt finish : Nat)
    (position : ∀ {s pos fresh a regs k h ph epoch user b}, Selected c s pos fresh regs k →
      ReservedPipeMemoryAt l c k h ph epoch user (pos+1) → persistent k → logged a → pos < 512 →
      pipeSpent l k ≤ prefixLimit pos + guideBytes pos fresh →
      (∀ out w store rs, ForwardSite.Sampled s regs out k → AtLimit s out w →
        ReservedPipeState l c (pos+1) w store → (persistent store ∧ logged (a++callsObserved obs rs)) →
        CallsSegment L c.tid obs Q b (a++callsObserved obs rs) (atAction s .next w store st)) →
      CallsSegment L c.tid obs Q (modelOutput+b) a ((ForwardSite.block s regs k).withStack st))
    (again : ∀ pos acc v m, 0 < pos → pos < 512 → ReservedPipeState l c pos v m → persistent m → logged acc →
      (word v 5).setWidth 32 = BitVec.ofNat 32 pos → ∀ b,
      (∀ a w k H phase epoch user, CountEntry c true pos w k → ReservedPipeMemoryAt l c k H phase epoch user (pos+1) → persistent k → logged a →
        pipeSpent l k ≤ pipeSpent l m + guideBytes pos true →
        CallsSegment L c.tid obs Q b a (Assistant.count true w k st)) →
      CallsSegment L c.tid obs Q (prompt+b) acc (Guide.start .again v m st))
    (endGame : ∀ acc v m, PipeState l c 512 v m → persistent m → logged acc →
      CallsSegment L c.tid obs Q finish acc (Limit.finalLine v m st))
    {acc v m H phase epoch user prior} (first : CountEntry c false 0 v m) (mem : ReservedPipeMemoryAt l c m H phase epoch user 1)
    (resource : persistent m) (log : logged acc) (spent : pipeSpent l prior ≤ prefixLimit 0)
    (guide : pipeSpent l m ≤ pipeSpent l prior + guideBytes 0 true) :
    let price := 7 + modelOutput
    CallsSegment L c.tid obs Q (price+remainingBudget (prompt+price) finish 511) acc (Assistant.count false v m st) := by
  let price := 7 + modelOutput
  let carry := fun a k => persistent k ∧ logged a
  have freshGame {later pos a regs k h ph epoch user before_ b} (entry : CountEntry c later pos regs k)
      (held : ReservedPipeMemoryAt l c k h ph epoch user (pos+1)) (alive : persistent k) (observed : logged a) (short : pos<512)
      (cap : pipeSpent l before_ ≤ prefixLimit pos)
      (fee : pipeSpent l k ≤ pipeSpent l before_ + guideBytes pos true)
      (next : ∀ model out w store rs,
        (ForwardSite.position (Assistant.computeSite later) model).toNat=pos →
        ForwardSite.Sampled (Assistant.computeSite later) model out k → AtLimit (Assistant.computeSite later) out w →
        ReservedPipeState l c (pos+1) w store → carry (a++callsObserved obs rs) store →
        CallsSegment L c.tid obs Q b (a++callsObserved obs rs) (atAction (Assistant.computeSite later) .next w store st)) :
      CallsSegment L c.tid obs Q (price+b) a (Assistant.count later regs k st) := by
    obtain ⟨model,⟨j,hj,path⟩,selected⟩ := held.toPipeMemoryAt.select entry st
    have run := position selected held alive observed short (Nat.le_trans fee (Nat.add_le_add_right cap _)) (next model · · · · selected.position)
    apply (CallsInvariant.steps (fun loc => ?_) path run).mono (by dsimp [price]; omega)
    exact loc "chat" _ (Assistant.countLabel later) _ ForwardSite.lookup (by cases later <;> rfl)
  apply freshGame first mem resource log (by decide) spent guide
  intro model out w store rs _ sampled lim state kept
  apply fromLimitWith c st (prompt+price) finish (ReservedPipeState l c) (fun h => h.plain.boundWord) State.advanced State.finished carry (fun a u k h ok => endGame a u k h.plain ok.1 ok.2) _ state kept
    (show (Limit.position .initial w).toNat = 1 from rfl) (by decide) (by decide)
  intro pos a u k positive short head ok bp b next
  cases turn : Limit.wantsUser u with
  | true =>
    simp only [↓reduceIte]
    apply (again pos a u k positive short head ok.1 ok.2 bp (price+b) ?_).mono (by omega)
    intro a' r n h ph epoch user entry held alive observed fee
    exact freshGame entry held alive observed short head.spent fee
      (fun model out w store rs rank sample lim state kept => next _ model n out w store rank sample lim state kept)
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨h,ph,epoch,user,held⟩ := head.memory
    obtain ⟨model,⟨j,hj,path⟩,selected⟩ := head.plain.select bp short st
    have fee : pipeSpent l k ≤ pipeSpent l k + guideBytes pos false := by simp [guideBytes]
    have run := position selected ⟨held.toPipeMemoryAt, held.facts, held.reserve.later (Nat.le_succ _)⟩ ok.1 ok.2 short (Nat.le_trans fee (Nat.add_le_add_right head.spent _))
      (fun out w store rs sample lim state kept => next _ model k out w store selected.position sample lim state kept)
    apply (CallsInvariant.steps (fun loc => ?_) path run).mono (by dsimp [price]; omega)
    exact loc "chat" _ 34 _ ForwardSite.lookup rfl

end ProvableZdr.Llama2c.ChatLoop.Loop
