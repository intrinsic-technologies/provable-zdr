import ProvableZdr.Llama2c.ChatLoop.Public.State
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeGame

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

/-- Native prompt, model/output and tail segments at their reached stores. -/
structure PipePaths (cost : Costs) (a : Activation) {K : Knows} (L : Lifting Img.image K) (st : Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) : Prop where
  first : ∀ o H' rs v, Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule →
    let c := a.loop (word o.values 0)
    let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
    ∀ b, (∀ acc w k H phase epoch user, CountEntry c false 0 w k → ReservedPipeMemoryAt a.launch c k H phase epoch user 1 → a.persistent k → Logged obs base acc →
      pipeSpent a.launch k≤pipeSpent a.launch a.caller.mem+guideBytes 0 true →
      CallsSegment L a.tid obs Q b acc (Assistant.count false w k st)) →
    CallsSegment L a.tid obs Q (cost.initialPrompt+b) (base++callsObserved obs rs) (Alloc.guide v (Alloc.bufferSaved a.caller o) st)
  again : ∀ tokens pos acc v m, 0<pos → pos<512 → ReservedPipeState a.launch (a.loop tokens) pos v m → a.persistent m →
    Logged obs base acc → (word v 5).setWidth 32=BitVec.ofNat 32 pos →
    let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
    ∀ b, (∀ a' w k H phase epoch user, CountEntry (a.loop tokens) true pos w k → ReservedPipeMemoryAt a.launch (a.loop tokens) k H phase epoch user (pos+1) →
      a.persistent k → Logged obs base a' → pipeSpent a.launch k≤pipeSpent a.launch m+guideBytes pos true →
      CallsSegment L a.tid obs Q b a' (Assistant.count true w k st)) →
    CallsSegment L a.tid obs Q (cost.laterPrompt+b) acc (Guide.start .again v m st)

  position : ∀ tokens {s pos fresh acc v m H phase epoch user b},
    Selected (a.loop tokens) s pos fresh v m → ReservedPipeMemoryAt a.launch (a.loop tokens) m H phase epoch user (pos+1) →
    a.persistent m → Logged obs base acc → pos < 512 → pipeSpent a.launch m ≤ prefixLimit pos + guideBytes pos fresh →
    let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
    (∀ out w store rs, ForwardSite.Sampled s v out m → AtLimit s out w →
      ReservedPipeState a.launch (a.loop tokens) (pos+1) w store → (a.persistent store ∧ Logged obs base (acc++callsObserved obs rs)) →
      CallsSegment L a.tid obs Q b (acc++callsObserved obs rs) (atAction s .next w store st)) →
    CallsSegment L a.tid obs Q (modelBudget+max 167 (cost.scan+cost.print+cost.flush+67)+b) acc
      ((ForwardSite.block s v m).withStack st)
  finish : ∀ tokens acc v m, PipeState a.launch (a.loop tokens) 512 v m → a.persistent m → Logged obs base acc →
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) finishCost acc (Limit.finalLine v m st)

theorem PipePaths.run {cost a} {K : Knows} {L : Lifting Img.image K} {st : Frames}
    {α : Type} {obs : KernelState → Decision → List α} {base : List α}
    (paths : PipePaths cost a L st obs base) (empty : pipeSpent a.launch a.caller.mem ≤ prefixLimit 0)
    {o H' rs v} (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule) :
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) (cost.initialPrompt+cost.loop)
      (base++callsObserved obs rs) (Alloc.guide v (Alloc.bufferSaved a.caller o) st) := by
  apply paths.first o H' rs v arrived cost.loop
  intro acc w k H phase epoch user entry mem alive log fee
  let tokens := word o.values 0
  have run := fromFirstPipeCount a.launch (a.loop tokens) st a.persistent (Logged obs base)
    (modelBudget+max 167 (cost.scan+cost.print+cost.flush+67)) cost.laterPrompt finishCost
    (paths.position tokens) (paths.again tokens) (paths.finish tokens) entry mem alive log empty fee
  apply run.mono
  simp only [Costs.loop,Costs.position,positionBudget,Nat.add_assoc,Nat.le_refl]

end ProvableZdr.Llama2c.ChatLoop.Public
