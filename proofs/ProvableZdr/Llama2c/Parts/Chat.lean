import ProvableZdr.Llama2c.ChatLoop.ChatField

/-! Concrete definitions for the chat interior: the walk budget, the chat
    suffix bound and the reachability invariant of the chat walk. -/

namespace ProvableZdr.Llama2c.Parts.Chat

open X86Proofs.VM LinuxUser LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.ChatLoop

/-- Uniform external-step expiry budget at any `.chat` cut: 5-step SIGSEGV fault reserve plus chat's call-step budget, 1 RET step, and all initial armed timers. -/
noncomputable def walkBudget (l : Launch) : Nat :=
  5 + callsBudget Img.image "chat" (Public.spec ((chatCosts l).toPublic l)) 0 + 1 +
    armedCount l.initial.external

/-- Launch-wide chat suffix bound: `walkBudget l + 1`, satisfying `walk.budget + 1 ≤ chatSuffix` by reflexivity and dominating the 5-step certified fault cleanup reserve plus all initial armed timers. -/
noncomputable def chatSuffix (l : Launch) : Nat :=
  walkBudget l + 1

/-- Physical prefixes from entry, stopped before stepping past the chat return. -/
inductive ChatWalkReach (l : Launch) (ds : List Decision) :
    List Decision → State Img.image → Prop where
  | start {t : Thread KernelData}
      (entered : Thread.enterFn Img.image "chat"
        (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
        (atPrefix l ds).external mainCaller = some t) :
      ChatWalkReach l ds [] (launchThread Img.image (atPrefix l ds) l.tid (some t))
  | step {p : List Decision} {x y : State Img.image} {d : Decision}
      (prev : ChatWalkReach l ds p x)
      (notStop : ¬ RowStop l .chat (atPrefix l ds) x.machine)
      (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [])
      (eff : PipeEffects l x.machine d y.machine) :
      ChatWalkReach l ds (p ++ [d]) y

/-- Entry and step use reachability constructors. The main proof strengthens a prefix once to obtain the physical, ranked and ledger facts. -/
def walkInvariant (l : Launch) (ds : List Decision) :
    List Decision → State Img.image → Prop :=
  ChatWalkReach l ds

end ProvableZdr.Llama2c.Parts.Chat
