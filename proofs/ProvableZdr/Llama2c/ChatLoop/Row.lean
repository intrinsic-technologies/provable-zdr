import ProvableZdr.Llama2c.ChatLoop.Public.PipePaths
import ProvableZdr.Llama2c.ChatLoop.Loop.OutputPosition
import ProvableZdr.Llama2c.Main.BuildTransformer.Interval
import ProvableZdr.Llama2c.Composition

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Public Composition Composition.Concrete
open Spec
open Musl.Stdio (ChatInputPhase)

/- The callback consumed by `Loop.fromFirstPipeCount` at one sampled
   position.  Keeping this as a named type lets the row owner carry the
   physical output proof independently of the loop packaging. -/
abbrev LoopPositionStep {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α}
    (Q : List α → Thread KernelData → Prop) (l : Launch) (c : Loop.Context)
    (st : List (Frame KernelData))
    (persistent : KernelData → Prop) (logged : List α → Prop)
    (modelOutput _prompt _finish : Nat) : Prop :=
  ∀ {s pos fresh a regs k h ph epoch user b},
    Loop.Selected c s pos fresh regs k →
    Loop.ReservedPipeMemoryAt l c k h ph epoch user (pos + 1) →
    persistent k → logged a → pos < 512 →
    Loop.pipeSpent l k ≤ prefixLimit pos + guideBytes pos fresh →
    (∀ out w store rs, ForwardSite.Sampled s regs out k → Loop.AtLimit s out w →
      Loop.ReservedPipeState l c (pos + 1) w store →
      (persistent store ∧ logged (a ++ callsObserved obs rs)) →
      CallsSegment L c.tid obs Q b (a ++ callsObserved obs rs)
        (atAction s .next w store st)) →
    CallsSegment L c.tid obs Q (modelOutput + b) a
      ((ForwardSite.block s regs k).withStack st)

/- Install the exact callback above into the path record.  The first,
   again and finish components remain those supplied by the row owner. -/
theorem Public.PipePaths.withLoopPosition {cost : Costs} {a : Activation}
    {K : Knows} {L : Lifting Img.image K} {st : Frames}
    {α : Type} {obs : KernelState → Decision → List α} {base : List α}
    (paths : Public.PipePaths cost a L st obs base)
    (position : ∀ tokens, LoopPositionStep (K:=K) (L:=L) (obs:=obs)
      (CallsEnd Img.image outcomes a st a.tid obs base · · K)
      a.launch (a.loop tokens) st
      a.persistent (Logged obs base)
      (Loop.modelBudget + max 167 (cost.scan + cost.print + cost.flush + 67))
      cost.laterPrompt finishCost) :
    Public.PipePaths cost a L st obs base := by
  refine { paths with position := ?_ }
  intro tokens s pos fresh acc v m H phase epoch user b selected mem alive log short fee Q next
  exact position tokens selected mem alive log short fee next

/- Run a path after replacing only its sampled-position callback. -/
theorem Public.PipePaths.runWithLoopPosition {cost : Costs} {a : Activation}
    {K : Knows} {L : Lifting Img.image K} {st : Frames}
    {α : Type} {obs : KernelState → Decision → List α} {base : List α}
    (paths : Public.PipePaths cost a L st obs base)
    (position : ∀ tokens, LoopPositionStep (K:=K) (L:=L) (obs:=obs)
      (CallsEnd Img.image outcomes a st a.tid obs base · · K)
      a.launch (a.loop tokens) st
      a.persistent (Logged obs base)
      (Loop.modelBudget + max 167 (cost.scan + cost.print + cost.flush + 67))
      cost.laterPrompt finishCost)
    (empty : Loop.pipeSpent a.launch a.caller.mem ≤ prefixLimit 0)
    {o H' rs v}
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint
      a.allocationKeep a.tid o H' rs v replyRule) :
    CallsSegment L a.tid obs
      (CallsEnd Img.image outcomes a st a.tid obs base · · K)
      (cost.initialPrompt + cost.loop) (base ++ callsObserved obs rs)
      (Alloc.guide v (Alloc.bufferSaved a.caller o) st) := by
  exact (paths.withLoopPosition position).run empty arrived

/- D's concrete adapter is the output half used at each sampled position. -/
theorem outputStepFromAdmission {K : Knows} {L : Lifting Img.image K} {α : Type}
    {a : Public.Activation} {st : Frames} {obs : KernelState → Decision → List α} {base : List α}
    {tokens : BitVec 64} {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool}
    {acc : List α} {v : Regs} {m : KernelData} {H : Mallocng.HeapState}
    {phase : Musl.Stdio.InputPhase} {pipePhase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {arrays : Compute.Forward.Run.Arrays} {writes : List Range}
    {B : Musl.Fmt.ScanCall → Nat} {b : Nat}
    (selected : Loop.Selected (a.loop tokens) s pos fresh v m)
    (facts : Public.PositionAdmission (K:=K) (L:=L) (arrays:=arrays) (writes:=writes) (B:=B)
      a st obs base tokens s pos fresh acc v m a.caller.mem H phase pipePhase epoch user b)
    (logged : Public.Logged obs base acc) (limit : pos < 512) :
    CallsSegment L a.tid obs
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      (Loop.modelBudget + max 167 (facts.scanBudget + facts.printBudget + facts.flushBudget + 67) + b)
      acc ((ForwardSite.block s v m).withStack st) := by
  exact Loop.positionFromAdmission selected facts logged limit

/- A concrete row proof packages the native call certificate and the
   admission used at every reached entry.  The interval is carried beside
   it so the two obligations cannot be accidentally separated. -/
structure ChatRowInput (l : Launch) (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l) (device : PipeDevice l) : Type 2 where
  G : Image.Instrs engineMachine Llama2c.Img.image
  mayFault : Bool
  spec : CallsSpec mayFault
  limit : Nat
  suffix : Nat
  satisfies : SatisfiesCalls Llama2c.Img.image Site.chat.entry.block.1 spec
  admission : ∀ s, Here Concrete.carry l Site.chat.entry s →
    Word s (reg s .rsp) 8 Site.chat.back.pc.toNat →
    Nonempty (CallLegs.Admission Concrete.carry l Site.chat G Site.chat.entry.block.1
      spec limit suffix s)
  interval : SiteInterval l .chat (some .chatBack)

theorem chatOfInput {l : Launch} {room : HeapRoom Concrete.accounts l}
    {words : ShutdownWords l} {device : PipeDevice l}
    (input : ChatRowInput l room words device) :
    NativeCallAt Concrete.carry l .chat :=
  ⟨input.G, input.mayFault, input.spec, input.limit, input.suffix,
    input.satisfies, input.admission⟩

theorem chatOfInputs
    (input : ∀ l (room : HeapRoom Concrete.accounts l) (words : ShutdownWords l)
      (device : PipeDevice l), ChatRowInput l room words device) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      NativeCallAt Concrete.carry l .chat := by
  intro l room words device
  exact chatOfInput (input l room words device)

theorem chat
    (input : ∀ l (room : HeapRoom Concrete.accounts l) (words : ShutdownWords l)
      (device : PipeDevice l), ChatRowInput l room words device) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      NativeCallAt Concrete.carry l .chat :=
  chatOfInputs input

/- This is the top-down SiteInterval packaging.  Its fields are the only
   row-specific facts needed by the generic exhausted-trace induction. -/
structure ChatIntervalInput (l : Launch) : Type where
  inside : List Decision → Prop
  start : ∀ ds, SiteBoundary l .chat ds →
    (Ladder.trace P l.initial ds).ending = .exhausted → inside ds
  sites : ∀ ds, inside ds → SiteFacts l ds
  step : ∀ ds d t es, inside ds →
    Engine.step P (atPrefix l ds) d = .next t es →
    (Ladder.exitStatus? es).isSome = false →
    inside (ds ++ [d]) ∨
      ∃ c, some .chatBack = some c ∧ SiteBoundary l c (ds ++ [d])

theorem chatSiteInterval {l : Launch} (input : ChatIntervalInput l) :
    SiteInterval l .chat (some .chatBack) := by
  exact Composition.CallLegs.intervalOfSteps input.inside input.start input.sites input.step

end ProvableZdr.Llama2c.ChatLoop
