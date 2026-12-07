import ProvableZdr.Llama2c.ChatLoop.QuantizeFaultSite
import ProvableZdr.Llama2c.ChatLoop.ChatEntry
import ProvableZdr.Llama2c.ChatLoop.PromptTurns
import ProvableZdr.Llama2c.ChatLoop.LastPutchar
import ProvableZdr.Llama2c.ChatLoop.TerminalReturn
import ProvableZdr.Llama2c.ChatLoop.Row
import ProvableZdr.Llama2c.ChatLoop.Public.Contract
import ProvableZdr.Llama2c.ChatLoop.Public.PipeFinish
import ProvableZdr.Llama2c.ChatLoop.Public.ChatBackReturn
import ProvableZdr.Llama2c.ChatLoop.Activation.Scanner
import ProvableZdr.Llama2c.ChatLoop.Prompt.Encode
import ProvableZdr.Llama2c.ChatLoop.Assistant.Print
import ProvableZdr.Llama2c.Musl.Fmt.Print.Replay
import ProvableZdr.Llama2c.BuildTokenizer.EncodeContract
import ProvableZdr.Llama2c.BuildTokenizer.EncodeFault
import ProvableZdr.Llama2c.CallLegs.RowFrame
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

/-! Assembly of the chat part (`Parts.chat`) and its `SiteInterval`
    companion against concrete composition budgets/context and four named inputs
    (`interior`, `encode`, `encodeBound` and `positions`).

    Proved here:
    - concrete `chatCosts : Launch → ChatCosts` (`chatPrintBudget`,
      `chatFlushBudget`, `chatEncodeBudget = Llama2c.BuildTokenizer.Encode.cost + 1`);
    - concrete `chatCtx` (`chatExit := False`, `ChatFault` for encode's three
      certified null-store fault sites) and `chatActivationAt`;
    - `SatisfiesCalls Img.image "chat" (Public.spec ((chatCosts l).toPublic l))`
      and explicit-budget `Public.budget` via `Public.contract`;
    - `Public.Entry` at every physical `.chat` cut via `chatEntryAtCut`;
    - `.rodata` and `gotFdopen` discharged directly from `cut.files.rodata` /
      `cut.files.gotFdopen` (`Carry`) and transported to `.chatBack` via
      `HeapImage.imageAfterHeap`;
    - physical VM re-entry at `.chat` via `enterChat`;
    - `PipePaths.first` and `PipePaths.again` from `PromptTurns`;
    - `PipePaths.position` directly from the pipe-native `ChatPositionLayouts`;
    - `PipePaths.finish` (`LastPutchar` + tail `free(tokens)`) directly from
      `LastPutchar.chatPipeFinish`;
    - `CallerFrame` via `CallLegs.rowFrame`, normal RET decode via
      `Main.Run.Site.chat.ret`, vacuous exit elimination (`chatExit = False`),
      and all ten non-walk-trace fields of `RowReturn` at `.chatBack` via
      `TerminalReturn.chatNormalRowReturn`;
    - `SiteInterval l .chat (some .chatBack)` via `CallLegs.SitesFrom.interval`.
-/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs
open Mallocng Musl.Stdio Public

/-- Uniform per-launch budgets for the chat row. The `sscanf` scanner budget
    is fixed to `14200` by `ChatLoop.Activation.scannerRuns`, and the initial/later
    prompt-turn budgets are derived from `initialPromptBudget` / `laterPromptBudget`
    in `PromptTurns`. -/
structure ChatCosts where
  print : Nat
  flush : Nat
  encode : Nat

noncomputable def ChatCosts.toPublic (l : Launch) (c : ChatCosts) : Public.Costs :=
  ⟨fun _ => 14200, 14200, c.print, c.flush,
    initialPromptBudget l c.encode, laterPromptBudget l c.encode⟩

/-- Concrete step budget for `printf("%s", piece)` in `safe_printf`: dominates
    `directedPrintfWithTimers` + `stdoutBudgetWithTimers` for any `__fwritex`
    budget `≤ 10 * 3100 + 300` at `limit ≤ 3100` (fitting, direct overflow,
    and line-buffered LF-flush). -/
def chatPrintBudget : Nat :=
  3100 + Musl.Fmt.Print.replayCost 3100 (49 + (10 * 3100 + 300 + 8)) 3100 + 128

/-- Concrete step budget for `fflush(stdout)` in `safe_printf`: dominates
    drained (`29`), regular dirty (`108`), and first-probe (`132`). -/
def chatFlushBudget : Nat := 132

/-- Concrete step budget for `encode` plus its return-frame step, matching
    `Llama2c.BuildTokenizer.Encode.pipeCost + 1` definitionally. -/
noncomputable def chatEncodeBudget : Nat :=
  Llama2c.BuildTokenizer.Encode.cost + 1

/-- Concrete launch-indexed budgets used by the composition's chat row. -/
noncomputable def chatCosts (_ : Launch) : ChatCosts :=
  ⟨chatPrintBudget, chatFlushBudget, chatEncodeBudget⟩

/-- Chat never calls `exit` or `hlt`; every callee in the chat closure has a
    vacuous `exit` postcondition. -/
def chatExit : Tid → Thread KernelData → Public.Replies → Prop :=
  fun _ _ _ => False

/-- Concrete store-fault postcondition of chat: one of the three certified
    null-store fault sites in `encode` (`0x404a04`, `0x404817`, `0x4048fe`), or
    one of the two certified null-store fault sites in `quantize` (`0x401950`
    at b6 for `qx->s = 0`, `0x401987` at b8 for `qx->q = 0`), with represented
    `StoreFaultThread` certificate at `Img.instrs.knows` and valid reply history. -/
def ChatFault (l : Launch) (_ : Knows) (tid : Tid) (u : Thread KernelData)
    (rs : Public.Replies) : Prop :=
  tid = l.tid ∧
  Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) ∧
  ((Llama2c.BuildTokenizer.Encode.FaultAt 0x404a04 2 u ∨
    Llama2c.BuildTokenizer.Encode.FaultAt 0x404817 5 u ∨
    Llama2c.BuildTokenizer.Encode.FaultAt 0x4048fe 2 u) ∨
   QuantizeFaultSite u) ∧
  Public.history.holds rs

theorem ChatFault.ofEncode {l K tid u rs} (htid : tid = l.tid)
    (cert : Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u))
    (atSite : Llama2c.BuildTokenizer.Encode.FaultAt 0x404a04 2 u ∨
      Llama2c.BuildTokenizer.Encode.FaultAt 0x404817 5 u ∨
      Llama2c.BuildTokenizer.Encode.FaultAt 0x4048fe 2 u)
    (hist : Public.history.holds rs) : ChatFault l K tid u rs :=
  ⟨htid, cert, Or.inl atSite, hist⟩

theorem ChatFault.ofQuantize {l K tid u rs} (htid : tid = l.tid)
    (cert : Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u))
    (atSite : QuantizeFaultSite u)
    (hist : Public.history.holds rs) : ChatFault l K tid u rs :=
  ⟨htid, cert, Or.inr atSite, hist⟩

/-- Per-entry activation hooks carried through `Public.Activation`. The
    persistent physical invariant is fixed to `ChatPersistent l (atPrefix l ds)`. -/
structure ChatContext (l : Launch) (ds : List Decision) (H : HeapState) where
  exit : Tid → Thread KernelData → Public.Replies → Prop
  fault : Knows → Tid → Thread KernelData → Public.Replies → Prop

noncomputable def ChatContext.activation {l ds H} (ctx : ChatContext l ds H) :
    Public.Activation :=
  chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) ctx.exit ctx.fault

/-- Concrete per-entry activation context used by the composition's chat row. -/
def chatCtx (l : Launch) (ds : List Decision) (H : HeapState) : ChatContext l ds H :=
  ⟨chatExit, ChatFault l⟩

/-- Concrete `Public.Activation` at a reached `.chat` cut `(l, ds, H)`. -/
noncomputable def chatActivationAt (l : Launch) (ds : List Decision) (H : HeapState) :
    Public.Activation :=
  (chatCtx l ds H).activation

/-- **Chat interior input (whole-call walk + terminal projections):** whole-call `RowWalk`
    (producing `CallerFrame` via `CallLegs.rowFrame`), `SitesFrom` site coverage,
    the four trace-indexed walk fields of `RowReturn` (`ChatNormalReturnRest`:
    `heap`, `receipts`, `budget`, `kernel`), and certified store-fault closure
    into `ToCut` at a reached `.chat` cut. (`exitAt` is vacuous since
    `chatExit = False`.) -/
structure ChatInteriorWalk (l : Launch) (device : PipeDevice l)
    (ds : List Decision) (H : HeapState) (suffix : Nat) : Type 1 where
  I : List Decision → State Img.image → Prop
  walk : RowWalk l .chat (atPrefix l ds) Img.instrs I
  room : walk.budget + 1 ≤ suffix
  start : ∀ t, Thread.enterFn Img.image "chat"
      (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
      (atPrefix l ds).external mainCaller = some t →
    I [] (launchThread Img.image (atPrefix l ds) l.tid (some t))
  sites : SitesFrom l .chatBack ds
  normalRest : ∀ p x u out rs i y,
    let a := chatActivationAt l ds H
    let finish := (ds ++ p) ++ [.run i]
    I p x → I (p ++ [.run i]) y →
    (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted →
    atPrefix l (ds ++ p) = x.machine →
    Agrees Img.instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
    ReturnThread Img.image mainCaller out u →
    Public.Normal a out rs →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    Agrees Img.instrs.lifting y →
    Running y l.tid (Main.LegPlans.Site.chat.back out []) →
    OnlyTask y.machine l.tid →
    (Ladder.trace Spec.P l.initial finish).ending = .exhausted →
    atPrefix l finish = y.machine →
    ∃ J t sorted, Public.MainFrame a.env a.session.ckpt a.tp J out t sorted ∧
      ChatNormalReturnRest l ds finish J
  faultAt : ∀ p x u rs,
    I p x →
    (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted →
    atPrefix l (ds ++ p) = x.machine →
    Agrees Img.instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
    Public.outcomes.StoreFaultEvidence Img.instrs.knows Img.image l.tid u →
    ChatFault l Img.instrs.knows l.tid u rs →
    ToCut l (RowStop l .chat (atPrefix l ds)) x.machine suffix

/-- **Chat interior input (launch-indexed whole-call interior):** given chat's assembled
    `Public.PipeCalls` at any reached `.chat` cut, supplies a `ChatInteriorWalk`
    within a launch-uniform `suffix` bound. -/
structure ChatInteriorFrame (l : Launch) (device : PipeDevice l) : Type 1 where
  suffix : Nat
  atCut : ∀ ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
    (Ladder.trace Spec.P l.initial ds).ending = .exhausted →
    Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H) →
    ChatInteriorWalk l device ds H suffix

/-- **Position input (per-token loop position step):** supply the pipe-native
    `LoopPositionStep` at each sampled token position within the uniform
    scan/print/flush budgets. -/
def ChatPositionLayouts (costs : ChatCosts) (a : Public.Activation) : Prop :=
  ∀ {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64),
    LoopPositionStep (K:=K) (L:=L) (obs:=obs)
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      a.launch (a.loop tokens) st a.persistent (Public.Logged obs base)
      (Loop.modelBudget + max 167 (14200 + costs.print + costs.flush + 67))
      (costs.toPublic a.launch).laterPrompt Public.finishCost

/-- Packaged named inputs for assembling the chat part:
    - `interior`: the whole-call `ChatInteriorFrame` (walk, sites, and terminal
      `normalRest` / `faultAt` projections);
    - `encode`, `encodeBound`, `positions`: the encode call-site premises
      (bounded by `(chatCosts l).encode`) and pipe-native `LoopPositionStep`.
    `rodata`, `gotFdopen`, concrete `chatCosts` / `chatCtx`, prompt turns
    (`PromptTurns`), terminal `LastPutchar` (`LastPutchar`), vacuous exit
    elimination, and all ten non-walk-trace `RowReturn` fields (`TerminalReturn`)
    are discharged directly. -/
structure ChatRowInputs : Type 1 where
  interior : ∀ l (device : PipeDevice l), ChatInteriorFrame l device
  encode : ∀ l ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
    ChatEncodePremises (chatActivationAt l ds H)
  encodeBound : ∀ l ds H (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)),
    (encode l ds H cut here).encodeCost ≤ (chatCosts l).encode
  positions : ∀ l ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
    ChatPositionLayouts (chatCosts l) (chatActivationAt l ds H)

private theorem initialPromptBudget_mono (l : Launch) {e1 e2 : Nat} (h : e1 ≤ e2) :
    initialPromptBudget l e1 ≤ initialPromptBudget l e2 := by
  unfold initialPromptBudget
  exact Nat.add_le_add_right (Nat.add_le_add_left h _) _

private theorem laterPromptBudget_mono (l : Launch) {e1 e2 : Nat} (h : e1 ≤ e2) :
    laterPromptBudget l e1 ≤ laterPromptBudget l e2 := by
  unfold laterPromptBudget
  exact Nat.add_le_add_right (Nat.add_le_add_left h _) _

/-- Discharge `Public.PipePaths.position` directly from the pipe-native
    `ChatPositionLayouts`. -/
theorem pipePositionOfLayouts {costs : ChatCosts} {a : Public.Activation}
    (layouts : ChatPositionLayouts costs a)
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) :
    LoopPositionStep (K:=K) (L:=L) (obs:=obs)
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      a.launch (a.loop tokens) st a.persistent (Public.Logged obs base)
      (Loop.modelBudget + max 167 ((costs.toPublic a.launch).scan + (costs.toPublic a.launch).print +
        (costs.toPublic a.launch).flush + 67))
      (costs.toPublic a.launch).laterPrompt Public.finishCost :=
  layouts L st obs base tokens

/-- Assemble `Public.PipeCalls` from `PromptTurns` (against
    `ChatEncodePremises`), the `ChatPositionLayouts`, and
    `LastPutchar.chatPipeFinish`. -/
theorem pipeCallsOfInputs {l ds H} {costs : ChatCosts} {ctx : ChatContext l ds H}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (enc : ChatEncodePremises ctx.activation)
    (hEncBound : enc.encodeCost ≤ costs.encode)
    (positions : ChatPositionLayouts costs ctx.activation) :
    Public.PipeCalls (costs.toPublic l) ctx.activation := by
  refine ⟨fun _ K L st α obs base task => ?_⟩
  refine {
    first := fun o H' rs v arrived b next =>
      (promptTurnFirst cut here enc L st obs base task arrived b next).mono
        (Nat.add_le_add_right (initialPromptBudget_mono l hEncBound) b)
    again := fun tokens pos acc v m hPos hLt state alive logged atPos b next =>
      (promptTurnAgain cut enc L st obs base tokens hPos hLt state alive logged atPos b next).mono
        (Nat.add_le_add_right (laterPromptBudget_mono l hEncBound) b)
    position := fun tokens => pipePositionOfLayouts positions L st obs base tokens
    finish := fun tokens _ _ _ state alive logged =>
      chatPipeFinish cut here L st obs base tokens state alive logged
  }

/-- The entry facts do not mention the loop's heap facts. -/
private theorem entry_heapFacts {l ds H exit fault}
    (e : Public.Entry (chatActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault)
      (Loop.pipeSpent l)) :
    Public.Entry (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault)
      (Loop.pipeSpent l) :=
  ⟨e.current, e.room, e.code, e.steps, e.system, e.user, e.heap, e.high, e.apart, e.pushApart,
    e.emptyOutput, e.keepStreams⟩

/-- Eliminate chat's `CallsEnd` into `ToCut`, projecting the walk-trace fields
    and store-fault closure directly from `ChatInteriorWalk`. -/
private theorem chatEndpoint {l ds H suffix} {device : PipeDevice l}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (w : ChatInteriorWalk l device ds H suffix)
    {x : State Img.image} {u : Thread KernelData} {acc}
    (held : (rowFrame ds device w.walk).holds x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (alone : OnlyTask x.machine l.tid)
    (hEnds : CallsEnd (K := Img.instrs.knows) Img.image (Public.spec ((chatCosts l).toPublic l))
      (chatActivationAt l ds H) mainCaller l.tid ReplyHistory [] acc u) :
    ToCut l (RowStop l .chat (atPrefix l ds)) x.machine suffix := by
  let F := rowFrame ds device w.walk
  obtain ⟨p, ex, eqn, inv⟩ := held
  have hh : F.holds x := ⟨p, ex, eqn, inv⟩
  rcases hEnds with (⟨f, out, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, hExit, _⟩) | ⟨fault, rs, hFault, _⟩
  · by_cases done_ : RowStop l .chat (atPrefix l ds) x.machine
    · exact .finish done_
    have retWord := chatEntryReturnWord cut here
    have tag : out.tag = some ⟨64, Main.LegPlans.Site.chat.pc⟩ :=
      post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value)) retWord)
    have pop : Thread.ret Img.image mainCaller out = .next (Main.LegPlans.Site.chat.back out []) :=
      Main.LegPlans.Site.chat.ret (outer := []) tag
    have retTh : ReturnThread Img.image mainCaller out u := ⟨f, hf, last, st, fin⟩
    have inst := retTh.step.trans pop
    obtain ⟨_, enabled, _⟩ := Img.instrs.run_step inst ag run {}
    apply ToCut.weaken _ w.room
    apply ToCut.turn (w.walk.safe inv) (advanceOfProductive (step_next enabled).1 rfl) (facts := StateFacts.of_running ag run)
    intro d passive
    rcases ag.lone_running Img.instrs run alone inst d with rej | ⟨rfl, sched⟩ |
      ⟨i, y, rfl, go, hr, ha, only, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (.inl (step_reject.mp rej))
    · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
    · have path := rowPrefixNext ex (eqn.symm ▸ (step_next go).1)
      have exY : (Ladder.trace Spec.P l.initial ((ds ++ p) ++ [.run i])).ending = .exhausted := path.1
      have atY : atPrefix l ((ds ++ p) ++ [.run i]) = y.machine := path.2
      have kept := w.walk.step inv done_ go ((F.pipes hh done_).effects (step_next go).1)
      have backRel : ThreadRel Img.instrs 0 (Main.LegPlans.Site.chat.back out [])
          (atPrefix l ((ds ++ p) ++ [.run i])) :=
        atY ▸ ScratchDepth.Interior.running_relation ha hr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPost, _, _, _, hBefore⟩ := post.mainFrame
      obtain ⟨_, _, _, frame, rest⟩ :=
        w.normalRest p x u out rs i y inv kept ex eqn ag run alone retTh post go ha hr only exY atY
      have rowRet := chatNormalRowReturn cut post hPost frame
        hBefore.1 hBefore.2.1 hBefore.2.2.1 hBefore.2.2.2 backRel ha hr
        exY atY (List.append_assoc ds p [.run i]) (atY ▸ w.walk.safe kept) rest
      exact .inr ⟨_, (step_next go).1, F.observe hh done_ go,
        .finish (rowRet.back cut exY atY (w.walk.pipe kept))⟩
    all_goals first | exact F.environment hh trivial (Nat.le_refl _) | exact passive.elim
  · exact hExit.elim
  · exact w.faultAt p x u rs inv ex eqn ag run alone fault hFault

/-- Assemble the chat native call and its `SiteInterval` companion from the
    packaged named inputs, mirroring `MapWeights.rowOfIndexedWalk` and
    `Llama2c.RunState.Machine.rowOfMessage`. -/
theorem chatRow (inputs : ChatRowInputs) (l : Launch) (device : PipeDevice l) :
    NativeCallAt Concrete.carry l .chat ∧ SiteInterval l .chat (some .chatBack) := by
  let frame := inputs.interior l device
  constructor
  · refine ⟨Img.instrs, true, Public.spec ((chatCosts l).toPublic l), 0, frame.suffix,
      Public.contract (Malloc.Public.heapContracts replyRule) Activation.scannerRuns, ?_⟩
    intro s here _
    obtain ⟨ds, H, ex, rfl, cut⟩ := here.2.1
    let enc := inputs.encode l ds H cut here
    let positions : ChatPositionLayouts (chatCosts l) (chatActivationAt l ds H) :=
      inputs.positions l ds H cut here
    have entry : Public.Entry (chatActivationAt l ds H) (Loop.pipeSpent l) :=
      entry_heapFacts (chatEntryAtCut cut here (ChatPersistent l (atPrefix l ds)) chatExit (ChatFault l))
    have pipeCalls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H) :=
      pipeCallsOfInputs (costs := chatCosts l) (ctx := chatCtx l ds H) cut here enc
        (inputs.encodeBound l ds H cut here) positions
    let w := frame.atCut ds H cut here ex pipeCalls
    obtain ⟨t, entered, ag, run, only⟩ := enterChat here
    let x := launchThread Img.image (atPrefix l ds) l.tid (some t)
    have held : (rowFrame ds device w.walk).holds x :=
      rowHeldEntry ex rfl (w.start t entered)
    refine ⟨{
      context := chatActivationAt l ds H
      args := argsOf (Machine.ThreadContext.capture (atPrefix l ds))
      stack := mainCaller
      small := Nat.le_refl _
      pre := ⟨⟨rfl, rfl⟩, ⟨entry, pipeCalls⟩⟩
      only := only
      frame := rowFrame ds device w.walk
      timerRoom := Nat.le_trans (Nat.le_succ _) w.room
      vm := x
      machine := rfl
      held := held
      agree := ag
      entered := fun u ent => by
        cases Option.some.inj (entered.symm.trans ent)
        exact run
      endpoint := fun y acc u hy ha hr ho hEnds =>
        chatEndpoint cut here w hy ha hr ho hEnds
    }⟩
  · apply SitesFrom.interval
    rintro ds ⟨here, H, cut⟩ ex
    have pipeCalls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H) :=
      pipeCallsOfInputs (costs := chatCosts l) (ctx := chatCtx l ds H) cut here
        (inputs.encode l ds H cut here) (inputs.encodeBound l ds H cut here)
        (inputs.positions l ds H cut here)
    exact (frame.atCut ds H cut here ex pipeCalls).sites

/-- part `Parts.chat` taking only `interior` and `encode`,
    `encodeBound`, and `positions`. -/
theorem chatFieldOf
    (interior : ∀ l (device : PipeDevice l), ChatInteriorFrame l device)
    (encode : ∀ l ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
      ChatEncodePremises (chatActivationAt l ds H))
    (encodeBound : ∀ l ds H (cut : CutState l .chat ds H)
      (here : Here Concrete.carry l .chat (atPrefix l ds)),
      (encode l ds H cut here).encodeCost ≤ (chatCosts l).encode)
    (positions : ∀ l ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
      ChatPositionLayouts (chatCosts l) (chatActivationAt l ds H)) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      NativeCallAt Concrete.carry l .chat :=
  fun l _ _ device => (chatRow ⟨interior, encode, encodeBound, positions⟩ l device).1

/-- Companion `SiteInterval` taking only `interior` and `encode`,
    `encodeBound`, and `positions`. -/
theorem chatSitesOf
    (interior : ∀ l (device : PipeDevice l), ChatInteriorFrame l device)
    (encode : ∀ l ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
      ChatEncodePremises (chatActivationAt l ds H))
    (encodeBound : ∀ l ds H (cut : CutState l .chat ds H)
      (here : Here Concrete.carry l .chat (atPrefix l ds)),
      (encode l ds H cut here).encodeCost ≤ (chatCosts l).encode)
    (positions : ∀ l ds H, CutState l .chat ds H → Here Concrete.carry l .chat (atPrefix l ds) →
      ChatPositionLayouts (chatCosts l) (chatActivationAt l ds H)) :
    ∀ l, SiteInterval l .chat (some .chatBack) :=
  fun l => (chatRow ⟨interior, encode, encodeBound, positions⟩ l (ProvableZdr.Llama2c.Pipe.device l)).2

/-- Exact type of the part `Parts.chat`, packaged as `ChatRowInputs`. -/
theorem chatField (inputs : ChatRowInputs) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      NativeCallAt Concrete.carry l .chat :=
  chatFieldOf inputs.interior inputs.encode inputs.encodeBound inputs.positions

/-- Companion `SiteInterval` for the chat row, matching `MapWeights.weightsSites`
    and `Llama2c.RunState.Machine.sites`. -/
theorem chatSites (inputs : ChatRowInputs) :
    ∀ l, SiteInterval l .chat (some .chatBack) :=
  chatSitesOf inputs.interior inputs.encode inputs.encodeBound inputs.positions

end ProvableZdr.Llama2c.ChatLoop
