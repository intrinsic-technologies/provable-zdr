import ProvableZdr.Llama2c.Parts.CheckpointExits
import ProvableZdr.Llama2c.Parts.Chat
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSuffix
import ProvableZdr.Llama2c.Parts.Forward
import ProvableZdr.Llama2c.Parts.TokenizerStdio
import ProvableZdr.Llama2c.Parts.TokenizerBack
import ProvableZdr.Llama2c.Parts.TokenizerLoop
import ProvableZdr.Llama2c.Parts.Chat.WalkSafe
import ProvableZdr.Llama2c.Parts.Chat.WalkPipe
import ProvableZdr.Llama2c.Parts.Chat.WalkRequest
import ProvableZdr.Llama2c.Parts.Chat.WalkObserve
import ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep
import ProvableZdr.Llama2c.Parts.Chat.EntrySites
import ProvableZdr.Llama2c.Parts.Chat.ChatFaultAt
import ProvableZdr.Llama2c.Parts.Chat.ReturnHeap
import ProvableZdr.Llama2c.Parts.Chat.ReturnReceipts
import ProvableZdr.Llama2c.Parts.Chat.ReturnKernel
import ProvableZdr.Llama2c.Parts.Chat.WalkInit
import ProvableZdr.Llama2c.Parts.Chat.WalkReturn
import ProvableZdr.Llama2c.Parts.Chat.WalkAllocator
import ProvableZdr.Llama2c.Parts.Chat.WalkInstruction
import ProvableZdr.Llama2c.Parts.Chat.WalkReply
import ProvableZdr.Llama2c.Parts.Chat.WalkSchedule
import ProvableZdr.Llama2c.Parts.Chat.WalkResume
import ProvableZdr.Llama2c.Parts.Chat.WalkTrigger
import ProvableZdr.Llama2c.Parts.Chat.WalkNetwork
import ProvableZdr.Llama2c.Parts.Chat.WalkReap
import ProvableZdr.Llama2c.Parts.Chat.WalkSyscallEntry
import ProvableZdr.Llama2c.Parts.Chat.WalkPublicEntry
import ProvableZdr.Llama2c.Parts.Chat.WalkAllocatorRet
import ProvableZdr.Llama2c.Parts.Chat.WalkNonPipeReply
import ProvableZdr.Llama2c.Parts.Heap.StartBody
import ProvableZdr.Llama2c.Parts.Heap.TravelBody
import ProvableZdr.Llama2c.Parts.Heap.PushBody
import ProvableZdr.Llama2c.Parts.Heap.CloseBody
import ProvableZdr.Llama2c.Parts.Heap.BodyLedger
import ProvableZdr.Llama2c.Parts.Heap.BodyRequests
import ProvableZdr.Llama2c.Parts.Heap.BodyUser
import ProvableZdr.Llama2c.Parts.Heap.TailPoint
import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
import ProvableZdr.Llama2c.Parts.Chat.FirstSlice
import ProvableZdr.Llama2c.Parts.Chat.AgainSlice
import ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
import ProvableZdr.Llama2c.Parts.Chat.AssistantSlice
import ProvableZdr.Llama2c.Parts.Chat.PositionSlice
import ProvableZdr.Llama2c.Parts.Chat.LimitSlice
import ProvableZdr.Llama2c.Parts.Chat.FinishSlice
import ProvableZdr.Llama2c.Parts.Chat.FaultExpiry
import ProvableZdr.Llama2c.Parts.Chat.RankExpiry
import ProvableZdr.Llama2c.Parts.Chat.IndexSlice
import ProvableZdr.Llama2c.Parts.Chat.ScratchSlice
import ProvableZdr.Llama2c.Parts.Heap.AllocatorHeaderOutside
import ProvableZdr.Llama2c.Parts.Heap.AllocatorLowPages
import ProvableZdr.Llama2c.Parts.Chat.PureLocal
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
import ProvableZdr.Llama2c.Parts.Tokenizer.BackWalk
import ProvableZdr.Llama2c.Parts.Tokenizer.HeaderPreserved
import ProvableZdr.Llama2c.Parts.Tokenizer.FopenMemory
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB25
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB27
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB29
import ProvableZdr.Llama2c.Parts.Checkpoint.Sites
import ProvableZdr.Llama2c.Parts.Forward.VisitCompute
import ProvableZdr.Llama2c.Parts.Forward.RunBuffers
import ProvableZdr.Llama2c.Parts.Forward.XqInput
import ProvableZdr.Llama2c.Parts.Forward.CallSlots
import ProvableZdr.Llama2c.Parts.Forward.EntryCopy
import ProvableZdr.Llama2c.Parts.Forward.EntryLayout
import ProvableZdr.Llama2c.Parts.Forward.HqNorm
import ProvableZdr.Llama2c.Parts.Forward.HqHeads
import ProvableZdr.Llama2c.Parts.Forward.HqDown
import ProvableZdr.Llama2c.Parts.Forward.Sampler
import ProvableZdr.Llama2c.Parts.Forward.InitialWrites
import ProvableZdr.Llama2c.Parts.Forward.LayerNorm
import ProvableZdr.Llama2c.Parts.Forward.LayerProjection
import ProvableZdr.Llama2c.Parts.Forward.LayerHeads
import ProvableZdr.Llama2c.Parts.Forward.FfnProject
import ProvableZdr.Llama2c.Parts.Forward.FfnProtect
import ProvableZdr.Llama2c.Parts.Forward.FfnSlots
import ProvableZdr.Llama2c.Parts.Forward.LayerWrites
import ProvableZdr.Llama2c.Parts.Forward.FinalLayout
import ProvableZdr.Llama2c.Parts.Forward.VisitGeometry
import ProvableZdr.Llama2c.Parts.Forward.HqGeometry
import ProvableZdr.Llama2c.Parts.Forward.ShapeGeometry
import ProvableZdr.Llama2c.Parts.Forward.FfnMatrices
import ProvableZdr.Llama2c.Parts.Forward.FfnDown
import ProvableZdr.Llama2c.Parts.Forward.ReturnWriteLayout
import ProvableZdr.Llama2c.Parts.Forward.UserApart
import ProvableZdr.Llama2c.Parts.Forward.StackFileApart
import ProvableZdr.Llama2c.Parts.Forward.StdinApart
import ProvableZdr.Llama2c.Parts.Forward.KeepPersistent
import ProvableZdr.Llama2c.Parts.Forward.BytePieces
import ProvableZdr.Llama2c.Parts.Checkpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.Parts.Checkpoint.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FreadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FseekObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FtellObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopen
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytes
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopen
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenNull
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFread
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseek
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtell
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFclose
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpen
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpenFail
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmap
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenNullExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtellExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtellSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmapSentinels
import ProvableZdr.Llama2c.Composition
import ProvableZdr.Llama2c.Game.ShutdownFrame
import ProvableZdr.Llama2c.ChatLoop.EncodeReady
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowField
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadClosure
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadField
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowField
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopReadProof

/-! # The llama2c release claim

`t5` proves `T5 cfg Gate.gateElf Gate.engineElf` for `runq.c`: the engine ELF has the
published size, every launch runs to its exit safely (Confined), every trace prefix is safe
(PrefixConfined), and the gate deploys a launch for every admissible configuration (DeployLaunchOk). It
applies `Composition.zero_data_retention_of_parts`, supplying the checkpoint-read, tokenizer and chat fields of
`Composition.Parts`, and the heap room and shutdown words from their site intervals, from
the proofs of the checkpoint reader (`Parts.Checkpoint`), the tokenizer
(`Parts.Tokenizer`) and the chat interior (`Parts.Chat`, `Parts.Heap`,
`Parts.ChatLoop`, `Parts.Encode`, `Parts.Forward`). -/

namespace ProvableZdr.Llama2c.ZeroDataRetention

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open Llama2c.ReadCheckpoint.CheckpointHandoffs
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng

section Chat

open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

private theorem encodeFacts (l : Launch) (ds : List Decision) (H₀ : HeapState)
    (cut : CutState l .chat ds H₀) (_here : Here Concrete.carry l .chat (atPrefix l ds)) :
    ChatEncodeConcreteFacts l ds := by
  have slot : ChatSlot l H₀ (atPrefix l ds) := cut.extra
  exact ⟨slot.control.masked, fun _ _ _ persistent _ =>
    ⟨persistent.maxTokenLen, persistent.zero, persistent.low, persistent.process⟩⟩

private theorem positionFaultInput (l : Launch) (ds : List Decision) (H₀ : HeapState)
    (cut : CutState l .chat ds H₀) (here : Here Concrete.carry l .chat (atPrefix l ds)) :
    Parts.Chat.FaultInputAtPos l (atPrefix l ds) := by
  let entry := atPrefix l ds
  intro tokens site pos fresh regs k H phase epoch user c sel mem persistent limit null
  let v : Parts.Forward.PositionVisit l :=
    ⟨ds, H₀, cut, here, tokens, site, pos, fresh, regs, k, H, phase, epoch, user,
      sel.heapFactsIrrel, mem.toPipeMemoryAt.heapFactsIrrel, mem.facts, persistent, limit⟩
  have compute := Parts.Forward.visitCompute v
  have geo := Parts.Forward.visitGeometry v compute
  have input : ForwardSite.FaultInput site regs k := by
    by_cases xq : v.buffers.q = 0 ∨ v.buffers.s = 0
    · exact .xq _ _ (Parts.Forward.xqInput v compute xq)
    have q : v.buffers.q ≠ 0 := fun eq => xq (.inl eq)
    have sc : v.buffers.s ≠ 0 := fun eq => xq (.inr eq)
    have hn : v.buffers.hq = 0 ∨ v.buffers.hs = 0 := by
      by_cases h : v.buffers.hq = 0
      · exact .inl h
      apply Or.inr
      exact Classical.byContradiction (fun hs => null ((Parts.Forward.arrays_nonNull entry k).2 ⟨q, sc, h, hs⟩))
    obtain ⟨model, push⟩ := Parts.Forward.callSlots v geo
    obtain ⟨bound, ctrl, stack, obj⟩ := Parts.Forward.entryLayout v geo
    refine .hq v.buffers.file v.buffers.q v.buffers.s v.buffers.hq v.buffers.hs
      ⟨model, push, Parts.Forward.entryCopy v geo, bound, ctrl, stack, obj, ?_⟩
    intro r m start kept weights
    have geom := Parts.Forward.hqGeometry v geo q sc r m start kept
    obtain ⟨norm, quant⟩ := Parts.Forward.hqNorm v geo q sc hn r m start kept weights geom
    obtain ⟨proj, heads⟩ := Parts.Forward.hqHeads v geo q sc hn r m start kept weights geom
    exact ⟨norm, quant, proj, heads, Parts.Forward.hqDown v geo q sc hn r m start kept weights geom⟩
  exact input

private theorem positionModel (l : Launch) (ds : List Decision) (H₀ : HeapState)
    (cut : CutState l .chat ds H₀) (here : Here Concrete.carry l .chat (atPrefix l ds)) :
    ChatPositionModelAtPos l (atPrefix l ds) := by
  let entry := atPrefix l ds
  intro tokens site pos fresh regs k H phase epoch user c selectedV memoryV persistent limit nonNull
  have selected : Loop.Selected (⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) site pos fresh regs k :=
    selectedV.heapFactsIrrel
  have memory : Loop.PipeMemoryAt l (⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) k H phase epoch user :=
    memoryV.toPipeMemoryAt.heapFactsIrrel
  let positionArrays : Compute.Forward.Run.Arrays := Parts.Forward.positionArrays (atPrefix l ds) k
  let positionWrites : List Range := Parts.Forward.positionWrites (atPrefix l ds) regs k
  let touched := [(word regs 4 - 8, 8)] ++ positionWrites
  let v : Parts.Forward.PositionVisit l :=
    ⟨ds, H₀, cut, here, tokens, site, pos, fresh, regs, k, H, phase, epoch, user,
      selected, memory, memoryV.facts, persistent, limit⟩
  have compute := Parts.Forward.visitCompute v
  have geo := Parts.Forward.visitGeometry v compute
  have owned := Parts.Forward.runBuffers v compute nonNull
  have forwardInput : ForwardSite.Input site regs k positionArrays positionWrites := by
    obtain ⟨model, push⟩ := Parts.Forward.callSlots v geo
    obtain ⟨bound, ctrl, stack, obj⟩ := Parts.Forward.entryLayout v geo
    obtain ⟨sam, temp, vocab, apart⟩ := Parts.Forward.sampler v geo owned
    obtain ⟨within_, residual, spill, output⟩ := Parts.Forward.initialWrites v geo owned
    refine ⟨model, push, ⟨Parts.Forward.entryCopy v geo, bound, ctrl, stack, obj, within_,
      ⟨?_, residual, spill⟩, (fun r m shape => Parts.Forward.finalLayout v geo owned r m shape (Parts.Forward.shapeGeometry v geo owned 32 r m shape)), output⟩, sam, temp, vocab, apart⟩
    intro i hi r m shape weights counter
    have geom := Parts.Forward.shapeGeometry v geo owned i r m shape
    obtain ⟨norm, quant⟩ := Parts.Forward.layerNorm v geo owned i hi r m shape weights counter geom
    obtain ⟨stable, disj, descriptor⟩ := Parts.Forward.ffnSlots v geo owned i hi r m shape weights counter geom
    obtain ⟨q, project, fields⟩ := Parts.Forward.ffnProject v geo owned i hi r m shape weights counter geom
    obtain ⟨scale, qFields, matrices, activation⟩ := Parts.Forward.ffnMatrices v geo owned i hi r m shape weights counter geom
    obtain ⟨count, down, downProj, inc⟩ := Parts.Forward.ffnDown v geo owned i hi r m shape weights counter geom
    exact ⟨norm, quant, Parts.Forward.layerProjection v geo owned i hi r m shape weights counter geom,
      Parts.Forward.layerHeads v geo owned i hi r m shape weights counter geom,
      ⟨⟨q, project, fields, scale, qFields, matrices, activation, count, down, downProj, inc⟩,
       Parts.Forward.ffnProtect v geo owned i hi r m shape weights counter geom, stable, disj, descriptor⟩,
      Parts.Forward.layerWrites v geo owned i hi r m shape weights counter geom⟩
  have writeLayout : Loop.WriteLayout (⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, fun _ _ => True⟩ : Loop.Context) H touched := @Parts.Forward.writeLayout l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned memoryV.facts
  have userApart : ∀ w ∈ touched,
      NumDisjoint (Alloc.sp (chatCaller entry) + 656, user.length + 1) w := @Parts.Forward.userApart l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned memoryV.facts
  have stackApart : Musl.Stdio.StackApart k [] touched := @Parts.Forward.stackApart l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned memoryV.facts
  have stdinApart : ∀ i, (field k stdin 8 64).toNat + i < (field k stdin 16 64).toNat →
      ∀ w ∈ touched, Apart k (field k stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2 := @Parts.Forward.stdinApart l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned memoryV.facts
  have keepPersistent : ∀ store, KeptBytes k store touched →
      ChatPersistent l entry store ∧ ChatVisitHeap l entry store H := @Parts.Forward.keepPersistent l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned memoryV.facts
  have bytePieces : ∀ store, KeptBytes k store touched →
      BytePiecesOk store (word (chatCaller entry).args 6) ∧
        memLoad store (mainBase entry + 384) 64 = memLoad k (mainBase entry + 384) 64 := @Parts.Forward.bytePieces l ds H₀ cut here tokens site pos fresh regs k H phase epoch user selected memory persistent limit nonNull owned memoryV.facts
  exact ⟨positionArrays, positionWrites, forwardInput, writeLayout.heapFactsIrrel, userApart, stackApart,
    stdinApart, fun store kept => ⟨(keepPersistent store kept).1, (bytePieces store kept).1,
      (keepPersistent store kept).2, (bytePieces store kept).2⟩⟩

private theorem positionLayouts (l : Launch) (ds : List Decision) (H₀ : HeapState)
    (cut : CutState l .chat ds H₀) (here : Here Concrete.carry l .chat (atPrefix l ds)) :
    ChatPositionLayouts (chatCosts l) (chatActivationAt l ds H₀) := by
  let entry := atPrefix l ds
  have quantNull : ChatPositionQuantNullFault l entry H₀ chatExit (ChatFault l) := by
    intro K L st α obs base tokens site pos fresh acc regs k H phase epoch user c sel mem persistent logged limit spent null
    have input := positionFaultInput l ds H₀ cut here sel mem persistent limit null
    exact ForwardSite.faultSegment (a := chatHeapActivation l entry H₀ (ChatPersistent l entry) chatExit (ChatFault l)) input persistent.zero persistent.low persistent.process mem.task logged
      (fun _ _ cert atFault hist => ChatFault.ofQuantize (K := K) rfl cert atFault hist)
  refine @chatPositionLayoutsAtCut l ds H₀ chatExit (ChatFault l) _ _ cut (positionModel l ds H₀ cut here) (@quantNull)

private noncomputable def chatInterior (l : Launch) (device : PipeDevice l) :
    ChatInteriorFrame l device := by
  let chatSuffix : Nat := Parts.Chat.chatSuffix l
  refine ⟨chatSuffix, ?_⟩
  intro ds H cut here exhausted calls
  have pureLocal : Parts.Chat.ChatPureLocal := Parts.Chat.chatPureLocal Certificates.ChatCode.ReplayLocality.chatBlockLocal
  have header : Parts.Chat.AllocatorHeaderOutside l ds := Parts.Heap.allocatorHeaderOutside cut here
  have low : Parts.Chat.AllocatorLowPages l ds := Parts.Heap.allocatorLowPages cut here header
  have alloc : Parts.Chat.AllocSlice l ds H := Parts.Chat.allocSliceOf (Parts.Heap.startBody cut here)
    (Parts.Heap.travelBody cut here) (Parts.Heap.pushBody cut here) (Parts.Heap.closeBody cut here)
    (Parts.Heap.bodyLedger cut here) (Parts.Heap.bodyRequests cut here header low) (Parts.Heap.bodyUser cut here pureLocal)
  have fault : Parts.Chat.FaultExpiry l := Parts.Chat.faultExpiry l
  have point {p x} (reach : Parts.Chat.ChatWalkReach l ds p x) :
      Parts.Chat.ChatReachedPoint l ds H p x := by
    apply Parts.Chat.nativePointOfSlices
      (fun entered => Parts.Chat.prologueSlice cut here pureLocal alloc exhausted (.atCut cut) entered) ?_ reach
    intro stage p x boundary
    cases stage with
    | first => exact Parts.Chat.firstSlice cut here pureLocal (encodeFacts l ds H cut here) boundary
    | again => exact Parts.Chat.againSlice cut here pureLocal (encodeFacts l ds H cut here) boundary
    | encode => exact Parts.Chat.encodeSlice cut here pureLocal (encodeFacts l ds H cut here) boundary
    | index => exact Parts.Chat.indexSlice cut here pureLocal alloc (encodeFacts l ds H cut here) fault boundary
    | scratch => exact Parts.Chat.scratchSlice cut here pureLocal alloc (encodeFacts l ds H cut here) fault boundary
    | assistant => exact Parts.Chat.assistantSlice cut here pureLocal boundary
    | position =>
      exact Parts.Chat.positionSlice cut here pureLocal (positionModel l ds H cut here)
        (positionFaultInput l ds H cut here) fault boundary
    | limit => exact Parts.Chat.limitSlice cut here pureLocal boundary
    | finish =>
      exact Parts.Chat.finishSlice cut here pureLocal alloc
        (Parts.Chat.TailPoint.withNormal (Parts.Heap.tailPoint cut here)) boundary
  have restart : Parts.Chat.RankExpiry l ds H :=
    Parts.Chat.rankExpiry cut here pureLocal fault point
  let walkInvariant : List Decision → State Img.image → Prop := Parts.Chat.walkInvariant l ds
  have strengthen {p x} (reach : Parts.Chat.ChatWalkReach l ds p x) :
      Parts.Chat.ChatWalkInv l ds H p x := by
    induction reach with
    | start entered => exact Parts.Chat.walkInit l device ds H cut here exhausted calls entered
    | @step p x y d prev stop go effects ih =>
      have src := point prev
      have dst := point (Parts.Chat.ChatWalkReach.step prev stop go effects)
      cases d with
      | run i =>
        by_cases returned : (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out []))
        · exact Parts.Chat.walkReturn l device ds H cut here exhausted calls ih dst.ledger src.writes stop go effects (dst.normal returned)
        by_cases pending : Parts.Chat.ChatPending l y
        · exact Parts.Chat.walkSyscallEntry l device ds H cut here exhausted calls ih dst.ledger dst.requests stop go effects returned pending
        by_cases entry : Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ p)
        · exact Parts.Chat.walkPublicEntry l device ds H cut here exhausted calls ih dst.ledger src.writes stop go effects returned pending entry
        by_cases popped : Parts.Chat.ChatAllocatorRet l x (.run i)
        · exact Parts.Chat.walkAllocatorRet l device ds H cut here exhausted calls ih dst.ledger src.writes src.replay stop go effects returned pending entry popped
        by_cases alloc : (∃ u, Running x l.tid u ∧ u.fn ∈ Mallocng.ScratchDepth.Interior.allocatorNames)
        · exact Parts.Chat.walkAllocator l device ds H cut here exhausted calls ih dst.ledger src.writes stop go effects returned pending entry popped alloc
        exact Parts.Chat.walkInstruction l device ds H cut here exhausted calls ih dst.ledger src.writes src.replay stop go effects returned pending entry popped alloc
      | reply a =>
        by_cases pipe : PipeReplyAt l x.machine (.reply a)
        · exact Parts.Chat.walkReply l device ds H cut here exhausted calls ih dst.ledger stop go effects pipe
        exact Parts.Chat.walkNonPipeReply l device ds H cut here exhausted calls ih dst.ledger src.requests stop go effects pipe
      | schedule id => exact Parts.Chat.walkSchedule l device ds H cut here exhausted calls ih dst.ledger stop go effects
      | resume id a => exact Parts.Chat.walkResume l device ds H cut here exhausted calls ih stop go effects
      | trigger f a => exact Parts.Chat.walkTrigger l device ds H cut here exhausted calls ih dst.ledger dst.requests restart stop go effects
      | network id ev => exact Parts.Chat.walkNetwork l device ds H cut here exhausted calls ih stop go effects
      | reapExternal id => exact Parts.Chat.walkReap l device ds H cut here exhausted calls ih stop go effects
      | externalPipeEnd id => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
  let walk : RowWalk l .chat (atPrefix l ds) Img.instrs walkInvariant := by
    have walkSafe : ∀ {p x}, walkInvariant p x → Spec.Llama2c.Safe l.initial x.machine l.tid l.ports := fun {p x} h => Parts.Chat.walkSafe (strengthen h)
    have walkPipe : ∀ {p x}, walkInvariant p x → PipeFrame l x.machine := fun {p x} h => Parts.Chat.walkPipe (strengthen h)
    have walkRequest : ∀ {p x e}, walkInvariant p x → ¬ RowStop l .chat (atPrefix l ds) x.machine → PendingPipe l x.machine e →
        PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e) := fun {p x e} h => Parts.Chat.walkRequest (strengthen h)
    have walkStep : ∀ {p x y d}, walkInvariant p x → ¬ RowStop l .chat (atPrefix l ds) x.machine →
        (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] → PipeEffects l x.machine d y.machine → walkInvariant (p ++ [d]) y := by
      intro p x y d prev stop go effects
      exact Parts.Chat.ChatWalkReach.step prev stop go effects
    have walkObserve : ∀ {p x y d}, walkInvariant p x → ¬ RowStop l .chat (atPrefix l ds) x.machine → ¬ PipeReplyAt l x.machine d →
        (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] → Observed l x.machine d := fun {p x y d} h => @Parts.Chat.walkObserve l device ds H cut here exhausted calls p x y d (strengthen h) (point h).decode
    let walkBudget : Nat := Parts.Chat.walkBudget l
    have walkReads : ∀ {p x}, walkInvariant p x → ¬ RowStop l .chat (atPrefix l ds) x.machine →
        PendingReadOpen x.machine l.tid := fun {p x} h before =>
      Parts.Chat.walkReads (strengthen h) (point h).requests before
    have walkCalls : ∀ {p x}, walkInvariant p x → ¬ RowStop l .chat (atPrefix l ds) x.machine →
        PendingCallAllowed x.machine l.tid := fun {p x} h before =>
      Parts.Chat.walkCalls (strengthen h) (point h).requests before
    have walkExternalStep : ∀ {p x d}, walkInvariant p x → CallLegs.External d → Engine.step P x.machine d = .reject ∨
        ∃ f a y, d = .trigger f a ∧ (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] ∧
          ExpiryContinuation l (RowStop l .chat (atPrefix l ds)) y.machine walkBudget := fun {p x d} h => @Parts.Chat.walkExternalStep l device ds H cut here exhausted calls restart fault @strengthen @walkObserve @walkReads @walkCalls p x d (strengthen h)
    exact {
      safe := walkSafe
      pipe := walkPipe
      request := walkRequest
      step := walkStep
      observe := walkObserve
      budget := walkBudget
      externalStep := walkExternalStep
      reads := walkReads
      calls := walkCalls
    }
  have chatRoom : walk.budget + 1 ≤ chatSuffix := Nat.le_refl _
  have chatStart : ∀ t, Thread.enterFn Img.image "chat"
        (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
        (atPrefix l ds).external mainCaller = some t →
      walkInvariant [] (launchThread Img.image (atPrefix l ds) l.tid (some t)) := fun _ entered => Parts.Chat.ChatWalkReach.start entered
  have chatEntrySites : SitesFrom l .chatBack ds := @Parts.Chat.chatEntrySites l device ds H cut here exhausted calls @strengthen walk
  have chatFaultAt : ∀ p x u rs,
      walkInvariant p x →
      (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = x.machine →
      Agrees Img.instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      Public.outcomes.StoreFaultEvidence Img.instrs.knows Img.image l.tid u →
      ChatFault l Img.instrs.knows l.tid u rs →
      ToCut l (RowStop l .chat (atPrefix l ds)) x.machine chatSuffix := fun p x u rs h => @Parts.Chat.chatFaultAt l device ds H cut here exhausted calls p x u rs (strengthen h)
  let normalRest : ∀ p x u out rs i y,
    let a := chatActivationAt l ds H
    let finish := (ds ++ p) ++ [.run i]
    walkInvariant p x → walkInvariant (p ++ [.run i]) y →
    (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted →
    atPrefix l (ds ++ p) = x.machine →
    Agrees Img.instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
    ReturnThread Img.image mainCaller out u →
    Public.Normal a out rs →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    Agrees Img.instrs.lifting y →
    Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out []) →
    OnlyTask y.machine l.tid →
    (Ladder.trace Spec.P l.initial finish).ending = .exhausted →
    atPrefix l finish = y.machine →
    ∃ J t sorted, Public.MainFrame a.env a.session.ckpt a.tp J out t sorted ∧
      ChatNormalReturnRest l ds finish J := by
    intro p x u out rs i y a finish atX atY exhaustedX machineX agreeX runningX onlyX
    intro returned normal step agreeY runningY onlyY exhaustedY machineY
    have returnHeap : ∃ J t sorted, Public.MainFrame a.env a.session.ckpt a.tp J out t sorted ∧
        HeapAt l finish J ∧ BudgetAt l .chatBack J := by
      simpa only [finish, List.append_assoc] using Parts.Chat.returnHeap (strengthen atY) runningY
    have returnReceipts : WalkReceipts l finish ds finish := by
      simpa only [finish, List.append_assoc] using Parts.Chat.returnReceipts (strengthen atY) runningY
    have returnKernel : KernelFacts l (atPrefix l finish) := by
      simpa only [finish, List.append_assoc] using Parts.Chat.returnKernel (strengthen atY)
    obtain ⟨J, t, sorted, frame, returnHeap, returnBudget⟩ := returnHeap
    exact ⟨J, t, sorted, frame, {
      heap := returnHeap
      receipts := returnReceipts
      budget := returnBudget
      kernel := returnKernel
    }⟩
  exact {
    I := walkInvariant
    walk := walk
    room := chatRoom
    start := chatStart
    sites := chatEntrySites
    normalRest := normalRest
    faultAt := chatFaultAt
  }


end Chat

section Tokenizer

open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Img Musl.Stdio

private noncomputable def tokInputs : TokenizerRowInputs where
  openBudget := Parts.TokenizerStdio.openBudget
  fopenCall := @Parts.Tokenizer.tokenizerFopen
  fopenMemory := @Parts.Tokenizer.fopenMemory
  frontExtra := by
    intro l entry H₀ ds J x tables fp cut atEntry done read
    obtain ⟨zero, fresh, image, mxcsr, allocs, bytes, gs⟩ :=
      Parts.Tokenizer.headerPreserved cut atEntry read
    refine ⟨done.physical, AmortizedReceipts.ofFront done.receipts, zero, fresh,
      ?_, ?_, image, mxcsr, allocs, bytes, gs⟩
    · dsimp only
      rw [← done.frame.rbp, done.object.vocab]
      exact fun nz => ((done.ownership.vocab).resolve_left nz).2
    · dsimp only
      rw [← done.frame.rbp, done.object.scores]
      exact fun nz => ((done.ownership.scores).resolve_left nz).2
  loopRegularBudget := Parts.TokenizerLoop.loopRegularBudget
  loopNullBudget := Parts.TokenizerLoop.loopNullBudget
  loopSeam _ _ _ cut :=
    loopReadSeamOf cut (null := fun hf pos sm dst0 zero fa sl r5 v53 v22 rw fr hp ph fi ar st ex eq ag ru on =>
      Parts.Tokenizer.loopNullRead cut hf pos sm dst0 zero fa sl r5 v53 v22 rw fr hp ph fi ar st ex eq ag ru on)
  backCost := Parts.TokenizerBack.backCost
  back cut _ head := by
    obtain ⟨_, cursor⟩ := head.file.1.cursor
    exact Parts.Tokenizer.tokenizerBackWalk cut head.toFileState head.file.2
      (Llama2c.BuildTokenizer.Build.consumedAtEnd cursor).2 (head.frame.outside cut.closed)

end Tokenizer

section Checkpoint

open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth Mallocng.ScratchDepth.Interior

open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderPhase ReaderFrame ReaderBlockEntry)

private noncomputable def checkpointHandoffs (l : Launch) (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l) (device : PipeDevice l) : CheckpointReadHandoffs l room words device := by
  let diagnosticBudget : Nat := Parts.CheckpointExits.diagnosticBudget l room words device
  let diagnosticExit : ∀ {b : Nat} {body : Body KernelData} {v : Regs} {k : KernelData}
    {ds : List Decision} {x : LinuxUserProofs.VM.State image} {ds0 H0 ph},
    DiagnosticBlock l ds0 v x.machine.external b body ph → ReaderFrame l ds0 H0 ph ds x.machine →
    (Ladder.trace P l.initial ds).ending = .exhausted →
    atPrefix l ds = x.machine →
    Agrees instrs.lifting x →
    Running x l.tid (Llama2c.ReadCheckpoint.block b body v k []) →
    OnlyTask x.machine l.tid →
    CheckpointPhysical l x.machine →
    KernelFacts l x.machine →
    FramedToCut l .weights (Here Concrete.carry l .weights) ds x
      (diagnosticBudget + armedCount l.initial.external) ∧
    ExpiryContinuation l (Here Concrete.carry l .weights) x.machine
      (diagnosticBudget + armedCount x.machine.external) := by
    intro b body v k ds x ds0 H0 ph block
    cases block with
    | b24 fp H regs consumed =>
      exact fun frame => @Parts.Checkpoint.checkpointExitB24 l room words device v k ds x ds0 H0 fp H frame regs consumed
    | b25 regs df path extra =>
      exact fun frame => @Parts.Checkpoint.checkpointExitB25 l room words device v k ds x ds0 H0 frame regs df path extra
    | b27 regs df =>
      exact fun frame => @Parts.Checkpoint.checkpointExitB27 l room words device v k ds x ds0 H0 frame regs df
    | b29 regs df =>
      exact fun frame => @Parts.Checkpoint.checkpointExitB29 l room words device v k ds x ds0 H0 frame regs df
  exact {
    checkpointFopenObligations := @Parts.Checkpoint.checkpointFopenObligations l
    checkpointFcloseObligations := @Parts.Checkpoint.checkpointFcloseObligations l
    checkpointFreadObligations := @Parts.Checkpoint.checkpointFreadObligations l
    checkpointFseekObligations := @Parts.Checkpoint.checkpointFseekObligations l
    checkpointFtellObligations := @Parts.Checkpoint.checkpointFtellObligations l
    checkpointOpenObligations := @Parts.Checkpoint.checkpointOpenObligations l
    checkpointMmapObligations := @Parts.Checkpoint.checkpointMmapObligations l
    atFopen := @Parts.Checkpoint.atFopen l
    ofKeptBytes := @Parts.Checkpoint.ofKeptBytes l
    afterFopen := @Parts.Checkpoint.afterFopen l
    afterFopenNull := @Parts.Checkpoint.afterFopenNull l
    afterFread := @Parts.Checkpoint.afterFread l
    afterFseek := @Parts.Checkpoint.afterFseek l
    afterFtell := @Parts.Checkpoint.afterFtell l
    afterFclose := @Parts.Checkpoint.afterFclose l
    afterOpen := @Parts.Checkpoint.afterOpen l
    afterOpenFail := @Parts.Checkpoint.afterOpenFail l
    afterMmap := @Parts.Checkpoint.afterMmap l
    checkpointMapperCut := @Parts.Checkpoint.checkpointMapperCut l
    checkpointNoLockfile := @Parts.Checkpoint.checkpointNoLockfile l
    atFopenExtra := @Parts.Checkpoint.atFopenExtra l
    ofKeptBytesExtra := @Parts.Checkpoint.ofKeptBytesExtra l
    afterFopenExtra := @Parts.Checkpoint.afterFopenExtra l
    afterFopenNullExtra := @Parts.Checkpoint.afterFopenNullExtra l
    afterFreadExtra := @Parts.Checkpoint.afterFreadExtra l
    afterFseekExtra := @Parts.Checkpoint.afterFseekExtra l
    afterFtellExtra := @Parts.Checkpoint.afterFtellExtra l
    afterFcloseExtra := @Parts.Checkpoint.afterFcloseExtra l
    atFopenSentinels := @Parts.Checkpoint.atFopenSentinels l
    ofKeptBytesSentinels := @Parts.Checkpoint.ofKeptBytesSentinels l
    afterFopenSentinels := @Parts.Checkpoint.afterFopenSentinels l
    afterFreadSentinels := @Parts.Checkpoint.afterFreadSentinels l
    afterFseekSentinels := @Parts.Checkpoint.afterFseekSentinels l
    afterFtellSentinels := @Parts.Checkpoint.afterFtellSentinels l
    afterFcloseSentinels := @Parts.Checkpoint.afterFcloseSentinels l
    afterOpenSentinels := @Parts.Checkpoint.afterOpenSentinels l
    afterMmapSentinels := @Parts.Checkpoint.afterMmapSentinels l
    diagOrdBudget := diagnosticBudget
    diagnosticExit := diagnosticExit
  }

/-- Reader-side assembly on the pinned field interface. The returned frame carries
    the suffix game, so the entry adapter can stop its CallSteps witness at entry. -/
private noncomputable def checkpointInputs (l : Launch) (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l) (device : PipeDevice l)
    (sites : ∀ ds, SiteBoundary l .checkpoint ds →
      (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds) :
    CheckpointReadInputs l room words device := by
  let framedSuffix : CheckpointReadHandoffs l room words device → Nat := @Llama2c.ReadCheckpoint.CheckpointSuffix.framedSuffix l room words device sites
  have checkpointFileMalloc : ∀ ds H, CutState l .checkpoint ds H →
      Here Concrete.carry l .checkpoint (atPrefix l ds) →
      ∃ p : FileReader.FileMalloc l, B16CloseSite l p := @Parts.Checkpoint.checkpointFileMalloc l room words device sites
  have checkpointEntry : ∀ h : CheckpointReadHandoffs l room words device,
      ∀ ds H, CutState l .checkpoint ds H → Here Concrete.carry l .checkpoint (atPrefix l ds) →
      (Ladder.trace P l.initial ds).ending = .exhausted →
      ∃ (x : LinuxUserProofs.VM.State image) (t : Thread KernelData), x.machine = atPrefix l ds ∧
        Agrees instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid ∧
        FramedToCut l .weights (Here Concrete.carry l .weights) ds x (framedSuffix h) := @Parts.Checkpoint.checkpointEntry l room words device sites
  let handoffs := checkpointHandoffs l room words device
  refine checkpointReadInputsOf 0 (framedSuffix handoffs) ?_ sites
  intro s here
  obtain ⟨ds, H, ex, atS, cut⟩ := here.2.1
  have atCut : Here Concrete.carry l .checkpoint (atPrefix l ds) := atS.symm ▸ here
  obtain ⟨p, close⟩ := checkpointFileMalloc ds H cut atCut
  obtain ⟨x, t, machine, agree, running, only, game, F, holds, budget⟩ :=
    checkpointEntry handoffs ds H cut atCut ex
  exact ⟨p, close, F.withContinuation (framedSuffix handoffs), x, t, 0, fun _ _ => True,
    machine.trans atS, ⟨holds, game.game⟩, agree, running, only, Nat.le_refl _, budget,
    .stop trivial, fun _ _ _ held _ _ _ _ => held.2⟩

end Checkpoint

open Spec.Llama2c Llama2c.ChatLoop Llama2c.ReadCheckpoint Llama2c.BuildTokenizer.Machine

/-- The parts of the composition: the checkpoint-read, tokenizer and chat fields, with the site
    proofs that supply heap room and shutdown words. `ProvableZdr.Llama2c.PendingCallOk` reads
    its export off the same parts. -/
theorem parts : Composition.Parts := by
  let encode := fun l ds H cut here => chatEncodePremisesAtCut (exit := chatExit) (fault := ChatFault l) cut (encodeFacts l ds H cut here)
    (fun htid cert atSite hist => ChatFault.ofEncode htid cert atSite hist)
  let bound := fun l ds H cut here => chatEncodeBoundAtCut (exit := chatExit) (fault := ChatFault l) cut (encodeFacts l ds H cut here)
    (fun htid cert atSite hist => ChatFault.ofEncode htid cert atSite hist)
  let chatIntervals := chatSitesOf chatInterior encode bound positionLayouts
  -- The handoffs for the field take heap room and shutdown words. The site
  -- proof that supplies those globals must already hold for each launch.
  have checkpointSites : ∀ l ds, SiteBoundary l .checkpoint ds →
      (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds := @Parts.Checkpoint.checkpointSites
  let checkpointIntervals := fun l => SitesFrom.interval (checkpointSites l)
  exact {
    checkpointRead := checkpointReadField (fun l room words device =>
      checkpointInputs l room words device (checkpointSites l))
    tokenizer := tokenizerField tokInputs
    chat := chatFieldOf chatInterior encode bound positionLayouts
    heapRoom := heapRoomOf checkpointIntervals (tokenizerSites tokInputs) chatIntervals
    shutdownWords := shutdownWordsOf checkpointIntervals (tokenizerSites tokInputs) chatIntervals
  }

/-- The llama2c release claim `ZeroDataRetention` for the engine and gate ELFs: the engine's size,
    Confined and PrefixConfined for every launch, and DeployLaunchOk for the gate's deployment. -/
theorem _root_.ProvableZdr.Llama2c.zero_data_retention : ZeroDataRetention cfg Gate.gateElf Gate.engineElf :=
  Composition.zero_data_retention_of_parts parts

/-- The engine, current in user mode at the end of any decision prefix that has not stopped, is
    ready to step. This is the gate's `EngineUserReady`. -/
theorem _root_.ProvableZdr.Llama2c.engine_user_ready :
    ∀ {loaded tid launch limits body sys user ports},
      LaunchFor Gate.engineElf loaded tid launch limits body sys user ports →
      ∀ ds, let tr := Ladder.trace P loaded ds
        tr.ending = .exhausted → tr.state.external.current = some tid →
        (tr.state.external.task? tid).map Task.phase = some .user → X86Proofs.ReadyToStepCore tr.state :=
  Composition.engine_user_ready_of_parts parts

/-- Every `read` or `readv` the engine issues at the end of a decision prefix that has not stopped
    names an open descriptor. This is the gate's `Engine.PrefixReadDescriptorPresent`. -/
theorem _root_.ProvableZdr.Llama2c.prefix_read_descriptor_present :
    ∀ {loaded tid launch limits body sys user ports},
      LaunchFor Gate.engineElf loaded tid launch limits body sys user ports →
      ∀ ds, let tr := Ladder.trace P loaded ds
        tr.ending = .exhausted → ∀ {answers u es c},
        LinuxUser.Engine.step P tr.state (.reply answers) = .next u es →
        (Spec.Gate.Edge.mk tr.state (.reply answers) u es).call = some c →
        c.tid = tid → (c.nr = 0 ∨ c.nr = 19) →
        ∃ f, LinuxUserPrelude.descriptorFile? tr.state tid (c.args.arg1.setWidth 32).toNat = some f :=
  Composition.prefix_read_descriptor_present_of_parts parts

end ProvableZdr.Llama2c.ZeroDataRetention
