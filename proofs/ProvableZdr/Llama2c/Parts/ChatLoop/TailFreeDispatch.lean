import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.ChatLoop.NativeTailLedger
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.ChatLoop.HeapVisitCarry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Parts.Chat.PureLocal

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

namespace TailFreeDispatch
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

private theorem keeps47 : BodyKeeps (Img.Fn.chat.b47 Img.place_chat) := by
  check_file_body Img.Fn.chat.b47

private theorem counts47 : (Img.Fn.chat.counts 47).length = 9 := by
  decide +kernel

private theorem ordinary47 :
    (List.range 9).all (fun i =>
      MallocReach.ordinaryPC (Img.place_chat.pc Img.Fn.chat.fn.code
        (Img.Fn.chat.fn.code.firsts.get 47 + i))) = true := by
  decide +kernel

private theorem loadTimers {a b : KernelData} (t : TimersExpired a b) (p : BitVec 64) (bits : Nat) :
    memLoad b p bits = memLoad a p bits := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem visitHeapTimers {l entry m k J}
    (p : ChatPersistent l entry m) (visit : ChatVisitHeap l entry m J)
    (t : TimersExpired m k) : ChatVisitHeap l entry k J := by
  induction t with
  | refl => exact visit
  | @expire m _ file desc st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    have moved := visit.afterLocal (m' := expiredKernel m file st dl tm) (W := []) p rfl rfl
      (by simp) (fun _ _ _ => rfl)
    exact ih (p.afterTimers one) moved.1

private theorem chatStackMain : ChatStack mainCaller :=
  ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩

private theorem block47Inv {v m i u} (apart : Basic.Space.FilesApart m) (hi : i < 9)
    (path : StepsN Img.image i (Output.Newline.finish v m mainCaller) u) :
    u.fn = "chat" ∧ u.label = 47 ∧ u.index = i ∧ u.stack = mainCaller ∧
      BodyKeeps u.cursor.body ∧ Files m u.cursor.store := by
  have go : ∀ {j a b}, a.fn = "chat" → a.label = 47 → a.index + j < 9 →
      a.stack = mainCaller → BodyKeeps a.cursor.body → Files m a.cursor.store →
      StepsN Img.image j a b →
      b.fn = "chat" ∧ b.label = 47 ∧ b.index = a.index + j ∧ b.stack = mainCaller ∧
      BodyKeeps b.cursor.body ∧ Files m b.cursor.store := by
    intro j a b hfn hlab hsum hst hbk hfi p
    induction p with
    | zero => exact ⟨hfn, hlab, by omega, hst, hbk, hfi⟩
    | @succ r a mid b first rest ih =>
      have lookup : Img.image.func a.fn = some (Img.Fn.chat.ir Img.place_chat) := by
        rw [hfn]; exact ForwardSite.lookup
      have inside : a.index + 1 < ((Img.Fn.chat.ir Img.place_chat).counts a.label).length := by
        change a.index + 1 < (Img.Fn.chat.counts a.label).length
        rw [hlab, counts47]
        omega
      rw [Thread.step_inside lookup inside] at first
      split at first
      · rename_i c moved
        cases first
        obtain ⟨hbk', hfi'⟩ := hbk.advance moved hfi
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          ih hfn hlab (by change a.index + 1 + r < 9; omega) hst hbk' hfi'
        exact ⟨h1, h2, by change b.index = a.index + 1 + r at h3; omega, h4, h5, h6⟩
      · cases first
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    go rfl rfl (by change 0 + i < 9; omega) rfl keeps47 ⟨apart, rfl, fun _ _ _ _ => rfl⟩ path
  exact ⟨h1, h2, by change u.index = 0 + i at h3; omega, h4, h5, h6⟩

private theorem epilogueSteps {v m} {t : Thread KernelData} (apart : Basic.Space.FilesApart m)
    (steps : StepsLe Img.image 9 (Output.Newline.finish v m mainCaller) t)
    (atFree : t.fn = "free") :
    StepsN Img.image 9 (Output.Newline.finish v m mainCaller) t := by
  obtain ⟨k, le, walk⟩ := steps
  have hk : k = 9 := by
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro lt
    have hfn := (block47Inv apart lt walk).1
    rw [atFree] at hfn
    exact (by decide : "free" ≠ "chat") hfn
  subst hk
  exact walk

private theorem epiloguePurePath {l v m} (apart : Basic.Space.FilesApart m) :
    PurePath l (Output.Newline.finish v m mainCaller) 9 := by
  intro i u w hi path step
  obtain ⟨hfn, hlab, hidx, hst, hbk, hfi⟩ := block47Inv apart hi path
  refine ⟨by rw [hfn]; exact .inl (by decide), by rw [hfn]; trivial,
    by rw [hst]; exact chatStackMain, by rw [hfn]; decide, ?_, ?_⟩
  · intro base s hat
    obtain ⟨e, found, rip⟩ := hat.rip
    rw [hfn] at found
    cases Option.some.inj ((show Img.image.entry "chat" = some ⟨Img.Fn.chat.fn, Img.place_chat⟩ from rfl).symm.trans found)
    change s.RIP = Img.place_chat.pc Img.Fn.chat.fn.code (Img.Fn.chat.fn.code.firsts.get u.label + u.index) at rip
    rw [rip, hlab, hidx]
    exact List.all_eq_true.mp ordinary47 i (List.mem_range.mpr hi)
  · exact (hbk.next ⟨hfi.1, rfl, fun _ _ _ _ => rfl⟩ step).2

private theorem tailAdmission {l ds H}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    {J visits tokens q y v} {fc : Call}
    (hVisits : visits ≤ 512)
    (curY : Cursor l ds J visits q y)
    (elapsed : TimersExpired fc.mem y.machine.external)
    (epTail : Output.Epilogue.Tail (chatCaller (atPrefix l ds)) fc v fc.mem tokens)
    (dfO : v[22].get 1 = 0)
    (aliveO : ChatPersistent l (atPrefix l ds) fc.mem)
    (visitO : ChatVisitHeap l (atPrefix l ds) fc.mem J)
    (stdioO : Musl.Stdio.PipeStdioInv l (Musl.Stdio.FileHeap.owns J) [] { l.initial with external := fc.mem })
    (allocated : (tokens, 4608) ∈ J.allocs)
    (arrayO : memLoad fc.mem (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = tokens)
    (runY : Running y l.tid
      (⟨"free", 0, 0, ⟨fc.args, Img.Fn.free.b0 Img.place_free, y.machine.external⟩, mainCaller⟩ : Thread KernelData)) :
    let fc' : Call := { fc with mem := y.machine.external }
    let inv := Llama2c.Main.Cleanup.freeInvocation (ds ++ q) y mainCaller 0x401293
    let hc : HeapCall := ⟨fc', heapEnv l, J, 0x418078, chatFinalKeep (atPrefix l ds)⟩
    let r : ChatRoot := ⟨inv, .tail, hc, 512, visits⟩
    r.Admitted l ds ∧
      Output.Epilogue.Tail (chatCaller (atPrefix l ds)) fc' v y.machine.external tokens := by
  intro fc' inv hc r
  let k := y.machine.external
  have epTail' : Output.Epilogue.Tail (chatCaller (atPrefix l ds)) fc' v k tokens :=
    ⟨epTail.arg, epTail.stack, (loadTimers elapsed fc.rsp 64).trans epTail.ret,
      rfl, epTail.bank, epTail.df⟩
  have df' : fc'.args[22].get 1 = 0 := by rw [epTail'.df]; exact dfO
  have persistent' : ChatPersistent l (atPrefix l ds) k := aliveO.afterTimers elapsed
  have visit' : ChatVisitHeap l (atPrefix l ds) k J := visitHeapTimers aliveO visitO elapsed
  have owner' : MainHeapState l (atPrefix l ds) k J := visit'.mainHeap
  have stdio' : Musl.Stdio.PipeStdioInv l (Musl.Stdio.FileHeap.owns J) [] { l.initial with external := k } :=
    Loop.stdioAfterTimers stdioO elapsed
  have array' : memLoad k (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = tokens :=
    (loadTimers elapsed _ _).trans arrayO
  have pre0 := freeHeapPre_of_mainHeap cut here persistent' owner' stdio' epTail' df'
  have pre : (freeSpec replyRule).pre hc fc'.args k :=
    ⟨pre0, .inr ⟨4608, by rw [epTail'.arg]; exact allocated⟩, heapReplyRule _⟩
  let tFree : Thread KernelData :=
    ⟨"free", 0, 0, ⟨fc'.args, Img.Fn.free.b0 Img.place_free, k⟩, mainCaller⟩
  have enterFree : Thread.enterFn Img.image "free" fc'.args k mainCaller = some tFree := by
    rw [Thread.enterFn_of_func (show Img.image.func "free" = some (Img.Fn.free.ir Img.place_free) from rfl)]
    rfl
  have rootRel : ThreadRel Img.instrs 0 tFree (atPrefix l (ds ++ q)) := by
    rw [curY.machine]; exact running_relation curY.agrees runY
  have rootSP : fc'.rsp = reg (atPrefix l (ds ++ q)) .rsp := congrArg (Value.get 64)
    (rootRel.boundary.at_knows 4 4 (by change (4, 4) ∈ entryMap (Img.Fn.free.live 0); decide +kernel)).2
  have pcRet : fc'.ret = 0x401293 := epTail'.ret.trans (chatEntryReturnWord cut here)
  have rootStore : k = (atPrefix l (ds ++ q)).external := rootRel.store
  have rspNat : fc'.rsp.toNat = (mainBase (atPrefix l ds) + 968).toNat - 976 := by
    rw [epTail'.stack, chatCaller_rsp]
    have eqn (s : KernelState) : reg s .rsp = (mainBase s + 968) - BitVec.ofNat 64 976 := by
      unfold mainBase; generalize reg s .rsp = regSp; bv_omega
    rw [eqn]
    exact persistent'.window.at_ (by decide)
  have slot : ChatSlot l H (atPrefix l ds) := cut.extra
  have top := slot.locals.top
  have winLow := persistent'.window.low
  have stackBase := persistent'.layout.stackBase
  have low : fc'.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by omega
  have room : (reg (atPrefix l (ds ++ q)) .rsp).toNat + 8 < 2^64 := by
    rw [← rootSP]; exact Nat.lt_of_le_of_lt low (by decide)
  have floor : 0x401100 ≤ (reg y.machine .rsp).toNat := by
    rw [← curY.machine, ← rootSP]; omega
  have rootPC : AtPC l (atPrefix l (ds ++ q)) Composition.Cut.freeSampler.pc := by
    obtain ⟨e, found, rip⟩ := rootRel.boundary.rip
    change Img.image.entry "free" = some e at found
    cases Option.some.inj (found.symm.trans (show Img.image.entry "free" = some ⟨Img.Fn.free.fn, Img.place_free⟩ from rfl))
    exact ⟨⟨ds ++ q, curY.exhausted, rfl⟩,
      by rw [curY.machine]; exact runY.current, by rw [curY.machine]; exact runY.user, rip⟩
  have retWord : Composition.Word (atPrefix l (ds ++ q)) (reg (atPrefix l (ds ++ q)) .rsp) 8 (0x401293 : BitVec 64).toNat := by
    rw [← rootSP]
    apply Llama2c.Main.BuildTokenizerSampler.wordOfLoad (s := atPrefix l (ds ++ q))
      (by rw [← rootStore]; exact pre0.ret.1) (by decide) low
    rw [← rootStore]
    exact pcRet
  have live : inv.Live l (ds ++ q) y :=
    (Llama2c.Main.Cleanup.openFreeInvocation pre enterFree curY.agrees runY curY.phys.only
      floor curY.phys.kernel.socketAbsent curY.phys.noExternalZombie curY.exhausted
      curY.machine rootPC retWord room).1
  have paidY : ChatPaid l ds (ds ++ q) J (loopFixed visits) visits := by
    obtain ⟨a0, turns, hq, paid0, gap⟩ := curY.anchor
    have eqM : atPrefix l ((ds ++ a0) ++ turns) = y.machine := by
      rw [List.append_assoc, ← hq]; exact curY.machine
    have heap := paid0.selected.travel gap (by rw [eqM]; exact owner'.inv)
    exact ⟨by rw [hq, ← List.append_assoc]; exact heap, curY.pages, curY.closed⟩
  refine ⟨?_, epTail'⟩
  refine ⟨paidY, ⟨rfl, hVisits⟩, rfl, rfl, (fun h => nomatch h), pcRet.symm, curY.machine,
    curY.phys, curY.agrees, floor, live, ⟨tFree, enterFree, runY⟩, pre, chatStackMain,
    ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨⟨persistent', owner', stdio',
      ⟨v, tokens, epTail', allocated, array'⟩, df'⟩, rfl, rfl, rfl⟩⟩

end TailFreeDispatch

/-- Dispatch the token-array tail free and close its matching main return. -/
theorem tailDispatch {l ds H}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pure : PureTransport l ds)
    (alloc : AllocSlice l ds H)
    (tail : TailPoint l ds H (ChatReachedPoint l ds H)) :
    TailDispatch l ds H := by
  intro t p x last
  let a := chatActivationAt l ds H
  obtain ⟨v, m, c, o, rs, q0, source, hPos, hVisits,
    markQ, runSource, pipeState, nlArgs, lastPrinted, replies,
    spO, ctrlO, dfO, visitHeap, markP, runX⟩ := last
  obtain ⟨phase, epoch, user, memO⟩ := lastPrinted.memory
  have roomO : Musl.Fmt.Region o.store (Alloc.sp a.caller) 2384 :=
    (show Alloc.sp a.caller - 8 + BitVec.ofNat 64 8 = Alloc.sp a.caller from BitVec.sub_add_cancel ..) ▸
      memO.room.sub 8 2384 (by decide) (by decide)
  obtain ⟨fc, epTail, toFreeSteps⟩ :=
    Output.Epilogue.toFree spO ctrlO roomO memO.saves memO.array mainCaller
  let tFree : Thread KernelData :=
    ⟨"free", 0, 0, ⟨fc.args, Img.Fn.free.b0 Img.place_free, fc.mem⟩, mainCaller⟩
  have enterFree : Thread.enterFn Img.image "free" fc.args fc.mem mainCaller = some tFree := by
    rw [Thread.enterFn_of_func (show Img.image.func "free" = some (Img.Fn.free.ir Img.place_free) from rfl)]
    rfl
  have storeO : o.store = x.machine.external := (ScratchDepth.Interior.running_relation markP.agrees runX).store
  have apartO : Basic.Space.FilesApart o.store := by rw [storeO]; exact markP.phys.kernel.filesApart
  have steps9 : StepsN Img.image 9 (Output.Newline.finish o.values o.store mainCaller) tFree :=
    TailFreeDispatch.epilogueSteps apartO (toFreeSteps tFree enterFree) rfl
  have pureLocal : ChatPureLocal := Chat.chatPureLocal Certificates.ChatCode.ReplayLocality.chatBlockLocal
  have epilogueLeg := covered (H := H)
    (pure markP.cursor runX steps9 (TailFreeDispatch.epiloguePurePath apartO)) hVisits pureLocal
  apply bind epilogueLeg
  rintro q y ⟨curY, runY, elapsed⟩
  have elapsedFc : TimersExpired fc.mem y.machine.external := elapsed
  have epTailFc : Output.Epilogue.Tail (chatCaller (atPrefix l ds)) fc o.values fc.mem t.tokens :=
    ⟨epTail.arg, epTail.stack, epTail.ret, rfl, epTail.bank, epTail.df⟩
  have aliveFc : ChatPersistent l (atPrefix l ds) fc.mem := by
    rw [epTail.mem]; exact lastPrinted.alive
  have visitFc : ChatVisitHeap l (atPrefix l ds) fc.mem t.J := by
    rw [epTail.mem]; exact visitHeap
  have stdioFc : Musl.Stdio.PipeStdioInv l (Musl.Stdio.FileHeap.owns t.J) [] { l.initial with external := fc.mem } := by
    rw [epTail.mem]; exact memO.stdio
  have arrayFc : memLoad fc.mem (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = t.tokens := by
    rw [epTail.mem]; exact memO.array
  obtain ⟨admitted, epTail'⟩ := TailFreeDispatch.tailAdmission cut here hVisits curY elapsedFc
    epTailFc dfO aliveFc visitFc stdioFc memO.allocated arrayFc runY
  let atMain : ChatPred := fun q' y' =>
    ChatReachedPoint l ds H q' y' ∧ ∃ out, Running y' l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])
  have freeLeg : ChatSlice l ds (ChatReachedPoint l ds H) atMain q y := by
    apply alloc atMain admitted rfl rfl
    intro p' z active u out i y' rs' J' body runZ ret go _ closed
    have hp := closed.post
    simp only [ChatCallSite.request, Option.isSome, Bool.false_eq_true, ite_false] at hp
    have abi := epTail'.returned hp.returns
    have tag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
      abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value)) (chatEntryReturnWord cut here))
    have popped : Thread.ret Img.image mainCaller out = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
      Llama2c.Main.LegPlans.Site.ret (s := .chat) (outer := []) tag
    obtain ⟨_, _, _, _, walk⟩ := body.walked
    have agZ : Agrees Img.instrs.lifting z := (walk body.inside).1.environment.1
    obtain ⟨_, actual, resumed, _⟩ := Img.instrs.run_step (ret.step.trans popped) agZ runZ i
    rw [go] at actual
    cases actual
    exact ⟨(tail body rfl runZ ret go resumed closed).1, out, resumed⟩
  apply bind freeLeg
  rintro q' y' ⟨reached, out, resumed⟩
  refine ⟨fun r' z' => r' = q' ∧ z' = y', ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨reached, fun noStop _ _ => ?_⟩
  obtain ⟨frames, hStack, _⟩ := reached.replay noStop resumed
  change [] = frames ++ [.call "main" 26 (some ⟨64, 0x401293⟩)] at hStack
  have hLen := congrArg List.length hStack
  simp at hLen

end ProvableZdr.Llama2c.Parts.ChatLoop
