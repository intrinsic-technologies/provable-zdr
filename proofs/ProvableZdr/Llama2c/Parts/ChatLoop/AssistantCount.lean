import ProvableZdr.Llama2c.Parts.ChatLoop.AssistantCount.Call

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Musl.Stdio Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior

namespace AssistantCount
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem differentFn {a b : Thread KernelData} (same : StepsN Img.image 0 a b) : a.fn ≠ b.fn → False := by
  cases same
  exact fun h => h rfl

private theorem printReady {c : Call} {k} (ready : Print.Entry c) (el : TimersExpired c.mem k) :
    Print.Entry ⟨c.args,k⟩ := by
  obtain ⟨args,m⟩ := c
  change TimersExpired m k at el
  induction el with
  | refl => exact ready
  | expire _ _ _ _ _ ih =>
    apply ih
    exact ⟨⟨ready.room.read,ready.room.write,ready.room.apart⟩, ready.integerArgs, ready.ret, ready.halves⟩

/-- The four bytes of the token count live at caller SP + 92. They survive the
    push and all stdout writes. The callee-saved registers identify the same
    first or subsequent turn after RET. -/
private theorem countBack {l ds H} {t : Visit} {again v m c o}
    (p : ChatPersistent l (atPrefix l ds) m)
    (old : Loop.CountEntry ((chatActivationAt l ds H).loop t.tokens) again t.pos v m)
    (passed : Assistant.Passed again v m c) (abi : c.Returns o) (df : o.values[22] = c.args[22])
    (frame : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m o.store) :
    Loop.CountEntry ((chatActivationAt l ds H).loop t.tokens) again t.pos o.values o.store := by
  let sp := Alloc.sp (chatCaller (atPrefix l ds))
  obtain ⟨main, spN, low, high, lim⟩ := p.frameNat
  change sp.toNat = _ at spN
  have above := frame.above p (by change _ ≤ sp.toNat; omega)
  have eqn : memLoad o.store (sp+92) 32 = memLoad m (sp+92) 32 := by
    have addr : (sp+92).toNat = sp.toNat+92 :=
      toNat_add_ofNat (n := 96) (by omega) (by decide : 92 < 96)
    apply memLoad_congr
    intro i hi
    have off := toNat_add_ofNat (a := sp+92) (n := 4) (by omega) hi
    exact above _ (by change sp.toNat ≤ _; omega) (by omega)
  have saved := passed.saved.trans abi.2.2
  exact {
    position := by
      cases again with
      | false => exact old.position
      | true =>
        change ((word o.values 5).setWidth 32).toNat = _
        rw [saved.2.1]
        exact old.position
    two := eqn.symm ▸ old.two
    stack := by
      rw [abi.2.1, passed.rsp, BitVec.sub_add_cancel]
      exact old.stack
    sampler := saved.2.2.2.1.trans old.sampler
    controls := saved.2.2.2.2.2.2.trans old.controls
    df := (df.trans passed.df) ▸ old.df
    first := fun h => saved.2.2.2.2.1.trans (old.first h)
    reset := fun h => by
      unfold Assistant.index
      rw [saved.1]
      exact old.reset h
  }

private theorem body10 : BodyKeeps (Img.Fn.chat.b10 Img.place_chat) := by check_file_body Img.Fn.chat.b10
private theorem body32 : BodyKeeps (Img.Fn.chat.b32 Img.place_chat) := by check_file_body Img.Fn.chat.b32

private theorem guidePath {l again v m n} (bound : n ≤ 3) (apart : Basic.Space.FilesApart m) :
    PurePath l (Assistant.guide again v m mainCaller) n := by
  refine blockPath (l := l) (t := Assistant.guide again v m mainCaller) (n := n) rfl rfl ?_ ?_ ?_ apart
  · cases again <;> change 0+n ≤ 3 <;> simpa using bound
  · cases again with
    | false =>
      have ordinary : ∀ j : Fin 3, MallocReach.ordinaryPC
          (Img.place_chat.pc Img.Fn.chat.code (56 + j.val)) = true := by decide +kernel
      exact fun i hi => ordinary ⟨i, hi⟩
    | true =>
      have ordinary : ∀ j : Fin 3, MallocReach.ordinaryPC
          (Img.place_chat.pc Img.Fn.chat.code (135 + j.val)) = true := by decide +kernel
      exact fun i hi => ordinary ⟨i, hi⟩
  · cases again with | false => exact body10 | true => exact body32

end AssistantCount
open AssistantCount
set_option maxRecDepth 12000
set_option maxHeartbeats 320000
attribute [local irreducible] argsOf X86Proofs.memStore

/-- Push the assistant printf and resume its paid count entry. -/
theorem assistantCount {l ds H}
    (cut : CutState l .chat ds H)
    (pure : PureTransport l ds)
    (printf : Printf l ds) :
    AssistantPrint l ds H := by
  intro t again p x v m phase epoch user a short visits first count mem budget run mark
  let entry := atPrefix l ds
  have store : m = x.machine.external := (running_relation mark.agrees run).store
  have alive : ChatPersistent l entry m := store ▸ mark.persistent
  have sp : word v 4 = Alloc.sp (chatCaller entry) := count.stack
  have room : Musl.Fmt.Region m (word v 4-232) 232 := by
    rw [sp, chatCaller_sp_eq, show ∀ b : Ptr, b-(BitVec.ofNat 64 3352)-232 = b-(BitVec.ofNat 64 3584) by intro b; bv_omega]
    exact alive.regionAt (off := 3584) (len := 232) (by decide) (by decide)
  obtain ⟨c, ⟨n, le, path⟩, passed⟩ := Assistant.toPrint again v m mainCaller room
  cases n with
  | zero => exact False.elim (differentFn path (by decide : ("chat" : String) ≠ "printf"))
  | succ n =>
    have inspected : PurePath l (Assistant.guide again v m mainCaller) (n+1) :=
      guidePath (l := l) (again := again) (v := v) le (store ▸ mark.phys.kernel.filesApart)
    apply NativePrompt.bind (pure mark.cursor run path inspected).ofPure
    rintro q y ⟨cur, callRun, elapsed⟩
    change TimersExpired c.mem y.machine.external at elapsed
    let d : Call := ⟨c.args,y.machine.external⟩
    have wordEq : d.ret = c.ret := returnWord elapsed
    have pushedTime := elapsed
    rw [passed.mem,sp] at pushedTime
    have push := pushed alive mem.stdio mem.input mem.task pushedTime
    have fmtLen : GuidePrintfKind.assistant.emitted.length = 11 := by decide +kernel
    have cap : prefixLimit t.pos + Output.guideBytes t.pos true ≤ Llama2c.outMax := by
      cases h : t.pos with
      | zero => decide +kernel
      | succ i =>
        simp only [Output.guideBytes, prefixLimit, Nat.succ_ne_zero, ↓reduceIte]
        rw [show userGuide.length = 6 by decide +kernel, show assistantGuide.length = 11 by decide +kernel]
        change 50+27*i+17 ≤ 13848
        omega
    have controls : savedControls c.args = savedControls (chatCaller entry).args :=
      passed.saved.2.2.2.2.2.2.trans count.controls
    have fs0 : word (chatCaller entry).args 53 = 0x418078 := cut.extra.locals.fs
    have savedFs := fsFrom (v := c.args) (w := (chatCaller entry).args) controls fs0
    have pre : PrintEntry l entry t.J d .assistant phase := {
      abi := printReady passed.ready elapsed
      format := passed.format
      text := fun _ _ h => by cases h
      fs := savedFs
      df := passed.df ▸ count.df
      rsp := passed.rsp.trans (by rw [sp,slotEq])
      persistent := push.alive
      stdio := push.stdio
      input := push.input
      task := push.task
      budget := by
        rw [fmtLen]
        exact push.spent ▸ Nat.le_trans budget cap
    }
    have seg := printf pre cur (callStack (Assistant.countLabel again) (Assistant.pc again))
      (ReturnGuard.call (wordEq.trans passed.ret) (by cases again <;> rfl))
      (Assistant.printfEntry again d mainCaller) callRun
    apply NativePrompt.mapEnd seg.chunk
    rintro r z ⟨o,rs,u,_,post,ret,runO,curO⟩
    have abi : c.Returns o := ⟨post.abi.1.trans (congrArg (fun w : Ptr => some (⟨64,w⟩ : Value)) wordEq),post.abi.2⟩
    have resumed := Assistant.afterPrint passed abi mainCaller
    have dest : u = Assistant.count again o.values o.store mainCaller := Thread.Outcome.next.inj (ret.symm.trans resumed)
    subst u
    have storeO : o.store = z.machine.external := (running_relation curO.agrees runO).store

    -- The returned count and tokenizer reserve use the heap selected before the push.
    have frame := keptAtCaller alive push post.kept
    have space := post.space.trans push.space
    have fs := post.fs.trans push.fs
    obtain ⟨visit,sorted⟩ := ChatVisitHeap.afterStdout alive mem.facts space fs frame
    obtain ⟨ep,timer⟩ := post.persistent.timers
    have memory := pipeMemory_afterStdout (lc := a.loop t.tokens) rfl rfl rfl rfl alive post.persistent
      mem.toPipeMemoryAt post.stdio post.input timer post.task space fs frame
    have sortedSlot : (a.loop t.tokens).sortedSlot = mainBase entry + 384 :=
      chatHeapActivation_loop_sortedSlot ..
    have reserved := encodeReserveAt.transport mem.reserve (alive.sameProcess post.persistent)
      (sortedSlot ▸ sorted)
    have sortedO : t.visits = 0 ↔ memLoad z.machine.external (mainBase entry+384) 64 = 0 := by
      rw [←storeO, sorted, store]; exact mark.sorted
    have amount := post.budget
    change Loop.pipeSpent l o.store ≤ Loop.pipeSpent l y.machine.external + _ at amount
    rw [push.spent,fmtLen] at amount
    have finalMark := curO.mark (storeO ▸ post.persistent) (storeO ▸ memory.heap) sortedO
    exact ⟨o.values, o.store, phase, ep, user,
      short, visits, first,
      countBack alive count passed abi post.df frame,
      ⟨memory, visit, reserved⟩,
      Nat.le_trans amount budget, runO, finalMark⟩

end ProvableZdr.Llama2c.Parts.ChatLoop
