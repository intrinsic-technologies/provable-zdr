import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.WriterFacts
import ProvableZdr.Llama2c.ChatLoop.PositionStep

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.ChatLoop Llama2c.Calls Public Output Musl.Fmt
open Parts.Chat
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem firstRoom {l entry H p phase} (h : NativePrompt.FileEntry .newline l entry H p phase)
    (hTrig : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (hFlush : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (hTarget : field p.mem stdout 72 64 = Img.link "__stdout_write") :
    ∃ sp epoch, let a : FirstProbe.Context := ⟨p,l,sp,epoch⟩
      FirstPutchar.Room a ∧
      (∀ c v inner, Putchar.Tail p c → Overflow.Live c v → Overflow.WriterChild c v (Overflow.setup c) inner →
        ChatPersistent l entry inner.mem ∧ PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem }) ∧
      ∀ o rs, FirstPutchar.spec.post a o rs → NativePrompt.FileReturn .newline l entry H p phase o rs := by
  have pP := h.alive
  have stdioP := h.stdio
  have inputP := h.input
  have taskP := h.current
  have hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := h.rsp
  have hPFs := h.fs
  have hCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax := h.credit
  obtain ⟨epoch, hTimP⟩ := pP.timers
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, bv_sub_sub_ps]; exact pP.window.at_ (by decide : 3360 ≤ 32712)
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pP.window.at_ (by decide : 3352 ≤ 32712)
  obtain ⟨sp, hSpP, _⟩ := pP.sys.space
  let ctx : FirstProbe.Context := ⟨p, l, sp, epoch⟩
  have hInnerPack (c : Call) (tail : Putchar.Tail p c) (v0 : Regs) (inner : Call)
      (live : Overflow.Live c v0) (child : Overflow.WriterChild c v0 (Overflow.setup c) inner) :
      let hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
        unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
      ChatPersistent l entry inner.mem ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
      ChatInputAt l { l.initial with external := inner.mem } phase ∧
      CallsTaskEntry inner.mem l.tid ∧
      Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem ∧
      word inner.args 53 = 0x418078 ∧
      inner.mem.currentSpace? = some sp ∧
      inner.Returnable ∧
      VisitTimers epoch inner.mem ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) p.mem inner.mem ∧
      inner.mem.currentSpace? = p.mem.currentSpace? ∧
      inner.mem.fileSystem = p.mem.fileSystem ∧
      inner.mem.currentProcess? = p.mem.currentProcess? := by
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, _, _⟩ :=
      overflowSetup pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
      child.memory ▸ KeptBytes.store _ _ Overflow.writePC
    have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
      (by decide) (by decide) (by dsimp only; decide) hChildEq
    have pIn := pS.afterLocalWrites hLinkFr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
    have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
    have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } = { l.initial with external := inner.mem } := rfl
    have stdioIn := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have inputIn := hKsI ▸ Prompt.inputAfterStack (s := { l.initial with external := Overflow.setup c }) inputS stdioS.staticIn hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have hEnt := overflowEntry pP stdioP hPRsp h.ret tail
    have hWr4 := (Overflow.setupFrame c).writable (hEnt.room.write 4 (by decide))
    have hRetEq : inner.ret = Overflow.writePC := by
      unfold Call.ret; rw [child.memory, child.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ hWr4
    have hSpI : inner.mem.currentSpace? = p.mem.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; rfl
    have hFsI : inner.mem.fileSystem = p.mem.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]
    have hSbkLink : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) (Overflow.setup c) inner.mem :=
      StdoutBytesKept.of_bytes pS hLinkFr.bytes (fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        have hCN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hChildEq]; exact pS.window.at_ (by decide : 3392 ≤ 32712)
        exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    exact ⟨pIn, stdioIn, inputIn, taskEntry_of_kept_ps hLinkFr taskS,
      (pipeSpent_eq_of_highWrites_ps pS.window.injective hLinkFr hLinkHi).trans spentS,
      (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs,
      hSpI.trans hSpP,
      ⟨by rw [child.stack]; exact hLinkFr.readable ((Overflow.setupFrame c).readable (hEnt.room.read 4)),
        by rw [hRetEq]; decide⟩,
      (hTimP.afterWrites (tail.memory ▸ Overflow.setupFrame c)).afterWrites hLinkFr,
      sbkS.trans hSbkLink, hSpI, hFsI,
      (currentProcess_of_kept_pw hLinkFr).trans ((currentProcess_of_kept_pw (tail.memory ▸ Overflow.setupFrame c)))⟩
  refine ⟨sp, epoch, ⟨⟨pP.stdoutAccess stdioP.staticOut, stdioP.staticOut, hTrig⟩, hTimP, fun c tail => ?_⟩, ?_, ?_⟩
  · have hEnt := overflowEntry pP stdioP hPRsp h.ret tail
    obtain ⟨_, _, _, _, _, _, h72S, _, _, _⟩ := overflowSetup pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_ps, bv_sub_add_lp _ 3376 7 (by decide)]
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
      rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      send := hFlush c tail
      target := by unfold Overflow.fp; rw [tail.file, h72S]; exact hTarget
      callback := fun v0 inner live child => by
        obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, hInFs, hSpIn, hInRet, hTimIn, _, _, _⟩ :=
          hInnerPack c tail v0 inner live child
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count, hByteEq]; exact pIn.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count]
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          exact PieceSrcAway.of_above pIn (by omega) (by omega) (by have := pIn.top; omega)
        exact firstProbeRoom_withEpoch_ps
          (pIn.firstProbeRoomAway stdioIn taskIn.current hSpIn (child.file.trans tail.file) hInFs
            (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) hInRet hSrcRd hSrcAway
            (by rw [child.count]; decide) (by rw [child.count, hSpentI]; exact hCap)) hTimIn
      saved := fun v0 inner live child probeBefore m0 deep io sub i hi r hr => by
        obtain ⟨pIn, stdioIn, _, _, _, hInFs, _, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pIn.window.at_ (by omega)
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        rcases List.mem_append.mp hr with hSw | hDeep
        · have wf := stdoutWrites_facts_pw pIn (child.file.trans tail.file) (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) r hSw
          apply pIn.window.injective.apart (by omega) wf.2.2
          rcases wf.2.1 with ⟨_, hHiR⟩ | hO
          · exact .inr (by dsimp only; omega)
          · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
        · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (child.file.trans tail.file) hInFs
              (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) io sub
          have hB := writeRequest_footprint_bound_ps pDeep (by decide : 3392 ≤ 3392 + 32) (by decide)
            rspDeep (sub.file.trans (child.file.trans tail.file)) deepFs r hDeep
          exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      byte := fun v0 inner live child probeBefore m0 deep io sub r hr => by
        obtain ⟨pIn, stdioIn, _, _, _, hInFs, _, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        rcases List.mem_append.mp hr with hSw | hDeep
        · have wf := stdoutWrites_facts_pw pIn (child.file.trans tail.file) (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) r hSw
          apply pIn.window.injective.apart (by omega) wf.2.2
          rcases wf.2.1 with ⟨_, hHiR⟩ | hO
          · exact .inr (by dsimp only; omega)
          · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
        · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (child.file.trans tail.file) hInFs
              (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) io sub
          have hB := writeRequest_footprint_bound_ps pDeep (by decide : 3392 ≤ 3392 + 32) (by decide)
            rspDeep (sub.file.trans (child.file.trans tail.file)) deepFs r hDeep
          exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
    }
  · intro c v inner tail live child
    have pack := hInnerPack c tail v inner live child
    exact ⟨pack.1, pack.2.1⟩
  · intro o rs hPost
    have hHist : Public.history.holds rs := FirstPutchar.history hPost
    obtain ⟨hAbi, hDfO, c, v0, inner, mid, _, _, _, kernel, tail, live, child, hFP, _, _, _, hEl, hTimO⟩ := hPost
    obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hInFs, _, _, _, hSbkIn, hSpIn, hFsIn, hProcIn⟩ :=
      hInnerPack c tail v0 inner live child
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
      rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
    have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_ps, bv_sub_add_lp _ 3376 7 (by decide)]
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
      rw [hByteEq]; exact pIn.window.at_ (by decide : 3369 ≤ 32712)
    have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
      rw [child.source, child.count]
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      exact PieceSrcAway.of_above pIn (by omega) (by omega) (by have := pIn.top; omega)
    have hPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
      rcases stdioIn.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((child.file.trans tail.file).symm ▸ stdioIn.staticOut)
      unfold WriteRequest.file at b; rwa [child.file.trans tail.file] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + 1 := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, child.count]; rfl
    have hInScr : ∀ before0 m0, FirstProbe.Probed (ctx.atCall inner) before0 m0 →
        ∀ deep, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m0 deep → WriteRequest.Scratch deep := by
      intro before0 m0 io deep ch2
      obtain ⟨pD, _, _, _, _, rspD, dFs, _, _, _, _, _, _⟩ :=
        firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (child.file.trans tail.file) hInFs
          (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) io ch2
      exact pD.writerScratch dFs (d := 3392 + 32) (by decide) (by decide) rspD
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutFirstProbe_state_away (a := ctx.atCall inner) pIn stdioIn inputIn
        (child.file.trans tail.file) hInFs (d := 3392) (by decide) (by decide)
        (child.stack.trans hChildEq) hSrcAway
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [child.count, hSpentI]; exact hCap) hInScr hFP
    obtain ⟨tMid, spMid, fsMid, procMid⟩ := firstProbe_task_space_fs_ps taskIn hFP
    refine ⟨hAbi, hDfO, hHist, pMid.afterTimers hEl, Loop.stdioAfterTimers stdioMid hEl,
      Guide.windowAfterTimers hEl inputMid, taskEntry_afterTimers_ps hEl tMid, ?_,
      (hSbkIn.trans (sbkMid.mono (by dsimp only [FirstProbe.Context.atCall, ctx]; omega))).trans
        (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x),
      hEl.memory.1.trans (spMid.trans hSpIn), (fs_afterTimers_ps hEl).trans (fsMid.trans hFsIn)⟩
    rw [Guide.spentAfterTimers l hEl]
    dsimp only [FirstProbe.Context.atCall, ctx] at spentMid
    rw [child.count, hSpentI] at spentMid
    exact spentMid
theorem regularRoom {l entry H p phase} (h : NativePrompt.FileEntry .newline l entry H p phase)
    (hTrig : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (hFlush : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (hTarget : field p.mem stdout 72 64 = Img.link "__stdio_write") :
    ∃ sp epoch, let a : Output.FileCall := ⟨⟨p,1,l.ports.sink,sp,l.tid⟩,epoch⟩
      RegularPutchar.Room a ∧
      (∀ c v inner, Putchar.Tail p c → Overflow.Live c v → Overflow.WriterChild c v (Overflow.setup c) inner →
        ChatPersistent l entry inner.mem ∧ PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem }) ∧
      ∀ o rs, RegularPutchar.spec.post a o rs → NativePrompt.FileReturn .newline l entry H p phase o rs := by
  have pP := h.alive
  have stdioP := h.stdio
  have inputP := h.input
  have taskP := h.current
  have hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := h.rsp
  have hPFs := h.fs
  have hCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax := h.credit
  obtain ⟨epoch, hTimP⟩ := pP.timers
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, bv_sub_sub_ps]; exact pP.window.at_ (by decide : 3360 ≤ 32712)
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pP.window.at_ (by decide : 3352 ≤ 32712)
  obtain ⟨sp, hSpP, _⟩ := pP.sys.space
  let fc : Output.FileCall := ⟨⟨p, 1, l.ports.sink, sp, l.tid⟩, epoch⟩
  have hInnerPack (c : Call) (tail : Putchar.Tail p c) (v0 : Regs) (inner : Call)
      (live : Overflow.Live c v0) (child : Overflow.WriterChild c v0 (Overflow.setup c) inner) :
      ChatPersistent l entry inner.mem ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
      ChatInputAt l { l.initial with external := inner.mem } phase ∧
      CallsTaskEntry inner.mem l.tid ∧
      Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem ∧
      word inner.args 53 = 0x418078 ∧
      inner.mem.currentSpace? = some sp ∧
      inner.ret.toNat < Memory.userLimit ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) p.mem inner.mem ∧
      inner.mem.currentSpace? = p.mem.currentSpace? ∧
      inner.mem.fileSystem = p.mem.fileSystem ∧
      inner.mem.currentProcess? = p.mem.currentProcess? := by
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, _, _⟩ :=
      overflowSetup pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
      child.memory ▸ KeptBytes.store _ _ Overflow.writePC
    have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
      (by decide) (by decide) (by dsimp only; decide) hChildEq
    have pIn := pS.afterLocalWrites hLinkFr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
    have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
    have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } = { l.initial with external := inner.mem } := rfl
    have stdioIn := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have inputIn := hKsI ▸ Prompt.inputAfterStack (s := { l.initial with external := Overflow.setup c }) inputS stdioS.staticIn hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have hEnt := overflowEntry pP stdioP hPRsp h.ret tail
    have hWr4 := (Overflow.setupFrame c).writable (hEnt.room.write 4 (by decide))
    have hRetEq : inner.ret = Overflow.writePC := by
      unfold Call.ret; rw [child.memory, child.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ hWr4
    have hSpI : inner.mem.currentSpace? = p.mem.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; rfl
    have hFsI : inner.mem.fileSystem = p.mem.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]
    have hSbkLink : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) (Overflow.setup c) inner.mem :=
      StdoutBytesKept.of_bytes pS hLinkFr.bytes (fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        have hCN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hChildEq]; exact pS.window.at_ (by decide : 3392 ≤ 32712)
        exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    exact ⟨pIn, stdioIn, inputIn, taskEntry_of_kept_ps hLinkFr taskS,
      (pipeSpent_eq_of_highWrites_ps pS.window.injective hLinkFr hLinkHi).trans spentS,
      (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs,
      hSpI.trans hSpP, by rw [hRetEq]; decide, sbkS.trans hSbkLink, hSpI, hFsI,
      (currentProcess_of_kept_pw hLinkFr).trans ((currentProcess_of_kept_pw (tail.memory ▸ Overflow.setupFrame c)))⟩
  refine ⟨sp, epoch, ⟨⟨pP.stdoutAccess stdioP.staticOut, stdioP.staticOut, hTrig⟩, hTimP, fun c tail => ?_⟩, ?_, ?_⟩
  · have hEnt := overflowEntry pP stdioP hPRsp h.ret tail
    obtain ⟨_, _, _, _, _, _, h72S, _, _, _⟩ := overflowSetup pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_ps, bv_sub_add_lp _ 3376 7 (by decide)]
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
      rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      send := hFlush c tail
      target := by unfold Overflow.fp; rw [tail.file, h72S]; exact hTarget
      callback := fun v0 inner live child => by
        obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, hInFs, hSpIn, hInRet, _, _, _⟩ :=
          hInnerPack c tail v0 inner live child
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count, hByteEq]; exact pIn.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count]
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          exact PieceSrcAway.of_above pIn (by omega) (by omega) (by have := pIn.top; omega)
        exact pIn.writerEntryAway stdioIn taskIn.current hSpIn (child.file.trans tail.file) hInFs
          (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) hInRet hSrcRd hSrcAway
          (by rw [child.count]; decide) (by rw [child.count, hSpentI]; exact hCap)
      saved := fun v0 inner live child i hi r hr => by
        obtain ⟨pIn, _, _, _, _, hInFs, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pIn.window.at_ (by omega)
        have hB := writeRequest_footprint_bound_ps pIn (Nat.le_refl 3392) (by decide)
          (child.stack.trans hChildEq) (child.file.trans tail.file) hInFs r hr
        exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      byte := fun v0 inner live child r hr => by
        obtain ⟨pIn, _, _, _, _, hInFs, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hB := writeRequest_footprint_bound_ps pIn (Nat.le_refl 3392) (by decide)
          (child.stack.trans hChildEq) (child.file.trans tail.file) hInFs r hr
        exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
    }
  · intro c v inner tail live child
    have pack := hInnerPack c tail v inner live child
    exact ⟨pack.1, pack.2.1⟩
  · intro o rs hPost
    obtain ⟨hAbi, hDfO, c, v0, inner, mid, _, _, _, kernel, tail, live, child, hPW, _, _, _, hEl, hTimO⟩ := hPost
    have hPW' : PipeWrite.pipeWriteSpec.post ⟨inner, 1, l.ports.sink, sp, l.tid⟩ mid rs := hPW
    have hHist : Public.history.holds rs := Output.writerHistory hPW'
    obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hInFs, _, _, hSbkIn, hSpIn, hFsIn, hProcIn⟩ :=
      hInnerPack c tail v0 inner live child
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
      rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
    have hPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
      rcases stdioIn.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((child.file.trans tail.file).symm ▸ stdioIn.staticOut)
      unfold WriteRequest.file at b; rwa [child.file.trans tail.file] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + 1 := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, child.count]; rfl
    have hScr := pIn.writerScratch hInFs (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutPipeWrite_state pIn stdioIn inputIn (child.file.trans tail.file) hInFs
        (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
        (by omega) (by omega) (by unfold WriteRequest.count; rw [child.count, hSpentI]; exact hCap) hScr hPW'
    obtain ⟨tMid, spMid, fsMid, procMid⟩ := pipeWrite_task_space_fs_ps taskIn hPW'
    refine ⟨hAbi, hDfO, hHist, pMid.afterTimers hEl, Loop.stdioAfterTimers stdioMid hEl,
      Guide.windowAfterTimers hEl inputMid, taskEntry_afterTimers_ps hEl tMid, ?_,
      (hSbkIn.trans (sbkMid.mono (by omega))).trans
        (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x),
      hEl.memory.1.trans (spMid.trans hSpIn), (fs_afterTimers_ps hEl).trans (fsMid.trans hFsIn)⟩
    rw [Guide.spentAfterTimers l hEl]
    unfold WriteRequest.count at spentMid
    rw [child.count, hSpentI] at spentMid
    exact spentMid

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
