import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.WriterFacts
import ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall.Empty
namespace ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.ChatLoop Llama2c.Calls Public Output Musl.Fmt
open Parts.Chat NewlineCall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
private theorem flushPushed_facts_ps {l entry H call phase}
    (pC : ChatPersistent l entry call.mem)
    (stdioC : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := call.mem })
    (inputC : ChatInputAt l { l.initial with external := call.mem } phase)
    (taskC : CallsTaskEntry call.mem l.tid)
    (hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hEntry : Fflush.Entry call) :
    ∀ {v0 inner}, Fflush.Registers call v0 → Fflush.WriterChild call v0 (Fflush.pushed call) inner →
      ChatPersistent l entry inner.mem ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
      ChatInputAt l { l.initial with external := inner.mem } phase ∧
      CallsTaskEntry inner.mem l.tid ∧
      Loop.pipeSpent l inner.mem = Loop.pipeSpent l call.mem ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) call.mem inner.mem ∧
      inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3392 ∧
      inner.Returnable ∧
      inner.mem.currentSpace? = call.mem.currentSpace? ∧
      inner.mem.fileSystem = call.mem.fileSystem ∧
      KeptBytes call.mem inner.mem (StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)]) ∧
      inner.mem.currentProcess? = call.mem.currentProcess? := by
  intro v0 inner _ child
  have hLow := pC.window.low; have hHi := pC.window.high; have hSb := pC.layout.stackBase
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pC.window.at_ (by decide : 3352 ≤ 32712)
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, NewlineCall.bv_sub_sub_ps]; exact pC.window.at_ (by decide : 3360 ≤ 32712)
  have hChildEq : Fflush.childSlot call = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
    unfold Fflush.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32
  have hFr : KeptBytes call.mem inner.mem (StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)]) :=
    child.memory ▸ (Fflush.pushFrame call).trans (KeptBytes.store _ _ Fflush.writePC)
  have hW : ∀ r ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
      ChatLocalWrite entry r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit ∧
      ((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry) - 8).toNat) := by
    intro r hr
    rcases List.mem_append.mp hr with hSp | hCh
    · unfold Fflush.spills StackWords.ranges at hSp
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
      obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
      have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
      have hEqI : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
        unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val)
      have bf := pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val)
        (by omega) (by omega) (by dsimp only; omega) hEqI
      have hN : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
        rw [hEqI]; exact pC.window.at_ (by omega)
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega⟩
    · obtain rfl := List.mem_singleton.mp hCh
      have bf := pC.belowChatSp_facts (w := (Fflush.childSlot call, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have hN : (Fflush.childSlot call).toNat = (mainBase entry + 968).toNat - 3392 := by
        rw [hChildEq]; exact pC.window.at_ (by decide : 3392 ≤ 32712)
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega⟩
  have hHigh : ∀ r ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => ⟨(hW r hr).2.2.2.1, (hW r hr).2.2.2.2.1⟩
  have pIn := pC.afterLocalWrites hFr (fun r hr => (hW r hr).1) (fun r hr => (hW r hr).2.1) (fun r hr => (hW r hr).2.2.1)
  have hKs : { ({ l.initial with external := call.mem }) with external := inner.mem } = { l.initial with external := inner.mem } := rfl
  have stdioIn := hKs ▸ Prompt.stackWindow (s := { l.initial with external := call.mem }) stdioC hFr
    (pC.stackApart hHigh)
    (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hHigh r hr))
  have inputIn := hKs ▸ Prompt.inputAfterStack (s := { l.initial with external := call.mem }) inputC stdioC.staticIn hFr
    (pC.stackApart hHigh)
    (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hHigh r hr))
  have hWr4 := (Fflush.pushFrame call).writable (hEntry.room.write 4 (by decide))
  have hRetEq : inner.ret = Fflush.writePC := by
    unfold Call.ret; rw [child.memory, child.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ hWr4
  obtain ⟨_, eq⟩ := hFr.eq
  exact ⟨pIn, stdioIn, inputIn, taskEntry_of_kept_ps hFr taskC,
    pipeSpent_eq_of_highWrites_ps pC.window.injective hFr hHigh,
    StdoutBytesKept.of_bytes pC hFr.bytes (fun r hr => .inl (hW r hr).2.2.2.2.2) (by omega),
    child.stack.trans hChildEq,
    ⟨by rw [child.stack]; exact hFr.readable (hEntry.room.read 4), by rw [hRetEq]; decide⟩,
    by rw [eq]; rfl, by rw [eq], hFr, currentProcess_of_kept_pw hFr⟩

theorem firstRoom {l entry H call phase} (h : NativePrompt.FileEntry .flush l entry H call phase)
    (hDrained : ¬ Fflush.drained call.mem (Fflush.fp call))
    (target : field call.mem (Fflush.fp call) 72 64 = Img.link "__stdout_write") :
    ∃ sp epoch, let a : FirstProbe.Context := ⟨call,l,sp,epoch⟩
      FirstFlush.Room a ∧
      (∀ v inner, Fflush.Registers call v → Fflush.WriterChild call v (Fflush.pushed call) inner →
        ChatPersistent l entry inner.mem ∧ PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem }) ∧
      ∀ o rs, FirstFlush.spec.post a o rs → NativePrompt.FileReturn .flush l entry H call phase o rs := by
  have pC := h.alive
  have stdioC := h.stdio
  have inputC := h.input
  have taskC := h.current
  have hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := h.rsp
  have hFile : Fflush.fp call = stdout := h.arg
  have hCFs := h.fs
  have hCapC : Loop.pipeSpent l call.mem ≤ Spec.Llama2c.outMax := h.credit
  obtain ⟨epoch, hTimC⟩ := pC.timers
  have hFEntry := FlushCall.entry h
  have hLow := pC.window.low
  have hHi := pC.window.high
  have hSb := pC.layout.stackBase
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, NewlineCall.bv_sub_sub_ps]; exact pC.window.at_ (by decide : 3360 ≤ 32712)
  have hConsumed : Fflush.consumed call.mem (Fflush.fp call) := by
    unfold Fflush.consumed; rw [hFile]; exact stdioC.staticOut.noPendingRead (.inl rfl)
  have mkFlushRet {o : CFG.Output Value KernelData Reg.count} {rs epoch'}
      (hAbi : call.Returns o) (hDfO : o.values[22] = call.args[22]) (hHist : Public.history.holds rs)
      (pO : ChatPersistent l entry o.store)
      (stdioO : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store })
      (inputO : ChatInputAt l { l.initial with external := o.store } phase)
      (timO : VisitTimers epoch' o.store) (taskO : CallsTaskEntry o.store l.tid)
      (hSpO : o.store.currentSpace? = call.mem.currentSpace?)
      (hFsO : o.store.fileSystem = call.mem.fileSystem)
      (hProcO : o.store.currentProcess? = call.mem.currentProcess?)
      (hCostO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l call.mem + 0)
      (hSbkO : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) call.mem o.store) :
      NativePrompt.FileReturn .flush l entry H call phase o rs :=
    ⟨hAbi,hDfO,hHist,pO,stdioO,inputO,taskO,hCostO,hSbkO,hSpO,hFsO⟩
  obtain ⟨sp, hSpC, _⟩ := pC.sys.space
  have hPendPos : 0 < Musl.Stdio.pending call.mem stdout := by
    unfold Fflush.drained at hDrained; rw [hFile] at hDrained
    rcases stdioC.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨_, wb2, _, _⟩
    · dsimp only at hb hp0; exact (hDrained (hp0.trans hb.symm)).elim
    · dsimp only at wb2
      rcases Nat.eq_or_lt_of_le wb2 with hEq | hLt
      · exact (hDrained (BitVec.eq_of_toNat_eq hEq.symm)).elim
      · unfold Musl.Stdio.pending; omega
  have hPendLe : Musl.Stdio.pending call.mem stdout ≤ 1024 := by
    rcases stdioC.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
    · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
    · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
  let ctx : FirstProbe.Context := ⟨call, l, sp, epoch⟩
  refine ⟨sp, epoch, ?_, ?_, ?_⟩
  case refine_2 =>
    intro v inner r ch
    have pack := flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
    exact ⟨pack.1,pack.2.1⟩
  · refine {
      entry := hFEntry, ret := h.ret, pending := hDrained, read := hConsumed
      target := target
      timers := hTimC
      callback := fun v0 inner r ch => by
        obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, _, hInRsp, hInRet, hSpIn, _, hFrIn, _⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [ch.source, ch.count]; exact ⟨by decide, fun _ h => by simp at h⟩
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [ch.source, ch.count]
          exact ⟨by decide, .inl (by have : (0 : BitVec 64).toNat = 0 := rfl; omega),
            .inl (by decide), .inl (by decide), .inl (by decide)⟩
        exact firstProbeRoom_withEpoch_ps
          (pIn.firstProbeRoomAway stdioIn taskIn.current (hSpIn.trans hSpC) (ch.file.trans hFile) hInFs
            (d := 3392) (by decide) (by decide) hInRsp hInRet hSrcRd hSrcAway
            (by rw [ch.count]; decide) (by rw [ch.count, hSpentI]; simpa using hCapC))
          (hTimC.afterWrites hFrIn)
      saved := fun v0 inner r ch probeBefore m0 deep io sub i hi rr hrr => by
        obtain ⟨pIn, stdioIn, _, _, _, _, hInRsp, _, _, _, _⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        have hSlotEq : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pIn.window.at_ (by omega)
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        rcases List.mem_append.mp hrr with hSw | hDeep
        · have wf := stdoutWrites_facts_pw pIn (ch.file.trans hFile) (d := 3392) (by decide) (by decide) hInRsp rr hSw
          change Apart inner.mem (StackWords.slot call i) 8 rr.1 rr.2
          apply pIn.window.injective.apart (by omega) wf.2.2
          rcases wf.2.1 with ⟨_, hHiR⟩ | hO
          · exact .inr (by dsimp only; omega)
          · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
        · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (ch.file.trans hFile) hInFs
              (d := 3392) (by decide) (by decide) hInRsp io sub
          have hB := writeRequest_footprint_bound_ps pDeep (by decide : 3392 ≤ 3392 + 32) (by decide)
            rspDeep (sub.file.trans (ch.file.trans hFile)) deepFs rr hDeep
          change Apart inner.mem (StackWords.slot call i) 8 rr.1 rr.2
          exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      cursors := fun v0 inner r ch probeBefore m0 deep io sub off hoff rr hrr => by
        obtain ⟨pIn, stdioIn, _, _, _, _, hInRsp, _, _, _, _⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        rw [hFile]
        rcases List.mem_append.mp hrr with hSw | hDeep
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          have hCurLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hoff with rfl | rfl <;> decide
          unfold StdoutWrite.writes at hSw; rw [ch.file.trans hFile] at hSw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSw
          have hWIn := hInRsp ▸ subWindow_ps pIn.window (k := 3392) (b := 32) (a := 8) (by decide) (by decide)
          have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
            rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
          rcases hSw with rfl | rfl | rfl | rfl
          · exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
          · have a16 : (inner.rsp - 16).toNat = inner.rsp.toNat - 16 := hWIn.at_ (k := 16) (by decide)
            exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
          · exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
          · have a32 : (inner.rsp - 32).toNat = inner.rsp.toNat - 32 := hWIn.at_ (k := 32) (by decide)
            exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
        · obtain ⟨pDeep, _, _, _, hSpDeep, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (ch.file.trans hFile) hInFs
              (d := 3392) (by decide) (by decide) hInRsp io sub
          have hApt := writeRequest_precise_apart_readCursors_ps pDeep (d0 := 3392 + 32) (by decide)
            rspDeep (sub.file.trans (ch.file.trans hFile)) deepFs hoff rr hDeep
          exact Apart.of_space' (by dsimp only [FirstProbe.Context.atCall, ctx] at hSpDeep; simp [Memory.space, hSpDeep.symm]) hApt
    }
  · intro o rs hPost
    have hHist : Public.history.holds rs := FirstFlush.history hPost
    obtain ⟨hAbi, hDfO, v0, inner, mid, native, _, _, _, kernel, r, ch, hFP, _, _, hRes, _, hEl, hTimO⟩ := hPost
    obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hSbkIn, hInRsp, _, hSpIn, hFsIn, hFrIn, hProcIn⟩ :=
      flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
    have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
    have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
      rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
    have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
      rw [ch.source, ch.count]
      exact ⟨by decide, .inl (by have : (0 : BitVec 64).toNat = 0 := rfl; omega), .inl (by decide), .inl (by decide), .inl (by decide)⟩
    have hPendIn : Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending call.mem stdout := by
      have hHigh : ∀ u ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
          0x419000 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ Memory.userLimit := by
        intro u hu
        rcases List.mem_append.mp hu with hSp | hCh
        · unfold Fflush.spills StackWords.ranges at hSp; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
          obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
          have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
          exact (pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val) (by omega) (by omega) (by dsimp only; omega)
            (by unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val))).2.2.2
        · obtain rfl := List.mem_singleton.mp hCh
          exact (pC.belowChatSp_facts (w := (Fflush.childSlot call, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide)
            (by unfold Fflush.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32)).2.2.2
      have hEqO (off : Nat) (h1 : off = 40 ∨ off = 56) : field inner.mem stdout off 64 = field call.mem stdout off 64 := by
        have hLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases h1 with rfl | rfl <;> decide
        exact hFrIn.load (Nat.le_trans hLo (by decide)) fun u hu => pC.apartFromStatic hLo (hHigh u hu)
      unfold Musl.Stdio.pending; rw [hEqO 40 (.inl rfl), hEqO 56 (.inr rfl)]
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((ch.file.trans hFile).symm ▸ stdioIn.staticOut)
      unfold WriteRequest.file at b; rwa [ch.file.trans hFile] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending call.mem stdout := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, hPendIn, ch.count]; simp
    have hInScr : ∀ before0 m0, FirstProbe.Probed (ctx.atCall inner) before0 m0 →
        ∀ deep, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m0 deep → WriteRequest.Scratch deep := by
      intro before0 m0 io deep ch2
      obtain ⟨pD, _, _, _, _, rspD, dFs, _, _, _, _, _, _⟩ :=
        firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (ch.file.trans hFile) hInFs
          (d := 3392) (by decide) (by decide) hInRsp io ch2
      exact pD.writerScratch dFs (d := 3392 + 32) (by decide) (by decide) rspD
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutFirstProbe_state_away (a := ctx.atCall inner) pIn stdioIn inputIn
        (ch.file.trans hFile) hInFs (d := 3392) (by decide) (by decide) hInRsp hSrcAway
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [ch.count, hSpentI]; simpa using hCapC) hInScr hFP
    obtain ⟨tMid, spMid, fsMid, procMid⟩ := firstProbe_task_space_fs_ps taskIn hFP
    have hSpentMidLe : Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l call.mem := by
      dsimp only [FirstProbe.Context.atCall, ctx] at spentMid
      rw [ch.count, hSpentI] at spentMid; simpa using spentMid
    have hSbkMidAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) call.mem mid.store :=
      hSbkIn.trans (sbkMid.mono (by dsimp only [FirstProbe.Context.atCall, ctx]; omega))
    cases hRes with
    | error _ _ hStoreN =>
      exact mkFlushRet hAbi hDfO hHist
        ((hStoreN.symm ▸ pMid).afterTimers hEl) (Loop.stdioAfterTimers (hStoreN.symm ▸ stdioMid) hEl)
        (Guide.windowAfterTimers hEl (hStoreN.symm ▸ inputMid)) hTimO
        (taskEntry_afterTimers_ps hEl (hStoreN.symm ▸ tMid))
        (hEl.memory.1.trans ((hStoreN.symm ▸ spMid).trans hSpIn))
        ((fs_afterTimers_ps hEl).trans ((hStoreN.symm ▸ fsMid).trans hFsIn))
        ((currentProcess_afterTimers_pw hEl).trans ((hStoreN.symm ▸ procMid).trans hProcIn))
        (by rw [Guide.spentAfterTimers l hEl, hStoreN]; exact Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0))
        ((hStoreN.symm ▸ hSbkMidAll).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
    | success _ _ hStoreN _ =>
      obtain ⟨pClr, stdioClr, inputClr, taskClr, spentClr, sbkClr, spClr, fsClr⟩ :=
        afterClearedStdout_ps pMid stdioMid inputMid tMid
      have hNatEq : native.store = Fflush.cleared mid.store stdout := by rw [hStoreN, hFile]
      rw [← hNatEq] at pClr stdioClr inputClr taskClr spentClr sbkClr spClr fsClr
      exact mkFlushRet hAbi hDfO hHist
        (pClr.afterTimers hEl) (Loop.stdioAfterTimers stdioClr hEl)
        (Guide.windowAfterTimers hEl inputClr) hTimO (taskEntry_afterTimers_ps hEl taskClr)
        (hEl.memory.1.trans (spClr.trans (spMid.trans hSpIn)))
        ((fs_afterTimers_ps hEl).trans (fsClr.trans (fsMid.trans hFsIn)))
        ((pClr.afterTimers hEl).processAtEntry.trans pC.processAtEntry.symm)
        (by rw [Guide.spentAfterTimers l hEl]; exact Nat.le_trans spentClr (Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0)))
        ((hSbkMidAll.trans sbkClr).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))

theorem regularRoom {l entry H call phase} (h : NativePrompt.FileEntry .flush l entry H call phase)
    (hDrained : ¬ Fflush.drained call.mem (Fflush.fp call))
    (target : field call.mem (Fflush.fp call) 72 64 = Img.link "__stdio_write") :
    ∃ sp epoch, let a : Output.FileCall := ⟨⟨call,1,l.ports.sink,sp,l.tid⟩,epoch⟩
      RegularFlush.Room a ∧
      (∀ v inner, Fflush.Registers call v → Fflush.WriterChild call v (Fflush.pushed call) inner →
        ChatPersistent l entry inner.mem ∧ PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem }) ∧
      ∀ o rs, RegularFlush.spec.post a o rs → NativePrompt.FileReturn .flush l entry H call phase o rs := by
  have pC := h.alive
  have stdioC := h.stdio
  have inputC := h.input
  have taskC := h.current
  have hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := h.rsp
  have hFile : Fflush.fp call = stdout := h.arg
  have hCFs := h.fs
  have hCapC : Loop.pipeSpent l call.mem ≤ Spec.Llama2c.outMax := h.credit
  obtain ⟨epoch, hTimC⟩ := pC.timers
  have hFEntry := FlushCall.entry h
  have hLow := pC.window.low
  have hHi := pC.window.high
  have hSb := pC.layout.stackBase
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, NewlineCall.bv_sub_sub_ps]; exact pC.window.at_ (by decide : 3360 ≤ 32712)
  have hConsumed : Fflush.consumed call.mem (Fflush.fp call) := by
    unfold Fflush.consumed; rw [hFile]; exact stdioC.staticOut.noPendingRead (.inl rfl)
  have mkFlushRet {o : CFG.Output Value KernelData Reg.count} {rs epoch'}
      (hAbi : call.Returns o) (hDfO : o.values[22] = call.args[22]) (hHist : Public.history.holds rs)
      (pO : ChatPersistent l entry o.store)
      (stdioO : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store })
      (inputO : ChatInputAt l { l.initial with external := o.store } phase)
      (timO : VisitTimers epoch' o.store) (taskO : CallsTaskEntry o.store l.tid)
      (hSpO : o.store.currentSpace? = call.mem.currentSpace?)
      (hFsO : o.store.fileSystem = call.mem.fileSystem)
      (hProcO : o.store.currentProcess? = call.mem.currentProcess?)
      (hCostO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l call.mem + 0)
      (hSbkO : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) call.mem o.store) :
      NativePrompt.FileReturn .flush l entry H call phase o rs :=
    ⟨hAbi,hDfO,hHist,pO,stdioO,inputO,taskO,hCostO,hSbkO,hSpO,hFsO⟩
  obtain ⟨sp, hSpC, _⟩ := pC.sys.space
  have hPendPos : 0 < Musl.Stdio.pending call.mem stdout := by
    unfold Fflush.drained at hDrained; rw [hFile] at hDrained
    rcases stdioC.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨_, wb2, _, _⟩
    · dsimp only at hb hp0; exact (hDrained (hp0.trans hb.symm)).elim
    · dsimp only at wb2
      rcases Nat.eq_or_lt_of_le wb2 with hEq | hLt
      · exact (hDrained (BitVec.eq_of_toNat_eq hEq.symm)).elim
      · unfold Musl.Stdio.pending; omega
  have hPendLe : Musl.Stdio.pending call.mem stdout ≤ 1024 := by
    rcases stdioC.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
    · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
    · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
  let fc : Output.FileCall := ⟨⟨call, 1, l.ports.sink, sp, l.tid⟩, epoch⟩
  refine ⟨sp, epoch, ?_, ?_, ?_⟩
  case refine_2 =>
    intro v inner r ch
    have pack := flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
    exact ⟨pack.1,pack.2.1⟩
  · refine {
      entry := hFEntry, ret := h.ret, pending := hDrained, read := hConsumed
      target := target
      timers := hTimC
      callback := fun v0 inner r ch => by
        obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, _, hInRsp, hInRet, hSpIn, _, _⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [ch.source, ch.count]; exact ⟨by decide, fun _ h => by simp at h⟩
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [ch.source, ch.count]
          exact ⟨by decide, .inl (by have : (0 : BitVec 64).toNat = 0 := rfl; omega),
            .inl (by decide), .inl (by decide), .inl (by decide)⟩
        exact pIn.writerEntryAway stdioIn taskIn.current (hSpIn.trans hSpC) (ch.file.trans hFile) hInFs
          (d := 3392) (by decide) (by decide) hInRsp hInRet.2 hSrcRd hSrcAway
          (by rw [ch.count]; decide) (by rw [ch.count, hSpentI]; simpa using hCapC)
      saved := fun v0 inner r ch i hi rr hrr => by
        obtain ⟨pIn, _, _, _, _, _, hInRsp, _, _, _, _⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        have hSlotEq : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pIn.window.at_ (by omega)
        have hB := writeRequest_footprint_bound_ps pIn (Nat.le_refl 3392) (by decide)
          hInRsp (ch.file.trans hFile) hInFs rr hrr
        change Apart inner.mem (StackWords.slot call i) 8 rr.1 rr.2
        exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      cursors := fun v0 inner r ch off hoff rr hrr => by
        obtain ⟨pIn, _, _, _, _, _, hInRsp, _, _, _, _⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        rw [hFile]
        exact writeRequest_precise_apart_readCursors_ps pIn (d0 := 3392) (by decide)
          hInRsp (ch.file.trans hFile) hInFs hoff rr hrr
    }
  · intro o rs hPost
    obtain ⟨hAbi, hDfO, v0, inner, mid, native, _, _, _, kernel, r, ch, hPW, _, _, hRes, _, hEl, hTimO⟩ := hPost
    have hPW' : PipeWrite.pipeWriteSpec.post ⟨inner, 1, l.ports.sink, sp, l.tid⟩ mid rs := hPW
    have hHist : Public.history.holds rs := Output.writerHistory hPW'
    obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hSbkIn, hInRsp, _, hSpIn, hFsIn, hFrIn, hProcIn⟩ :=
      flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
    have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
    have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
      rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
    have hPendIn : Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending call.mem stdout := by
      have hHigh : ∀ u ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
          0x419000 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ Memory.userLimit := by
        intro u hu
        rcases List.mem_append.mp hu with hSp | hCh
        · unfold Fflush.spills StackWords.ranges at hSp; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
          obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
          have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
          exact (pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val) (by omega) (by omega) (by dsimp only; omega)
            (by unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val))).2.2.2
        · obtain rfl := List.mem_singleton.mp hCh
          exact (pC.belowChatSp_facts (w := (Fflush.childSlot call, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide)
            (by unfold Fflush.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32)).2.2.2
      have hEqO (off : Nat) (h1 : off = 40 ∨ off = 56) : field inner.mem stdout off 64 = field call.mem stdout off 64 := by
        have hLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases h1 with rfl | rfl <;> decide
        exact hFrIn.load (Nat.le_trans hLo (by decide)) fun u hu => pC.apartFromStatic hLo (hHigh u hu)
      unfold Musl.Stdio.pending; rw [hEqO 40 (.inl rfl), hEqO 56 (.inr rfl)]
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((ch.file.trans hFile).symm ▸ stdioIn.staticOut)
      unfold WriteRequest.file at b; rwa [ch.file.trans hFile] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending call.mem stdout := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, hPendIn, ch.count]; simp
    have hScr := pIn.writerScratch hInFs (d := 3392) (by decide) (by decide) hInRsp
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutPipeWrite_state pIn stdioIn inputIn (ch.file.trans hFile) hInFs
        (d := 3392) (by decide) (by decide) hInRsp
        (by rw [hByteCnt]; omega) (by rw [hByteCnt]; omega)
        (by unfold WriteRequest.count; rw [ch.count, hSpentI]; simpa using hCapC) hScr hPW'
    obtain ⟨tMid, spMid, fsMid, procMid⟩ := pipeWrite_task_space_fs_ps taskIn hPW'
    have hSpentMidLe : Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l call.mem := by
      unfold WriteRequest.count at spentMid; rw [ch.count, hSpentI] at spentMid; simpa using spentMid
    have hSbkMidAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) call.mem mid.store :=
      hSbkIn.trans (sbkMid.mono (by omega))
    cases hRes with
    | error _ _ hStoreN =>
      exact mkFlushRet hAbi hDfO hHist
        ((hStoreN.symm ▸ pMid).afterTimers hEl) (Loop.stdioAfterTimers (hStoreN.symm ▸ stdioMid) hEl)
        (Guide.windowAfterTimers hEl (hStoreN.symm ▸ inputMid)) hTimO
        (taskEntry_afterTimers_ps hEl (hStoreN.symm ▸ tMid))
        (hEl.memory.1.trans ((hStoreN.symm ▸ spMid).trans hSpIn))
        ((fs_afterTimers_ps hEl).trans ((hStoreN.symm ▸ fsMid).trans hFsIn))
        ((currentProcess_afterTimers_pw hEl).trans ((hStoreN.symm ▸ procMid).trans hProcIn))
        (by rw [Guide.spentAfterTimers l hEl, hStoreN]; exact Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0))
        ((hStoreN.symm ▸ hSbkMidAll).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
    | success _ _ hStoreN _ =>
      obtain ⟨pClr, stdioClr, inputClr, taskClr, spentClr, sbkClr, spClr, fsClr⟩ :=
        afterClearedStdout_ps pMid stdioMid inputMid tMid
      have hNatEq : native.store = Fflush.cleared mid.store stdout := by rw [hStoreN, hFile]
      rw [← hNatEq] at pClr stdioClr inputClr taskClr spentClr sbkClr spClr fsClr
      exact mkFlushRet hAbi hDfO hHist
        (pClr.afterTimers hEl) (Loop.stdioAfterTimers stdioClr hEl)
        (Guide.windowAfterTimers hEl inputClr) hTimO (taskEntry_afterTimers_ps hEl taskClr)
        (hEl.memory.1.trans (spClr.trans (spMid.trans hSpIn)))
        ((fs_afterTimers_ps hEl).trans (fsClr.trans (fsMid.trans hFsIn)))
        ((pClr.afterTimers hEl).processAtEntry.trans pC.processAtEntry.symm)
        (by rw [Guide.spentAfterTimers l hEl]; exact Nat.le_trans spentClr (Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0)))
        ((hSbkMidAll.trans sbkClr).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))

end ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
