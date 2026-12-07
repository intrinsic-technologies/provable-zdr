import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers

namespace ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Musl.Stdio Llama2c.BuildTokenizer.Encode

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

private theorem bv_sub_sub_lit (x : BitVec 64) (a : Nat) (b : BitVec 64) :
    (x - BitVec.ofNat 64 a) - b = x - BitVec.ofNat 64 (a + b.toNat) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat]; bv_omega

private theorem bv_sub_add_lit (x : BitVec 64) (a : Nat) (b : BitVec 64) (h : b.toNat ≤ a) :
    (x - BitVec.ofNat 64 a) + b = x - BitVec.ofNat 64 (a - b.toNat) := by
  have hEq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b.toNat) + b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.mod_add_mod, Nat.sub_add_cancel h]
  rw [hEq]; bv_omega

private theorem memLoad8_of_memLoad32_zero (m : KernelData) (p : BitVec 64)
    (h : memLoad m p 32 = 0) : memLoad m p 8 = 0 := by
  have hB : memByte m p = 0 := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    have hR4 : List.range (32 / 8) = [0, 1, 2, 3] := rfl
    unfold memLoad at h0; rw [hR4] at h0
    simp only [List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, Nat.mul_zero, BitVec.add_zero] at h0
    have hZ32 : BitVec.getLsbD (0 : BitVec 32) i = false := BitVec.getLsbD_zero
    rw [hZ32] at h0
    simp only [Bool.false_or, Nat.sub_zero, show ¬ (i < 0) by omega,
      show i < 32 by omega, decide_false, decide_true, Bool.not_false,
      Bool.true_and, Bool.or_eq_false_iff] at h0
    change (memByte m p).toNat.testBit i = (0#8).getLsbD i
    rw [BitVec.getLsbD_zero]
    exact h0.1.1.1
  have hR1 : List.range (8 / 8) = [0] := rfl
  unfold memLoad; rw [hR1]
  simp [List.foldl_cons, List.foldl_nil, BitVec.add_zero, hB]

private theorem bv_add_lit_eq_sub968 (x : BitVec 64) (a b : Nat) (h : a + b = 968) :
    x + OfNat.ofNat a = (x + 968) - BitVec.ofNat 64 b := by
  change x + BitVec.ofNat 64 a = (x + BitVec.ofNat 64 968) - BitVec.ofNat 64 b
  have hEq : BitVec.ofNat 64 968 = BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, h]
  rw [hEq]; bv_omega

private theorem caller_rsp_eq_sp_2376 (c : Call) :
    c.rsp = Alloc.sp c + BitVec.ofNat 64 2376 := by
  unfold Alloc.sp Alloc.bottom; bv_omega

private theorem tokOwned_of_extras {l entry m H need tokens}
    (ex : ChatEncodeExtras l entry m H need)
    (hTokSlot : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = tokens) :
    tokens ≠ 0 → (tokens, 4608) ∈ H.allocs := fun hnz => by
  obtain ⟨_, _, _, _, _, _, _, _, _, htTok⟩ := ex.mainHeap.tokenizer
  exact (hTokSlot ▸ htTok.1).resolve_left hnz


structure Prepared (l : Launch) (entry : KernelState) (outer : Call) (tokens : BitVec 64)
    (bytes user : List UInt8) (J : HeapState) (phase : ChatInputPhase) (need : Nat)
    (w : Regs) (k : KernelData) : Prop where
  saved : EncodeFrameSaved entry outer tokens bytes user k
  sp : word w 4 = (mainBase entry + 968) - 3448
  text : word w 3 = Alloc.sp (chatCaller entry) + 1168
  array : word w 5 = tokens
  obj : word w 13 = mainBase entry + 368
  count : word w 14 = Alloc.sp (chatCaller entry) + 92
  bos : (word w 15).setWidth 8 = 1
  controls : savedControls w = savedControls (chatCaller entry).args
  df : w[22].get 1 = 0
  di : word w 7 = mainBase entry + 368
  slot : memLoad k (mainBase entry + 384) 64 = memLoad outer.mem (mainBase entry + 384) 64
  extras : ChatEncodeExtras l entry k J need
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := k}
  input : ChatInputAt l {l.initial with external := k} phase
  task : CallsTaskEntry k l.tid
  spent : Loop.pipeSpent l k = Loop.pipeSpent l outer.mem
  persistent : ChatPersistent l entry k

theorem prepare {l entry H need pipePhase tokens s pos rem a vCaller cArgs mBefore cMem bytes user v w}
    (ready : Ready ⟨l, (chatActivationAt l a H).loop tokens, ⟨cArgs,cMem⟩, s, vCaller,
      mBefore, bytes, pos, Public.history, (chatActivationAt l a H).persistent, rem⟩)
    (entryEq : entry = atPrefix l a)
    (caller : EncodeCaller l entry tokens vCaller mBefore ⟨cArgs,cMem⟩ bytes)
    (hUserFit : user.length < 512) (hUserStr : CString cMem (Alloc.sp (chatCaller entry) + 656) user)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (p : ChatPersistent l entry cMem) {J}
    (ex : ChatEncodeExtras l entry cMem J need)
    (stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := cMem})
    (input : ChatInputAt l {l.initial with external := cMem} pipePhase)
    (hV4 : v[4] = ⟨64, (word cArgs 4)-88⟩)
    (hKeptV : RegistersKeptBut [4,19] cArgs v)
    (hIn : Inputs v w) :
    Prepared l entry ⟨cArgs,cMem⟩ tokens bytes user J pipePhase need w (setupMem ⟨cArgs,cMem⟩) := by
  let outer : Call := ⟨cArgs,cMem⟩
  have handoff := ready.entry.passed
  change Prompt.Encode.Handoff s vCaller mBefore cArgs cMem bytes at handoff
  have hStack : word vCaller 4 = Alloc.sp (chatCaller entry) := entryEq.symm ▸ ready.entry.stack
  have hControls : savedControls vCaller = savedControls (chatCaller entry).args := entryEq.symm ▸ ready.entry.controls
  have hArrBefore : memLoad mBefore (word vCaller 4 + 8) 64 = tokens := ready.entry.array
  have ⟨hDf,hTokBefore,hSaves,hArrSlot,hPrevUser,hTrSlot,hTokSlot,hSteps,hBytes,_,task⟩ := caller
  have hLow := p.window.low; have hHi := p.window.high
  have hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    change word cArgs 4 = _
    rw [handoff.rsp, hStack, chatCaller_sp_eq, bv_sub_sub_lit]; rfl
  have hOuterCtrl : savedControls outer.args = savedControls (chatCaller entry).args :=
    handoff.controls.trans hControls
  have hOuterDf : outer.args[22].get 1 = 0 := by change cArgs[22].get 1 = 0; rw [handoff.df]; exact hDf
  have hStackRoom : StackWords.Room 10 outer := ready.stack
  have hEosWr : Writable Img.image.code cMem (outer.rsp - 76) 4 := ready.eos
  have hTextEq : word outer.args 6 = Alloc.sp (chatCaller entry) + 1168 :=
    handoff.text.trans (congrArg (· + 1168) hStack)
  let mS := setupMem outer
  have hFrS := setupFrame outer
  have hSetupBand : ∀ w ∈ StackWords.ranges outer (Llama2c.BuildTokenizer.Build.savedWords outer) ++ [(outer.rsp - 76, 4)],
      (mainBase entry + 968).toNat - 3436 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3360 := by
    intro w hw
    simp only [StackWords.ranges, Llama2c.BuildTokenizer.Build.savedWords, StackWords.slot, List.map,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (dsimp only; rw [hOuterRsp, bv_sub_sub_enc, p.window.at_ (by decide)]; simp only [Nat.reduceAdd]; exact ⟨by omega, by omega⟩)
      | (dsimp only; rw [hOuterRsp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; rw [p.window.at_ (by decide)]; exact ⟨by omega, by omega⟩)
  have hSetupPure : ∀ w ∈ StackWords.ranges outer (Llama2c.BuildTokenizer.Build.savedWords outer) ++ [(outer.rsp - 76, 4)],
      EncodePureWrite entry tokens 0 w := fun w hw => .inl (by have := hSetupBand w hw; exact ⟨by omega, by omega⟩)
  obtain ⟨pS, stdioS, inputS, hSpentS, taskS, exS⟩ :=
    encodeAfterPureWrites (scratch := 0) p ex stdio input task hArrSlot (tokOwned_of_extras ex hArrSlot)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) hFrS hSetupPure
  have hLoadAbove {a : Ptr} {bits : Nat}
      (hLoA : (mainBase entry + 968).toNat - 3360 ≤ a.toNat)
      (hHiA : a.toNat + bits / 8 ≤ (mainBase entry + 968).toNat + 56) :
      memLoad mS a bits = memLoad cMem a bits := by
    apply hFrS.load_disj p.window.injective (by omega)
    intro w hw; have hB := hSetupBand w hw
    exact ⟨by omega, .inr (by dsimp only; omega)⟩
  have hSpLoadS {off bits : Nat} (hFit : off + bits / 8 ≤ 2384) :
      memLoad mS (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad cMem (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    have hNat : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3352 - off) := by
      rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 off (by omega)]; exact p.window.at_ (by omega)
    exact hLoadAbove (by omega) (by omega)
  have hEosS : memLoad mS ((mainBase entry + 968) - BitVec.ofNat 64 3436) 8 = 0 := by
    have hEq : (mainBase entry + 968) - BitVec.ofNat 64 3436 = outer.rsp - 76 := by
      rw [hOuterRsp, bv_sub_sub_lit]; rfl
    have h32 : memLoad mS (outer.rsp - 76) 32 = 0 := by
      unfold mS setupMem
      have h0 : (word outer.args 1).setWidth 32 = 0 := by
        change (word cArgs 1).setWidth 32 = 0; rw [handoff.eos]; rfl
      rw [h0]
      exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _
        ((StackWords.save_kept outer (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem).writable hEosWr)
    rw [hEq]
    exact memLoad8_of_memLoad32_zero mS (outer.rsp - 76) h32
  have hSaveWord (idx : Fin 11) (reg : Nat) (hReg : reg < Reg.count)
      (hIdxLe6 : idx.val ≤ 6)
      (hVal : StackWords.readSaved idx (Llama2c.BuildTokenizer.Build.savedWords outer) (memLoad outer.mem (StackWords.slot outer idx) 64) =
        word outer.args reg hReg)
      (hOff : StackWords.slot outer idx = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * idx.val)) :
      memLoad mS ((mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * idx.val)) 64 = word outer.args reg hReg := by
    rw [← hOff]
    have hOk : ∀ pair ∈ Llama2c.BuildTokenizer.Build.savedWords outer, pair.1 ≠ 0 := by
      intro pair hp
      unfold Llama2c.BuildTokenizer.Build.savedWords at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    have hBefore : memLoad (StackWords.save outer (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem) (StackWords.slot outer idx) 64 =
        word outer.args reg hReg :=
      (StackWords.save_load outer hStackRoom idx (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem rfl hOk).trans hVal
    have hEosStep : KeptBytes (StackWords.save outer (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem) mS [(outer.rsp - 76, 4)] :=
      KeptBytes.store _ _ _
    have hSlotNat : (StackWords.slot outer idx).toNat = (mainBase entry + 968).toNat - (3360 + 8 * idx.val) := by
      rw [hOff]; exact p.window.at_ (by have := idx.isLt; omega)
    have hEosNat : (outer.rsp - 76).toNat = (mainBase entry + 968).toNat - 3436 := by
      rw [hOuterRsp, bv_sub_sub_lit]; exact p.window.at_ (by decide)
    refine (hEosStep.load_disj (p.window.injective.of_space (StackWords.save_kept ..).space) (by omega) (fun u hu => ?_)).trans hBefore
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩
  have hSavedS : EncodeFrameSaved entry outer tokens bytes user mS := {
    eos := hEosS
    ret := hLoadAbove (by rw [hOuterRsp, p.window.at_ (by decide : 3360 ≤ 32712)]; omega)
      (by rw [hOuterRsp, p.window.at_ (by decide : 3360 ≤ 32712)]; omega)
    bx := hSaveWord 6 3 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    bp := hSaveWord 5 5 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r12 := hSaveWord 4 12 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r13 := hSaveWord 3 13 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r14 := hSaveWord 2 14 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r15 := hSaveWord 1 15 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    steps := (hSpLoadS (off := 44) (bits := 32) (by decide)).trans hSteps
    saves := ⟨fun i => (hSpLoadS (off := 2328 + 8 * i.val) (bits := 64) (by have := i.isLt; omega)).trans (hSaves.bank i),
      by
        have hRspEq : (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 :=
          caller_rsp_eq_sp_2376 (chatCaller entry)
        rw [hRspEq]; exact (hSpLoadS (off := 2376) (bits := 64) (by decide)).trans (hRspEq ▸ hSaves.ret)⟩
    arr := (hSpLoadS (off := 8) (bits := 64) (by decide)).trans hArrSlot
    prevUser := (hSpLoadS (off := 16) (bits := 64) (by decide)).trans hPrevUser
    tr := (hSpLoadS (off := 24) (bits := 64) (by decide)).trans hTrSlot
    tok := (hSpLoadS (off := 32) (bits := 64) (by decide)).trans hTokSlot
    renderedPtr := (hSpLoadS (off := 48) (bits := 64) (by decide)).trans (hStack ▸ handoff.savedDst)
    formatPtr := (hSpLoadS (off := 56) (bits := 64) (by decide)).trans (hStack ▸ handoff.savedFmt)
    userText := by
      refine ⟨hUserStr.1, hFrS.readable hUserStr.2.1, fun i hi => ?_⟩
      have hILt : i < user.length + 1 := by simpa using hi
      have hAddr : Alloc.sp (chatCaller entry) + 656 + BitVec.ofNat 64 i = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (656 + i) := by
        change Alloc.sp (chatCaller entry) + BitVec.ofNat 64 656 + BitVec.ofNat 64 i = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hAddr]; exact (hSpLoadS (off := 656 + i) (bits := 8) (by omega)).trans (by rw [← hAddr]; exact hUserStr.2.2 i hi)
    rendered := by
      have hR := hTextEq ▸ handoff.rendered
      refine ⟨hR.1, hFrS.readable hR.2.1, fun i hi => ?_⟩
      have hILt : i < bytes.length + 1 := by simpa using hi
      have hAddr : Alloc.sp (chatCaller entry) + 1168 + BitVec.ofNat 64 i = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (1168 + i) := by
        change Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1168 + BitVec.ofNat 64 i = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hAddr]; exact (hSpLoadS (off := 1168 + i) (bits := 8) (by have := hBytes.choose_spec.2; omega)).trans
        (by rw [← hAddr]; exact hR.2.2 i hi)
  }
  have hV7 : word v 7 = mainBase entry + 368 :=
    (congrArg (Value.get 64) (hKeptV.get 7 (by decide) (by decide))).trans
      (handoff.tokenizer.trans (hTokBefore.trans hTokObjArg))
  have hV4Eq : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
    change Value.get 64 v[4] = _; rw [hV4]
    change outer.rsp - 88 = _; rw [hOuterRsp, bv_sub_sub_lit]; rfl
  have hIdxEqS : memLoad mS (mainBase entry + 384) 64 = memLoad cMem (mainBase entry + 384) 64 := by
    have hEq584 : mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := bv_add_lit_eq_sub968 _ 384 584 (by decide)
    exact hLoadAbove (by rw [hEq584, p.window.at_ (by decide : 584 ≤ 32712)]; omega)
      (by rw [hEq584, p.window.at_ (by decide : 584 ≤ 32712)]; omega)
  have hWSp : word w 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 :=
    (congrArg (Value.get 64) (hIn.kept.get 4 (by decide) (by decide))).trans hV4Eq
  have hWText : word w 3 = Alloc.sp (chatCaller entry) + 1168 := by
    change Value.get 64 w[3] = _; rw [hIn.text]
    exact (congrArg (Value.get 64) (hKeptV.get 6 (by decide) (by decide))).trans hTextEq
  have hWArr : word w 5 = tokens := by
    change Value.get 64 w[5] = _; rw [hIn.ids]
    exact (congrArg (Value.get 64) (hKeptV.get 8 (by decide) (by decide))).trans (handoff.tokens.trans hArrBefore)
  have hWObjDi : word w 7 = mainBase entry + 368 :=
    (congrArg (Value.get 64) (hIn.kept.get 7 (by decide) (by decide))).trans hV7
  have hWObj : word w 13 = mainBase entry + 368 := by
    change Value.get 64 w[13] = _; rw [hIn.object]; exact hV7
  have hWNum : word w 14 = Alloc.sp (chatCaller entry) + 92 := by
    change Value.get 64 w[14] = _; rw [hIn.count]
    exact (congrArg (Value.get 64) (hKeptV.get 9 (by decide) (by decide))).trans
      (handoff.count.trans (congrArg (· + 92) hStack))
  have hWBos : (word w 15).setWidth 8 = 1 := by
    change (Value.get 64 w[15]).setWidth 8 = 1; rw [hIn.bos]
    have hV2 : word v 2 = 1 := (congrArg (Value.get 64) (hKeptV.get 2 (by decide) (by decide))).trans handoff.bos
    rw [hV2]; rfl
  have hWCtrl : savedControls w = savedControls (chatCaller entry).args := by
    have hVC : savedControls v = savedControls outer.args :=
      savedControls_of_eq (congrArg (Value.get 64) (hKeptV.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (hKeptV.get 39 (by decide) (by decide)))
    have hWC : savedControls w = savedControls v :=
      savedControls_of_eq (congrArg (Value.get 64) (hIn.kept.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (hIn.kept.get 39 (by decide) (by decide)))
    exact hWC.trans (hVC.trans hOuterCtrl)
  have hWDf : w[22].get 1 = 0 := by
    rw [hIn.kept.get 22 (by decide) (by decide), hKeptV.get 22 (by decide) (by decide)]; exact hOuterDf
  exact ⟨hSavedS,hWSp,hWText,hWArr,hWObj,hWNum,hWBos,hWCtrl,hWDf,hWObjDi,hIdxEqS,exS,stdioS,inputS,taskS,hSpentS,pS⟩

theorem Prepared.afterTimers {l entry outer tokens bytes user J phase need w k k'}
    (h : Prepared l entry outer tokens bytes user J phase need w k)
    (times : TimersExpired k k') : Prepared l entry outer tokens bytes user J phase need w k' := by
  induction times with
  | refl => exact h
  | @expire m _ file desc st dl tm found target armed _ ih =>
    apply ih
    have time := TimersExpired.expire tm found target armed (.refl _)
    have p := h.persistent.afterTimers time
    have f := h.saved
    have saved : EncodeFrameSaved entry outer tokens bytes user (expiredKernel m file st dl tm) :=
      ⟨f.eos,f.ret,f.bx,f.bp,f.r12,f.r13,f.r14,f.r15,f.steps,⟨f.saves.bank,f.saves.ret⟩,
        f.arr,f.prevUser,f.tr,f.tok,f.renderedPtr,f.formatPtr,f.userText,f.rendered⟩
    refine ⟨saved,h.sp,h.text,h.array,h.obj,h.count,h.bos,h.controls,h.df,h.di,h.slot,
      ⟨mainHeapState_of_local (W := []) h.extras.mainHeap h.persistent.window h.persistent.layout
        rfl rfl (by simp) (fun _ _ _ => rfl),h.extras.maxTokenLen,?_,p.zero,p.low,p.process,?_⟩,
      Loop.stdioAfterTimers h.stdio time,Guide.windowAfterTimers time h.input,h.task.of_tasks rfl rfl,
      (Guide.spentAfterTimers l time).trans h.spent,p⟩
    · intro t ptr vocab stored nz
      obtain ⟨src,srt,keys⟩ := h.extras.sortedValid t ptr vocab stored nz
      exact ⟨src,⟨srt.read,fun i hi => ⟨(srt.entry i hi).ptr,(srt.entry i hi).str⟩,
        srt.id,srt.inside,srt.covers,srt.order⟩,keys⟩
    · exact h.extras.dataRoom

end ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
