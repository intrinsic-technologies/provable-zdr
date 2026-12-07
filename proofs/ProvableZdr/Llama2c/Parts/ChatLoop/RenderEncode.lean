import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.UserTrace
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.ChatLoop.Output.FormatterReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderRead

namespace ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat
open Parts.Chat.NativePrompt
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

structure Rendered (l : Launch) (entry : KernelState) (t : Turn) (site : Prompt.Site)
    (v args : Regs) (m k : KernelData) (bytes : List UInt8) (phase : ChatInputPhase) : Prop where
  handoff : Prompt.Encode.Handoff site v m args k bytes
  position : (if Prompt.Encode.repeated site then ((word v 5).setWidth 32).toNat else 0) = t.pos
  stack : word v 4 = Alloc.sp (chatCaller entry)
  sampler : word v 13 = word (chatCaller entry).args 2
  controls : savedControls v = savedControls (chatCaller entry).args
  beforeArray : memLoad m (word v 4 + 8) 64 = t.tokens
  caller : EncodeCaller l entry t.tokens v m ⟨args,k⟩ bytes
  persistent : ChatPersistent l entry k
  visit : ChatVisitHeap l entry k t.J
  reserve : encodeReserve entry t.pos k t.J
  stdio : PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := k}
  input : ChatInputAt l {l.initial with external := k} phase
  spent : Loop.pipeSpent l k + 11 ≤ turnBudget t

private theorem repeated_template (again : Bool) (sys : List UInt8) :
    Prompt.Encode.repeated (Guide.template again sys) = again := by
  cases again <;> cases sys <;> rfl

/-- Local write geometry for every range in `Prompt.Encode.renderWrites s sp len ++ [(sp - 8, 8)]`
    when `sp = Alloc.sp (chatCaller entry) = base - 3352` and `len ≤ 1057`:
    every range stays inside one of three chat-local stack bands strictly below
    `mainBase entry - 159` and disjoint from `[sp, sp + 48)`, `[sp + 656, sp + 1168)`,
    `[sp + 2328, sp + 2384)`, and all static data (`≤ 0x419000`). -/
private theorem renderWrites_geom {l entry m s len} (p : ChatPersistent l entry m)
    (hLen : len ≤ 1057) :
    let sp := Alloc.sp (chatCaller entry)
    let top := (mainBase entry + 968).toNat
    ∀ w ∈ Prompt.Encode.renderWrites s sp len ++ [(sp - 8, 8)],
      (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) ∧
      ((top - 4680 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top - 3352) ∨
       (top - 3304 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top - 3217) ∨
       (top - 2184 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top - 1127)) := by
  intro sp top w hw
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : sp = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSubOff (off : Nat) (ho : off ≤ 3352) :
      (sp + BitVec.ofNat 64 off).toNat = top - (3352 - off) := by
    rw [hSpEq, bv_sub_add_enc _ 3352 off ho]
    exact p.window.at_ (by omega)
  have h48 : (sp + 48).toNat = top - 3304 := hSubOff 48 (by decide)
  have h56 : (sp + 56).toNat = top - 3296 := hSubOff 56 (by decide)
  have h96 : (sp + 96).toNat = top - 3256 := hSubOff 96 (by decide)
  have h112 : (sp + 112).toNat = top - 3240 := hSubOff 112 (by decide)
  have h127 : (sp + 127).toNat = top - 3225 := hSubOff 127 (by decide)
  have h1168 : (sp + 1168).toNat = top - 2184 := hSubOff 1168 (by decide)
  have hSp8 : (sp - 8).toNat = top - 3360 := by
    change (sp - BitVec.ofNat 64 8).toNat = _
    rw [hSpEq, bv_sub_sub_enc]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have hBase : (Prompt.base sp).toNat = top - 4680 := by
    unfold Prompt.base; change (sp - BitVec.ofNat 64 1328).toNat = _
    rw [hSpEq, bv_sub_sub_enc]; exact p.window.at_ (by decide : 4680 ≤ 32712)
  rcases List.mem_append.mp hw with hR | hRet
  · unfold Prompt.Encode.renderWrites at hR
    rcases List.mem_append.mp hR with hPre | hPost
    · rcases List.mem_append.mp hPre with hSlot | hRet1
      · cases s <;> simp only [Prompt.slots, List.mem_cons, List.not_mem_nil, or_false] at hSlot
        · rcases hSlot with rfl | rfl | rfl | rfl <;> (refine ⟨by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩)
        · rcases hSlot with rfl | rfl <;> (refine ⟨by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩)
        · rcases hSlot with rfl | rfl | rfl | rfl | rfl <;> (refine ⟨by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩)
      · obtain rfl := List.mem_singleton.mp hRet1
        exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hPost
      rcases hPost with rfl | rfl
      · exact ⟨by dsimp only; omega, .inr (.inr (by dsimp only; omega))⟩
      · exact ⟨by dsimp only [Musl.Fmt.sprintfFrame]; omega, .inl (by dsimp only [Musl.Fmt.sprintfFrame]; omega)⟩
  · obtain rfl := List.mem_singleton.mp hRet
    exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩

private theorem render_head_bracket (s : Prompt.Site) (sys user : List UInt8) :
    ∃ bs, s.format.render (Prompt.firstArg s sys user) user = 91 :: bs := by
  have simple : Musl.Stdio.Formats.ascii "[INST] " = 91 :: (Musl.Stdio.Formats.ascii "[INST] ").tail := by decide +kernel
  have system : Musl.Stdio.Formats.ascii "[INST] <<SYS>>\n" = 91 :: (Musl.Stdio.Formats.ascii "[INST] <<SYS>>\n").tail := by decide +kernel
  cases s <;> simp only [Prompt.Site.format, Musl.Stdio.Formats.StringFormat.render]
  all_goals first | rw [simple]; exact ⟨_, rfl⟩ | rw [system]; exact ⟨_, rfl⟩

theorem renderPath {l ds H} (cut : CutState l .chat ds H)
    (t : Turn) (again : Bool) {v m phase user} (sys : List UInt8)
    (p : ChatPersistent l (atPrefix l ds) m)
    (stdio : PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := m})
    (input : ChatInputAt l {l.initial with external := m} phase) (task : CallsTaskEntry m l.tid)
    (hSysLen : sys.length ≤ 511)
    (hUserLen : user.length ≤ 511)
    (hSysText : again = false → CString m (Alloc.sp (chatCaller (atPrefix l ds)) + 144) sys)
    (hUserText : CString m (Alloc.sp (chatCaller (atPrefix l ds)) + 656) user)
    (hSp : word v 4 = Alloc.sp (chatCaller (atPrefix l ds)))
    (hDf : (v[22]'(by decide)).get 1 = 0)
    (apart : Basic.Space.FilesApart m)
    (visit : ChatVisitHeap l (atPrefix l ds) m t.J)
    (reserve : encodeReserve (atPrefix l ds) t.pos m t.J)
    (hPosReg : (if again then ((word v 5).setWidth 32).toNat else 0) = t.pos)
    (hSampler : word v 13 = word (chatCaller (atPrefix l ds)).args 2)
    (hControls : savedControls v = savedControls (chatCaller (atPrefix l ds)).args)
    (hTokSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = t.tokens)
    (hUserSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 16) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 656)
    (hTrSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 24) 64 = word (chatCaller (atPrefix l ds)).args 7)
    (hTkSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 32) 64 = word (chatCaller (atPrefix l ds)).args 6)
    (hStepsSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 44) 32 = 512)
    (hSaves : Output.Epilogue.Saved (chatCaller (atPrefix l ds)) m)
    (hRepDst : again = true → memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 48) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 1168)
    (hRepFmt : again = true → memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 56) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 96)
    (hSysReg : again = false → word v 3 = Alloc.sp (chatCaller (atPrefix l ds)) + 144)
    (budget : Loop.pipeSpent l m + 11 ≤ turnBudget t) :
    ∃ site args k bytes n,
      let called := Prompt.Encode.called (Prompt.Encode.repeated site) args k
      StepsN Img.image (n+1) (Guide.Strip.block (Guide.userSite again) .next v m mainCaller)
        (called.withStack (called.stack ++ mainCaller)) ∧
      PurePath l (Guide.Strip.block (Guide.userSite again) .next v m mainCaller) (n+1) ∧
      Rendered l (atPrefix l ds) t site v args m k bytes phase ∧
      memLoad k (mainBase (atPrefix l ds) + 384) 64 = memLoad m (mainBase (atPrefix l ds) + 384) 64 := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller (atPrefix l ds)) = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq (atPrefix l ds)
  have hAligned : (word v 4).toNat.mod 16 = 0 := by
    have hAbi : (mainBase (atPrefix l ds) + 968).toNat % 16 = 8 := cut.extra.locals.abi
    have hNat : (word v 4).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3352 := by
      rw [hSp, hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
    change (word v 4).toNat % 16 = 0
    omega
  have hBaseNat : (Prompt.base (word v 4)).toNat = (mainBase (atPrefix l ds) + 968).toNat - 4680 := by
    unfold Prompt.base; rw [hSp, hSpEq]
    change (_ - BitVec.ofNat 64 1328).toNat = _
    rw [bv_sub_sub_enc]; exact p.window.at_ (by decide : 4680 ≤ 32712)
  have hBaseRange : 0x419000 ≤ (Prompt.base (word v 4)).toNat ∧
      (Prompt.base (word v 4)).toNat + 3648 ≤ Memory.userLimit := by omega
  have isRepeat := repeated_template again sys
  have hPromptEntry : Prompt.Entry (Guide.template again sys) v m := {
    room := hSp ▸ p.promptRoom
    aligned := hAligned
    literals := Prompt.literalsOfImage p.rodata
    separate := p.apartFromStatic (w := (Prompt.base (word v 4), 3648))
      (by unfold Prompt.literal; decide) hBaseRange
    user := by rw [hSp]; exact hUserSlot
    repeatDst := fun eq => hSp ▸ hRepDst (isRepeat.symm.trans (eq ▸ rfl))
    repeatFmt := fun eq => hSp ▸ hRepFmt (isRepeat.symm.trans (eq ▸ rfl))
    system := fun eq => hSp ▸ hSysReg (isRepeat.symm.trans (eq ▸ rfl))
  }
  have hPromptSources : Prompt.Sources (Guide.template again sys) v m sys user := {
    sysLen := hSysLen
    userLen := hUserLen
    sysText := fun eq => hSp ▸ hSysText (isRepeat.symm.trans (eq ▸ rfl))
    userText := by rw [hSp]; exact hUserText
    table := fun tw htw => by
      have hB : tw.addr.toNat + tw.size ≤ 0x419000 := by
        simp only [Prompt.tables, List.mem_cons, List.not_mem_nil, or_false] at htw
        rcases htw with rfl | rfl | rfl | rfl <;> decide +kernel
      exact ⟨Prompt.tablesOfImage p.rodata tw htw,
        p.apartFromStatic (w := (Prompt.base (word v 4), 3648)) hB hBaseRange⟩
    df := hDf
  }
  obtain ⟨cArgs, cMem, route, handoff, kRender⟩ :=
    userTrace again v m
      (fun h => hSp ▸ hSysText h) hPromptEntry hPromptSources
  rw [hSp] at kRender
  have hRenderedLen : ((Guide.template again sys).format.render
      (Prompt.firstArg (Guide.template again sys) sys user) user).length + 1 ≤ 1057 := by
    cases hS : Guide.template again sys <;>
      simp only [Prompt.Site.format, Prompt.firstArg, Musl.Stdio.Formats.rendered_size] <;>
      simp <;> omega
  have hRenderGeom := renderWrites_geom (s := Guide.template again sys) p hRenderedLen
  have hRenderHigh := fun w hw => (hRenderGeom w hw).1
  have hOffNat (off : Nat) (ho : off ≤ 2384) :
      (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off).toNat =
        (mainBase (atPrefix l ds) + 968).toNat - (3352 - off) := by
    rw [hSpEq, bv_sub_add_enc _ 3352 off (by omega)]
    exact p.window.at_ (by omega)
  have hTokNat : (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3344 :=
    hOffNat 8 (by decide)
  have hSentNat : (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 :=
    hOffNat 1167 (by decide)
  have hStdinHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  let site := Guide.template again sys
  let sp := Alloc.sp (chatCaller (atPrefix l ds))
  let bytes := site.format.render (Prompt.firstArg site sys user) user
  have localWrites : ∀ w ∈ Prompt.Encode.renderWrites site sp (bytes.length+1) ++ [(sp-8,8)], ChatLocalWrite (atPrefix l ds) w := by
    intro w hw
    have hg := hRenderGeom w hw
    refine .inl ⟨4680, 968, by decide, by decide, ?_, ?_, ?_⟩
    · rcases hg.2 with h1 | h2 | h3 <;> omega
    · rcases hg.2 with h1 | h2 | h3 <;> omega
    · rcases hg.2 with h1 | h2 | h3
      · exact .inl (by change w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat; omega)
      · exact .inr (by change (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat + 8 ≤ w.1.toNat; omega)
      · exact .inr (by change (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat + 8 ≤ w.1.toNat; omega)
  have pC : ChatPersistent l (atPrefix l ds) cMem := by
    apply p.afterLocalWrites kRender localWrites
    · intro w hw
      have hg := (hRenderGeom w hw).1
      exact .inl (by dsimp only; omega)
    · intro w hw
      have hg := (hRenderGeom w hw).2
      rcases hg with h1 | h2 | h3
      · exact .inr (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
      · exact .inl (by dsimp only; omega)
  obtain ⟨visitC, slotC⟩ := visit.afterKept p kRender localWrites
  have reserveC : encodeReserve (atPrefix l ds) t.pos cMem t.J := encodeReserveAt.transport reserve (p.sameProcess pC) slotC
  have hKeepOutsideRender {off bits : Nat} (hFit : off + bits / 8 ≤ 2384)
      (hBand : off + bits / 8 ≤ 48 ∨ (656 ≤ off ∧ off + bits / 8 ≤ 1168) ∨ 2328 ≤ off) :
      memLoad cMem (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits := by
    have hNat := hOffNat off (by omega)
    apply kRender.load (a := Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) (n := bits) (by omega)
    intro w hw
    have hg := hRenderGeom w hw
    refine p.window.injective.apart (by omega) hg.1.2 ?_
    rcases hBand with hLo | ⟨hU1, hU2⟩ | hHiB <;> rcases hg.2 with h1 | h2 | h3
    all_goals first | exact .inl (by dsimp only; omega) | exact .inr (by dsimp only; omega)
  have hSavesC : Output.Epilogue.Saved (chatCaller (atPrefix l ds)) cMem := by
    refine ⟨fun i => ?_, ?_⟩
    · exact (hKeepOutsideRender (off := 2328 + 8 * i.val) (bits := 64)
        (by have := i.isLt; omega) (.inr (.inr (by omega)))).trans (hSaves.bank i)
    · have hRspEq : (chatCaller (atPrefix l ds)).rsp = Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 2376 := by
        unfold Alloc.sp Alloc.bottom; bv_omega
      rw [hRspEq]
      exact (hKeepOutsideRender (off := 2376) (bits := 64) (by decide) (.inr (.inr (by decide)))).trans
        (hRspEq ▸ hSaves.ret)
  have hUserTextC : CString cMem (Alloc.sp (chatCaller (atPrefix l ds)) + 656) user := by
    refine ⟨hUserText.1, kRender.readable hUserText.2.1, ?_⟩
    intro i hi
    have hILt : i < user.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller (atPrefix l ds)) + 656 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 (656 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAddr]
    exact (hKeepOutsideRender (off := 656 + i) (bits := 8) (by omega) (.inr (.inl (by omega)))).trans
      (by rw [← hAddr]; exact hUserText.2.2 i hi)
  have hRepM : FileRep m stdin .stdin := stdio.staticIn
  have hKsC : { ({ l.initial with external := m }) with external := cMem } =
      { l.initial with external := cMem } := rfl
  have stdioC : PipeStdioInv l (FileHeap.owns t.J) [] { l.initial with external := cMem } :=
    hKsC ▸ Prompt.stackWindow (s := { l.initial with external := m }) stdio kRender
      (p.stackApart hRenderHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepM hi) (hRenderHigh w hw))
  have inputC : ChatInputAt l { l.initial with external := cMem } phase :=
    hKsC ▸ Prompt.inputAfterStack (s := { l.initial with external := m }) input hRepM kRender
      (p.stackApart hRenderHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepM hi) (hRenderHigh w hw))
  have taskC : CallsTaskEntry cMem l.tid := Fclose.taskStore task kRender
  have spentC : Loop.pipeSpent l cMem = Loop.pipeSpent l m := by
    apply Output.pipeSpentAfterWrites l kRender
    intro file member w hw
    apply p.apartFromStatic _ (hRenderHigh w hw)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> decide
  obtain ⟨suffix,headByte⟩ := render_head_bracket (Guide.template again sys) sys user
  obtain ⟨n,steps,clean⟩ := route.path l apart
  cases n with
  | zero =>
    have zeroEq {a b} (h : StepsN Img.image 0 a b) : a = b := by cases h; rfl
    exact False.elim ((by decide : "chat" ≠ "encode") (congrArg Thread.fn (zeroEq steps)))
  | succ n =>
    refine ⟨site,cArgs,cMem,bytes,n,steps,clean,?_,slotC⟩
    refine ⟨handoff,by rw [isRepeat]; exact hPosReg,hSp,hSampler,hControls,by rw [hSp]; exact hTokSlot,?_,
      pC,visitC,reserveC,stdioC,inputC,by rw [spentC]; exact budget⟩
    refine ⟨hDf,by rw [hSp]; exact hTkSlot,hSavesC,?_,?_,?_,?_,?_,⟨suffix,headByte,by dsimp only [bytes,site]; omega⟩,⟨user,by omega,hUserTextC⟩,taskC⟩
    · exact (hKeepOutsideRender (off := 8) (bits := 64) (by decide) (.inl (by decide))).trans hTokSlot
    · exact (hKeepOutsideRender (off := 16) (bits := 64) (by decide) (.inl (by decide))).trans hUserSlot
    · exact (hKeepOutsideRender (off := 24) (bits := 64) (by decide) (.inl (by decide))).trans hTrSlot
    · exact (hKeepOutsideRender (off := 32) (bits := 64) (by decide) (.inl (by decide))).trans hTkSlot
    · exact (hKeepOutsideRender (off := 44) (bits := 32) (by decide) (.inl (by decide))).trans hStepsSlot

theorem Rendered.afterTimers {l entry t site v args m k bytes ph z}
    (r : Rendered l entry t site v args m k bytes ph) (elapsed : TimersExpired k z) :
    Rendered l entry t site v args m z bytes ph := by
  induction elapsed with
  | refl => exact r
  | @expire k _ file desc st dl tm found target armed _ ih =>
    apply ih
    have one := TimersExpired.expire tm found target armed (.refl _)
    have carry := r.visit.afterLocal (m' := expiredKernel k file st dl tm) (W := []) r.persistent rfl rfl
      (by simp) (fun _ _ _ => rfl)
    have c := r.caller
    obtain ⟨user,fit,txt⟩ := c.userText
    have h := r.handoff
    exact ⟨⟨h.tokenizer,h.text,h.rendered,h.bos,h.eos,h.tokens,h.count,h.rsp,h.returnWord,
        h.returnRead,h.countWritable,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,h.controls,h.df,h.savedDst,h.savedFmt⟩,
      r.position,r.stack,r.sampler,r.controls,r.beforeArray,⟨c.df,c.tokenizer,⟨c.saves.bank,c.saves.ret⟩,
        c.array,c.previous,c.transformer,c.object,c.steps,c.bytesFit,⟨user,fit,txt⟩,c.task.of_tasks rfl rfl⟩,
      r.persistent.afterTimers one,carry.1,r.reserve.transport rfl rfl,Loop.stdioAfterTimers r.stdio one,
      Guide.windowAfterTimers one r.input,(Guide.spentAfterTimers l one ▸ r.spent)⟩

theorem Rendered.encoded {l ds H t site v args m k bytes ph q y} (cut : CutState l .chat ds H)
    (facts : ChatEncodeConcreteFacts l ds) (r : Rendered l (atPrefix l ds) t site v args m k bytes ph)
    (short : t.pos < 512) (visits : t.visits ≤ t.pos)
    (mark : Mark l ds t.J t.visits q y)
    (run : let u := Prompt.Encode.called (Prompt.Encode.repeated site) args k
      Running y l.tid (u.withStack (u.stack ++ mainCaller))) : Encoded l ds H t q y := by
  let entry := atPrefix l ds
  let rem := (512-(t.pos+1))*Budget.need 57
  let need := (if memLoad k (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) + Budget.need 57 + rem
  obtain ⟨mx,hole,low,proc⟩ := facts.atCall r.stdio r.input r.caller.task r.persistent r.visit
  have ex : ChatEncodeExtras l entry k t.J need :=
    ⟨r.visit.mainHeap,mx,r.visit.sortedValid,hole,low,proc,encodeReserve.atCall r.reserve short⟩
  have tok : word (chatCaller entry).args 6 = mainBase entry + 368 := by
    have eq : word (chatCaller entry).args 6 = reg entry .rsi := by
      simp only [chatCaller,word,argsOf_get]; rfl
    exact eq.trans (chatEntryRegs cut).2.1
  obtain ⟨user,fit,txt⟩ := r.caller.userText
  refine ⟨site,v,m,⟨args,k⟩,bytes,ph,short,visits,?_,r.caller,ex,r.stdio,r.input,r.spent,run,mark⟩
  exact encodeReady (l := l) (entry := entry) (a := chatActivationAt l ds H)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ tok cut.extra.locals.fs facts.mxcsr rfl (fun _ _ h s => ⟨h,s⟩)
    r.handoff r.position r.stack r.sampler r.controls r.caller.df r.beforeArray r.caller.tokenizer
    r.caller.saves r.caller.array r.caller.previous r.caller.transformer r.caller.object r.caller.steps
    r.caller.bytesFit fit txt r.persistent ex (Nat.le_refl _) r.stdio r.input r.caller.task

end ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Render a trimmed user prompt and retain V5Ready at its encode entry. -/
theorem renderEncode {l ds H}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pure : PureTransport l ds)
    (encode : ChatEncodeConcreteFacts l ds) :
    Render l ds H := by
  intro t p x user trimmed
  obtain ⟨v,m,phase,bytes,prep,mem,fit,text,sp,df,bp,_,sam,_,_,ctrl,_,bx,prev,spent,mark,run⟩ := trimmed
  let again := decide (t.site = Guide.Site.again)
  have later : again = true ↔ t.site = .again := decide_eq_true_iff
  have first : again = false ↔ t.site = .first := by
    cases h : t.site <;> simp_all [again]
  have routeSite : Guide.userSite again = t.site := by
    cases h : t.site <;> simp_all [again,Guide.userSite]
  have store : m = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
  have pos : (if again then ((word v 5).setWidth 32).toNat else 0) = t.pos := by
    cases h : again with
    | false => exact (prep.first (by rw [first.mp h]; decide)).symm
    | true =>
      rw [ite_eq_left rfl,bp,(prep.later (later.mp h)).2,BitVec.toNat_ofNat]
      have := prep.pos
      omega
  have userPtr : guideDestPtr (atPrefix l ds) t.site = Alloc.sp (chatCaller (atPrefix l ds)) + 656 := by
    simp [guideDestPtr,user]
  rw [userPtr] at text
  have previous : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 16) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 656 := by
    cases h : again with
    | false => exact prev (first.mp h)
    | true => exact mem.previous (later.mp h)
  have budget : Loop.pipeSpent l m + 11 ≤ turnBudget t := by
    simpa only [stillDue,ite_eq_right user,Nat.zero_add] using spent
  obtain ⟨site,args,k,out,n,path,clean,rendered,slot⟩ :=
    RenderEncode.renderPath cut t again t.sys (store.symm ▸ mark.persistent) mem.stdio mem.input mem.task
      (by have := prep.sysFit; omega) (by omega) (fun h => mem.system (first.mp h)) text sp
      (df ▸ prep.df) (store.symm ▸ mark.phys.kernel.filesApart) mem.visit mem.reserve pos
      (sam.trans prep.sampler) (ctrl.trans prep.controls) mem.tokens previous mem.transformer mem.tokenizer
      mem.steps mem.saves (fun h => mem.repeatDst (later.mp h)) (fun h => mem.repeatFmt (later.mp h))
      (fun h => (bx (first.mp h)).trans (prep.system (first.mp h))) budget
  rw [←routeSite] at run
  obtain ⟨live,start,step⟩ := pure mark.cursor run path clean
  refine ⟨live,start,fun atLive => ⟨(step atLive).1,fun stop go eff => ?_⟩⟩
  rcases (step atLive).2 stop go eff with more | ⟨cursor,active,time⟩
  · exact .inl more
  · rename_i q y
    have elapsed : TimersExpired k y.machine.external := time
    have final_ := rendered.afterTimers elapsed
    have sorted := mark.sorted
    rw [←store] at sorted
    have paid := cursor.mark final_.persistent final_.visit.mainHeap.inv (by rw [Llama2c.BuildTokenizer.Machine.loadTimers elapsed,slot]; exact sorted)
    exact .inr (final_.encoded cut encode prep.pos prep.visits paid active)

end ProvableZdr.Llama2c.Parts.ChatLoop
