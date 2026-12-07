import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Assembly
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Literal

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio Musl.Stdio.Formats Llama2c.Calls Output
open Parts.Chat.NativePrompt

-- Reuse the guide's named geometric lemmas in this legacy Lean module.
run_cmd
  let ns := Lean.mkPrivateNameCore `ProvableZdr.Llama2c.ChatLoop.GuidePrintf `ProvableZdr.Llama2c.ChatLoop
  Lean.Elab.Command.modifyScope fun s => {s with openDecls := .simple ns [] :: s.openDecls}

open Musl.Fmt.Print (coreBase EmitEntry DryResult EmitContext)

attribute [local irreducible] X86Proofs.memStore
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Admit the one-literal renderer at the assistant prompt and feed its
    native reply log through vfprintf and printf to the actual caller. -/
theorem assistantPrintf {l ds H pCall phase}
    (pure : PureTransport l ds) (writeBody : Writer l ds) (probeBody : Probe l ds)
    (admits : PrintEntry l (atPrefix l ds) H pCall .assistant phase) :
    Callee .output l ds H "printf" pCall (Printed l (atPrefix l ds) H pCall .assistant phase) := by
  let remaining := phase.remaining l
  let entry := atPrefix l ds
  let kind := GuidePrintfKind.assistant
  change PrintEntry l entry H pCall kind phase at admits
  obtain ⟨hEntry,hFmtArg,_,hFs,hDf,hPRsp,p,stdio,input,task,hBudget⟩ := admits
  change pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 at hPRsp
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have pNat : pCall.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sp, hSp, _⟩ := p.sys.space
  let first := decide (field pCall.mem stdout 32 64 = 0)
  let t := kind.template
  obtain ⟨vf, arrived⟩ := Print.arrival hEntry false
  have hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [arrived.child.stack]; unfold Print.childSlot StackWords.slot; rw [hPRsp]; exact bv_sub_sub _ 3360 224
  have vfNat : vf.rsp.toNat = (mainBase entry + 968).toNat - 3584 := by
    rw [hVfRsp]; exact p.window.at_ (by decide : 3584 ≤ 32712)
  have hVfStream : Vfprintf.stream vf = stdout := arrived.child.file
  have hVfFmt : word vf.args 6 = kind.formatPtr := arrived.child.fmt.trans hFmtArg
  have hVfFs : word vf.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst arrived.child.saved.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have hVfFr : KeptBytes pCall.mem vf.mem (Print.writes pCall false) :=
    arrived.child.memory ▸ Print.frame pCall false
  have pWrB := printWrites_bounds p hPRsp
  obtain ⟨pVf, stdioVf, inputVf, spentVf, _, loadLoVf, _⟩ :=
    afterStackLocalWrites p stdio input hVfFr (fun w hw => ⟨(pWrB w hw).1, by have := (pWrB w hw).2; omega⟩)
  obtain ⟨sbkVf, spVf, fsVf⟩ := sbk_of_stackWrites p hVfFr (fun w hw => ⟨(pWrB w hw).1, by rw [sp8Eq, ← hPRsp]; exact (pWrB w hw).2⟩)
  have curVf : vf.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hVfFr.eq; rw [eq]; exact task.current
  have hVfSp : vf.mem.currentSpace? = some sp := spVf.trans hSp
  obtain ⟨hGpVf, hBaseVf, hSlotVf⟩ := printLinked_vaVals p hEntry arrived.child hPRsp
  have hVfRetLow : vf.ret.toNat < Memory.userLimit := by rw [arrived.child.guard hEntry]; decide
  have hDryRoom : Vfprintf.DryRoom vf := by
    have hAlign : vf.rsp.toNat % 16 = 8 := by have := p.abi; omega
    exact printfDryRoom arrived.child (hVfRsp ▸ subWindowG pVf.window (k := 3584) (b := 1984) (a := 3264 + 320) (by decide) (by decide)) hAlign
  let fmtCtx : Vfprintf.FormatContext (Musl.Fmt.Print.drySpec t)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) :=
    ⟨vf, id, renderCtx l entry H sp vf remaining kind, 1244, 1856⟩
  let pCtx : Print.Context (Vfprintf.bufferedSpecWithTimers l.initial l.tid (fun _ => 1244)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) first) :=
    ⟨pCall, vf, fmtCtx⟩
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := by
    rw [vf_sf_eq hVfRsp]; exact p.window.at_ (by decide : 3976 ≤ 32712)
  have cpNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by
    rw [vf_cp_eq hVfRsp]; exact p.window.at_ (by decide : 3952 ≤ 32712)
  have cp16Nat : (Vfprintf.copy vf + 16).toNat = (mainBase entry + 968).toNat - 3936 := by
    rw [vf_cp16_eq hVfRsp]; exact p.window.at_ (by decide : 3936 ≤ 32712)
  have errEq := vf_err_eq hVfRsp
  have errNat : (Vfprintf.errSlot vf).toNat = (mainBase entry + 968).toNat - 3980 := by
    rw [errEq]; exact p.window.at_ (by decide : 3980 ≤ 32712)
  have sa8Nat : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by
    rw [sa8_eq hPRsp]; exact p.window.at_ (by decide : 3536 ≤ 32712)
  have dryPostFacts : ∀ (d : Call) (childD : Vfprintf.CoreChild vf d 0) (dMem : d.mem = Vfprintf.dryMem vf)
      (checked : CFG.Output Value KernelData Reg.count) (hDry : DryResult d (coreBase d) checked),
      ChatPersistent l entry checked.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := checked.store } ∧
      PipeInputWindow l { l.initial with external := checked.store } remaining ∧
      Loop.pipeSpent l checked.store = Loop.pipeSpent l pCall.mem ∧
      field checked.store stdout 32 64 = field pCall.mem stdout 32 64 ∧
      Vfprintf.Footer vf checked.store ∧
      memLoad checked.store (Vfprintf.savedFormat vf) 64 = word vf.args 6 ∧
      memLoad checked.store (Vfprintf.copy vf) 32 = 8 ∧
      memLoad checked.store (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall ∧
      memLoad checked.store (Print.saveArea pCall + 8) 64 = word pCall.args 6 ∧
      memLoad checked.store pCall.rsp 64 = pCall.ret ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem checked.store ∧
      checked.store.current = vf.mem.current ∧
      checked.store.tasks = vf.mem.tasks ∧
      checked.store.currentSpace? = some sp ∧
      checked.store.fileSystem = pCall.mem.fileSystem := by
    intro d childD dMem checked hDry
    have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 :=
      childD.sp.trans (vf_cs_eq hVfRsp)
    have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
    have hDWrB := (vfDryWrites_bounds pVf hVfRsp).1
    obtain ⟨pD, stdioD, inputD, spentD, _, loadLoD, _⟩ :=
      afterStackLocalWrites pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDWrB w hw).1, by have := (hDWrB w hw).2; omega⟩)
    obtain ⟨sbkD, spD, fsD⟩ := sbk_of_stackWrites pVf hDFr (fun w hw => ⟨(hDWrB w hw).1, by have := (hDWrB w hw).2; omega⟩)
    have hCbEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
      unfold coreBase; rw [hDRsp]; exact bv_sub_sub _ 4000 328
    have hCbNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by
      rw [hCbEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
    have hChkFr := hDry.2.2.2
    obtain ⟨pChk, stdioChk, inputChk, spentChk, _, loadLoChk, _⟩ :=
      afterStackLocalWrites pD stdioD inputD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨sbkChk, spChk, fsChk⟩ := sbk_of_stackWrites pD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨footD, sfD, gpD, baseD, slotD⟩ :=
      vfDryMem_facts pVf hDryRoom hVfRsp hPRsp hVfRetLow arrived.child.varargs hGpVf hBaseVf hSlotVf
    rw [← dMem] at footD sfD gpD baseD slotD
    have hChkAbove4000 : ∀ x : Ptr, (mainBase entry + 968).toNat - 4000 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte checked.store x = memByte d.mem x := by
      intro x hge hlt; apply hChkFr.bytes x hlt
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact pD.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have footChk : Vfprintf.Footer vf checked.store := by
      apply footD.kept hChkFr
      intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
      have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
        unfold StackWords.slot; rw [hVfRsp, bv_sub_sub]; exact pD.window.at_ (by omega)
      exact pD.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have sbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem checked.store :=
      (sbkVf.trans sbkD).trans sbkChk
    have hRetChk : memLoad checked.store pCall.rsp 64 = pCall.ret := by
      have hAb := sbkAll.above p (by omega)
      exact load_from_above (fun x hge hlt => hAb x (by omega) hlt) (by omega) (by omega)
    obtain ⟨_, eD⟩ := hDFr.eq; obtain ⟨_, eC⟩ := hChkFr.eq
    refine ⟨pChk, stdioChk, inputChk, spentChk.trans (spentD.trans spentVf),
      (loadLoChk (stdout + 32) 64 (by decide)).trans ((loadLoD (stdout + 32) 64 (by decide)).trans (loadLoVf (stdout + 32) 64 (by decide))),
      footChk,
      (load_from_above_nat hChkAbove4000 (by change _ + 8 ≤ _; omega) (by omega)).trans sfD,
      (load_from_above_nat hChkAbove4000 (by change _ + 4 ≤ _; omega) (by omega)).trans gpD,
      (load_from_above_nat hChkAbove4000 (by change _ + 8 ≤ _; omega) (by omega)).trans baseD,
      (load_from_above_nat hChkAbove4000 (by change _ + 8 ≤ _; omega) (by omega)).trans slotD,
      hRetChk, sbkAll, by rw [eC, eD], by rw [eC, eD], spChk.trans (spD.trans hVfSp), fsChk.trans (fsD.trans fsVf)⟩
  have hRoom : Vfprintf.TimedFormatRoom l.initial l.tid (fun _ => 1244) fmtCtx first := by
    refine ⟨⟨hDryRoom, ?_, fun _ _ _ _ _ h => h.1⟩, fun _ _ _ _ => Nat.le_refl _, ?_, ?_⟩
    · intro d childD dMem _
      have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 :=
        childD.sp.trans (vf_cs_eq hVfRsp)
      have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
      have hDWrB := (vfDryWrites_bounds pVf hVfRsp).1
      obtain ⟨pD, _, _, _, _, _, _⟩ :=
        afterStackLocalWrites pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDWrB w hw).1, by have := (hDWrB w hw).2; omega⟩)
      have dRet : d.Returnable := by
        refine ⟨by rw [hDRsp]; exact pD.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change d.ret.toNat < Memory.userLimit
        rw [Vfprintf.dryGuard hDryRoom childD dMem]; decide
      exact ⟨⟨rfl, rfl⟩, dRet, childD.file, printfDryMemory kind pD (childD.format.trans hVfFmt) hDRsp⟩
    · intro d childD dMem _ checked hDry
      obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, _, _, curChk, tasksChk, _, _⟩ :=
        dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
        dsimp only [first]; rw [f32Eq]
      obtain ⟨bRoom, _⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
      exact ⟨by rw [hDry.2.1]; decide, bRoom, curChk, tasksChk⟩
    · intro d childD dMem _ checked hDry actual childA _ aMem arrA
      obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, footChk, sfChk, gpChk, baseChk, slotChk, _,
        sbkChk, curChk, _, spChk, fsChk⟩ := dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
        dsimp only [first]; rw [f32Eq]
      obtain ⟨bRoom, pAct, stdioAct, inputAct, spentAct, clearAct, errAct, abAct, sbkAct, curAct, spAct, fsAct⟩ :=
        afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
      rw [← aMem] at pAct stdioAct inputAct spentAct clearAct errAct abAct sbkAct curAct spAct fsAct
      have hARsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 :=
        childA.sp.trans (vf_cs_eq hVfRsp)
      have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
        rw [hARsp]; exact pAct.window.at_ (by decide : 4000 ≤ 32712)
      have aRet : actual.Returnable := by
        refine ⟨by rw [hARsp]; exact pAct.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change actual.ret.toNat < Memory.userLimit
        rw [Vfprintf.outputGuard .buffered childA aMem bRoom.link]; decide
      have aFs : word actual.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst childA.ctrl
        simpa [word, savedControls] using hEq.trans hVfFs
      have aDf : (actual.args[22]'(by decide)).get 1 = 0 := by
        obtain ⟨sA, tA, uA, nA, entVf, entCore, stepsA⟩ := arrA
        have dfEq := Output.Direction.toChild entVf entCore stepsA
        obtain ⟨tP, uP, entP, entVf', stepsP⟩ := arrived.path
        have dfP := Output.Direction.toChild entP entVf' stepsP
        have h1 : actual.args[22] = pCall.args[22] := dfEq.trans dfP
        rw [h1]; exact hDf
      have curA : actual.mem.current = some l.tid := curAct.trans (curChk.trans curVf)
      have spA : actual.mem.currentSpace? = some sp := spAct.trans spChk
      have hSzAndEntry :
          (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec kind.template).size
            (renderCtx l entry H sp vf remaining kind actual) ≤ 1856 ∧
          EmitEntry kind.template (renderCtx l entry H sp vf remaining kind actual) := by
        refine ⟨by dsimp only [kind, GuidePrintfKind.template, renderCtx, Musl.Fmt.Print.emitSpecWithTimers,
          Musl.Fmt.Print.emitSpec, stdoutWriterChoice]; decide +kernel, ?_⟩
        exact assistantEmitEntry pAct stdioAct inputAct curA spA (childA.file.trans hVfStream)
          (childA.format.trans hVfFmt) aFs aDf aRet clearAct hARsp (by decide) (by decide)
          (by have size : kind.emitted.length = 11 := by decide +kernel
              rw [spentAct, spentChk, ← size]; exact hBudget)
      refine ⟨hSzAndEntry.1, ⟨⟨by rw [renderCtx_caller], by rw [renderCtx_caller]⟩, hSzAndEntry.2,
        fun _ hRes => renderCtx_quiet (l := l) (entry := entry) (H := H) (sp := sp) (vf := vf) (remaining := remaining) (kind := kind) (actual := actual) hRes⟩, ?_⟩
      intro mid rs hPostM
      obtain ⟨abiM, pM, stdioM, _, _, abM, _, _, _, hQuietM, _⟩ := renderCtx_post (vf := vf) (sp := sp) (kind := kind) hPostM
      have hErrMid : memLoad mid.store (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf checked.store := by
        have eq1 : memLoad mid.store (Vfprintf.errSlot vf) 32 = memLoad actual.mem (Vfprintf.errSlot vf) 32 := by
          apply memLoad_congr; intro i hi
          have addr := toNat_add_ofNat (by omega : (Vfprintf.errSlot vf).toNat + 4 ≤ Memory.userLimit) (by omega : i < 4)
          exact abM (Vfprintf.errSlot vf + BitVec.ofNat 64 i) (by omega) (by omega) (.inl (by dsimp only; omega))
        exact eq1.trans errAct
      have hRestFr : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by
        unfold Vfprintf.restored; rw [hVfStream]; exact KeptBytes.store ..
      have hFootRest : Vfprintf.Footer vf (Vfprintf.restored vf mid.store) := by
        have hOut4 : stdout.toNat + 4 ≤ 0x419000 := by decide
        refine ⟨fun i hi => hRestFr.readable (by
          have sEq : StackWords.slot vf i = (mainBase entry + 968) - BitVec.ofNat 64 (3584 + 8 * i.val) := by
            unfold StackWords.slot; rw [hVfRsp]; exact bv_sub_sub _ 3584 (8 * i.val)
          rw [sEq]; exact pM.window.readAt (k := 3584 + 8 * i.val) (n := 8) (by omega) (by omega)),
          fun i hi => ?_, hVfRetLow⟩
        have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
          unfold StackWords.slot; rw [hVfRsp, bv_sub_sub]; exact pM.window.at_ (by omega)
        have eqR : memLoad (Vfprintf.restored vf mid.store) (StackWords.slot vf i) 64 =
            memLoad mid.store (StackWords.slot vf i) 64 := by
          apply hRestFr.load (a := StackWords.slot vf i) (n := 64) (by omega)
          intro w hw; obtain rfl := List.mem_singleton.mp hw
          exact pM.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
        have eqM : memLoad mid.store (StackWords.slot vf i) 64 = memLoad actual.mem (StackWords.slot vf i) 64 := by
          apply memLoad_congr; intro j hj
          have addr := toNat_add_ofNat (by omega : (StackWords.slot vf i).toNat + 8 ≤ Memory.userLimit) (by omega : j < 8)
          exact abM (StackWords.slot vf i + BitVec.ofNat 64 j) (by omega) (by omega) (.inr (by dsimp only; omega))
        have eqA : memLoad actual.mem (StackWords.slot vf i) 64 = memLoad checked.store (StackWords.slot vf i) 64 :=
          load_from_above_nat abAct (by change _ + 8 ≤ _; omega) (by omega)
        exact eqR.trans (eqM.trans (eqA.trans (footChk.value i hi)))
      exact ⟨abiM, ⟨hVfStream ▸ pM.stdoutAccess stdioM.staticOut,
        by rw [errEq]; exact pM.window.readAt (k := 3980) (n := 4) (by decide) (by decide),
        hFootRest⟩, hErrMid, hQuietM⟩
  have hPrePrint : (Musl.Stdio.withDirection (Print.wrapWithTimers false
      (Vfprintf.bufferedSpecWithTimers l.initial l.tid (fun _ => 1244)
        (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) first))
      Print.Context.caller).pre pCtx pCall.args pCall.mem := by
    refine ⟨⟨rfl, rfl⟩, hEntry, arrived, ⟨⟨rfl, rfl⟩, hRoom⟩, ?_⟩
    intro midVf rs ⟨abiVf, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩
    obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, _, sbkChk, _, _, _, _⟩ :=
      dryPostFacts d childD dMem checked hDry
    have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
      dsimp only [first]; rw [f32Eq]
    obtain ⟨_, _, _, _, _, _, _, _, sbkAct, _, _, _⟩ :=
      afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
    rw [← aMem] at sbkAct
    obtain ⟨_, pMid, stdioMid, inputMid, _, _, sbkMid, _, _, _, _⟩ := renderCtx_post (vf := vf) (sp := sp) (kind := kind) hPostM
    have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by
      unfold Vfprintf.restored; rw [hVfStream]; exact KeptBytes.store ..
    have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
      StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have sbkVfOut : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem midVf.store :=
      ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimersG elapsedVf x)
    have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
        (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
      rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48 _ _
    have pR := (afterStdoutFlags pMid stdioMid inputMid _ hRestMask).1
    have hRestEq : Vfprintf.restored vf mid.store =
        memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
      unfold Vfprintf.restored; rw [hVfStream]
    have pVfOut : ChatPersistent l entry midVf.store := (hRestEq.symm ▸ pR).afterTimers elapsedVf
    have hAb := sbkVfOut.above p (by omega)
    refine ⟨abiVf, by rw [hPRsp]; exact pVfOut.window.readAt (k := 3360) (n := 8) (by decide) (by decide), ?_⟩
    dsimp only [pCtx]
    exact load_from_above (fun x hge hlt => hAb x (by omega) hlt) (by omega) (by omega)
  obtain ⟨actual, route⟩ := renderPrefix (a := pCtx) arrived (show fmtCtx.caller.Holds vf.args vf.mem from ⟨rfl,rfl⟩)
    (Musl.Fmt.Print.dryWithin t) hRoom
  have renderWindow : WriterWindow entry actual 4000 := by
    obtain ⟨d,checked,childD,dMem,_,hDry,aMem,_⟩ := route.dryAndFooter
    obtain ⟨_,_,_,_,_,childA,_,_,_⟩ := route.active
    obtain ⟨pChk,stdioChk,inputChk,_,f32Eq,_,sfChk,_,_,_,_,_,_,_,_,_⟩ :=
      dryPostFacts d childD dMem checked hDry
    have oriented : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
    obtain ⟨_,pAct,stdioAct,_⟩ := afterRenderMem first pChk stdioChk inputChk oriented hVfStream hVfRsp sfChk
    rw [← aMem] at pAct stdioAct
    exact .ofEntry pAct stdioAct (childA.sp.trans (vf_cs_eq hVfRsp))
  have file : (pCtx.formatter.render actual).file = stdout := by
    obtain ⟨_,_,_,_,_,childA,_,_,_⟩ := route.active
    exact childA.file.trans hVfStream
  apply runReadyPrintf (a := pCtx) pure rfl hPrePrint route (emitCoreDirection l t)
    (assistantRenderer (a := pCtx.formatter.render actual) (sp := sp) (limit := 32)
      pure writeBody probeBody renderWindow file rfl rfl route.ready)
  intro o rs ⟨⟨abiP, midVf, _, hPostVf, _, elapsedP⟩, dfP⟩ hTaskO
  obtain ⟨_, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩ := hPostVf
  obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, _, sfChk, _, _, _, _, sbkChk, _, _, spChk, fsChk⟩ :=
    dryPostFacts d childD dMem checked hDry
  have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
    dsimp only [first]; rw [f32Eq]
  obtain ⟨_, _, _, _, spentAct, _, _, _, sbkAct, _, spAct, fsAct⟩ :=
    afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
  rw [← aMem] at spentAct sbkAct spAct fsAct
  obtain ⟨_, pMid, stdioMid, inputMid, spentMid, _, sbkMid, spMid, fsMid, _, hHist⟩ := renderCtx_post (vf := vf) (sp := sp) (kind := kind) hPostM
  have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
      (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
    rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48 _ _
  obtain ⟨pR, stdioR, inputR, spentR, _⟩ := afterStdoutFlags pMid stdioMid inputMid _ hRestMask
  have hRestEq : Vfprintf.restored vf mid.store =
      memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
    unfold Vfprintf.restored; rw [hVfStream]
  rw [← hRestEq] at pR stdioR inputR spentR
  have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by rw [hRestEq]; exact KeptBytes.store ..
  have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
    StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
  have hElapsedAll : TimersExpired (Vfprintf.restored vf mid.store) o.store := timersExpired_trans elapsedVf elapsedP
  have pO := pR.afterTimers hElapsedAll
  have stdioO := Loop.stdioAfterTimers stdioR hElapsedAll
  have inputO := Guide.windowAfterTimers hElapsedAll inputR
  have spentO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l pCall.mem + kind.emitted.length := by
    rw [Guide.spentAfterTimers l hElapsedAll, spentR]; rw [spentAct, spentChk] at spentMid; exact spentMid
  have sbkO : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem o.store :=
    ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimersG hElapsedAll x)
  have spO : o.store.currentSpace? = pCall.mem.currentSpace? := by
    obtain ⟨_, eqR⟩ := kRest.eq
    exact hElapsedAll.memory.1.trans ((by rw [eqR]; rfl : (Vfprintf.restored vf mid.store).currentSpace? = mid.store.currentSpace?).trans
      (spMid.trans (spAct.trans (spChk.trans hSp.symm))))
  have fsO : o.store.fileSystem = pCall.mem.fileSystem := by
    obtain ⟨_, eqR⟩ := kRest.eq
    exact (fs_afterTimersG hElapsedAll).trans ((by rw [eqR] : (Vfprintf.restored vf mid.store).fileSystem = mid.store.fileSystem).trans
      (fsMid.trans (fsAct.trans fsChk)))

  exact ⟨abiP, dfP, hHist, pO, stdioO, inputO, hTaskO, spentO, sbkO, spO, fsO⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
