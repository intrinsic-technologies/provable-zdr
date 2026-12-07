import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Assembly
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.PieceSites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Musl.Stdio.Formats Llama2c.Calls Output
open Musl.Fmt (FileSink)
open Musl.Fmt.Print (WriterChoice WriterUse SuccessfulBytes clearFile EmitContext EmitEntry
  EmitReady LiteralInput LiteralUse LiteralSite LiteralFooter OperandReady PrefixSite PrefixUse
  PrefixFooter DataReady PayloadInput PayloadSite PayloadUse EndMemory StringArgInput
  DirectiveInput PopInput StringGeometry DryMemory DryText DryTable DryResult
  coreBase u32 u64 intMax signPtr stateWord conversionWord stringOutput parserWrites
  argumentWrites stringChanges scanScratch)

attribute [local irreducible] X86Proofs.memStore

open Llama2c.ChatLoop Parts.Chat.NativePrompt
open Llama2c.ChatLoop.Output
run_cmd
  for mod in [`ProvableZdr.Llama2c.ChatLoop.GuidePrintf, `ProvableZdr.Llama2c.ChatLoop.PiecePrintf] do
    let ns := Lean.mkPrivateNameCore mod `ProvableZdr.Llama2c.ChatLoop
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .simple ns [] :: s.openDecls }

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Keep the concrete renderer and its stack and copied va_list coordinates
    available when replaying the emitting call at the native boundary. -/
theorem piecePrintfWith {l ds H pCall phase ptr bs}
    (pure : PureTransport l ds)
    (renderer : ∀ {entry sp} {a : EmitContext (formatterSink l) Fwritex.stdoutWriterSpecFull},
      WriterWindow entry a.caller 4000 → a.file = stdout →
      word a.caller.args 2 = mainBase entry + 968 - 3952 →
      a.items = [.arg (.str ptr bs)] → a.writes = stdoutWriterChoiceFull l sp 32 →
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece).pre a a.caller.args a.caller.mem →
      WriteActionRunner l ds H a.caller "printf_core"
        ((Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece).post a))
    (admits : PrintEntry l (atPrefix l ds) H pCall (.piece ptr bs) phase) :
    Callee .output l ds H "printf" pCall (Printed l (atPrefix l ds) H pCall (.piece ptr bs) phase) := by
  let entry := atPrefix l ds
  let remaining := phase.remaining l
  change PrintEntry l entry H pCall (.piece ptr bs) phase at admits
  obtain ⟨hPieceArg,hPtrNe0,hPtrCstr,hPtrAway,hLen⟩ := admits.text ptr bs rfl
  obtain ⟨hEntry,hFmtArg,_,hFs,hDf,hPRsp,p,stdio,input,task,hBudget⟩ := admits
  change word pCall.args 7 = 0x41309d at hFmtArg
  change pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 at hPRsp
  change Loop.pipeSpent l pCall.mem + bs.length ≤ Spec.Llama2c.outMax at hBudget
  have cur := task.current
  have hAlone := task.alone
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub_pp _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have pNat : pCall.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sp, hSp, _⟩ := p.sys.space
  let first := decide (field pCall.mem stdout 32 64 = 0)
  obtain ⟨vf, arrived⟩ := Print.arrival hEntry false
  have hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [arrived.child.stack]; unfold Print.childSlot StackWords.slot; rw [hPRsp]; exact bv_sub_sub_pp _ 3360 224
  have vfNat : vf.rsp.toNat = (mainBase entry + 968).toNat - 3584 := by
    rw [hVfRsp]; exact p.window.at_ (by decide : 3584 ≤ 32712)
  have hVfStream : Vfprintf.stream vf = stdout := arrived.child.file
  have hVfFmt : word vf.args 6 = 0x41309d := arrived.child.fmt.trans hFmtArg
  have hVfFs : word vf.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst arrived.child.saved.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have hVfFr : KeptBytes pCall.mem vf.mem (Print.writes pCall false) :=
    arrived.child.memory ▸ Print.frame pCall false
  have pWrB := printWrites_bounds p hPRsp
  obtain ⟨pVf, stdioVf, inputVf, spentVf, _, _⟩ :=
    afterStackLocalWrites_pp p stdio input hVfFr (fun w hw => ⟨(pWrB w hw).1, by have := (pWrB w hw).2; omega⟩)
  obtain ⟨sbkVf, spVf, fsVf, procVf⟩ := sbk_of_stackWrites_pp p hVfFr (fun w hw => ⟨(pWrB w hw).1, by rw [sp8Eq, ← hPRsp]; exact (pWrB w hw).2⟩)
  have curVf : vf.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hVfFr.eq; rw [eq]; exact cur
  have hAloneVf : TaskAlone vf.mem l.tid := by obtain ⟨_, eq⟩ := hVfFr.eq; intro u' tk' hu'; rw [eq] at hu'; exact hAlone u' tk' hu'
  have hVfSp : vf.mem.currentSpace? = some sp := spVf.trans hSp
  obtain ⟨hGpVf, hBaseVf, hSlotVf⟩ := printLinked_vaVals p hEntry arrived.child hPRsp
  have hVfRetLow : vf.ret.toNat < Memory.userLimit := by rw [arrived.child.guard hEntry]; decide
  have hDryRoom : Vfprintf.DryRoom vf := by
    have hAlign : vf.rsp.toNat % 16 = 8 := by have := p.abi; omega
    exact printfDryRoom_pp arrived.child (hVfRsp ▸ subWindow_pp pVf.window (k := 3584) (b := 1984) (a := 3264 + 320) (by decide) (by decide)) hAlign
  -- Address helpers for `vf`
  have hVfBase : Vfprintf.base vf = (mainBase entry + 968) - BitVec.ofNat 64 3992 := by
    unfold Vfprintf.base; rw [hVfRsp]; exact bv_sub_sub_pp _ 3584 408
  have hVfCs : Vfprintf.coreSlot vf = (mainBase entry + 968) - BitVec.ofNat 64 4000 := by
    unfold Vfprintf.coreSlot; rw [hVfBase]; exact bv_sub_sub_pp _ 3992 8
  have hVfErr : Vfprintf.errSlot vf = (mainBase entry + 968) - BitVec.ofNat 64 3980 := by
    unfold Vfprintf.errSlot; rw [hVfBase]; exact bv_sub_add_pp _ 3992 12 (by decide)
  have hVfSf : Vfprintf.savedFormat vf = (mainBase entry + 968) - BitVec.ofNat 64 3976 := by
    unfold Vfprintf.savedFormat; rw [hVfBase]; exact bv_sub_add_pp _ 3992 16 (by decide)
  have hVfCp : Vfprintf.copy vf = (mainBase entry + 968) - BitVec.ofNat 64 3952 := by
    unfold Vfprintf.copy; rw [hVfBase]; exact bv_sub_add_pp _ 3992 40 (by decide)
  have hVfCp16 : Vfprintf.copy vf + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3936 := by
    rw [hVfCp]; exact bv_sub_add_pp _ 3952 16 (by decide)
  have hVfB56 : Vfprintf.base vf + 56 = (mainBase entry + 968) - BitVec.ofNat 64 3936 := by
    rw [hVfBase]; exact bv_sub_add_pp _ 3992 56 (by decide)
  have hSa8 : Print.saveArea pCall + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
    change StackWords.slot pCall (23 : Print.Slot) + 8 = _
    unfold StackWords.slot; rw [hPRsp, bv_sub_sub_pp]; exact bv_sub_add_pp _ (3360 + 8 * 23) 8 (by decide)
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := by rw [hVfSf]; exact p.window.at_ (by decide : 3976 ≤ 32712)
  have cpNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by rw [hVfCp]; exact p.window.at_ (by decide : 3952 ≤ 32712)
  have cp16Nat : (Vfprintf.copy vf + 16).toNat = (mainBase entry + 968).toNat - 3936 := by rw [hVfCp16]; exact p.window.at_ (by decide : 3936 ≤ 32712)
  have errNat : (Vfprintf.errSlot vf).toNat = (mainBase entry + 968).toNat - 3980 := by rw [hVfErr]; exact p.window.at_ (by decide : 3980 ≤ 32712)
  have csNat : (Vfprintf.coreSlot vf).toNat = (mainBase entry + 968).toNat - 4000 := by rw [hVfCs]; exact p.window.at_ (by decide : 4000 ≤ 32712)
  have sa8Nat : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by rw [hSa8]; exact p.window.at_ (by decide : 3536 ≤ 32712)
  have hDryWrB := vfDryWrites_bounds pVf hVfRsp
  obtain ⟨foot, sf, gp, base, slot⟩ := vfDryMem_facts pVf hDryRoom hVfRsp hPRsp hVfRetLow arrived.child.varargs hGpVf hBaseVf hSlotVf
  have hDryMemVals := And.intro foot (And.intro sf (And.intro gp (And.intro base (slot.trans hPieceArg))))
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
      memLoad checked.store (Print.saveArea pCall + 8) 64 = ptr ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem checked.store ∧
      checked.store.current = vf.mem.current ∧
      checked.store.currentSpace? = some sp ∧
      checked.store.fileSystem = pCall.mem.fileSystem ∧
      checked.store.tasks = vf.mem.tasks ∧
      checked.store.currentProcess? = pCall.mem.currentProcess? := by
    intro d childD dMem checked hDry
    have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 := childD.sp.trans hVfCs
    have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
    obtain ⟨pD, stdioD, inputD, spentD, loadLoD, _⟩ :=
      afterStackLocalWrites_pp pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDryWrB.1 w hw).1, by have := (hDryWrB.1 w hw).2; omega⟩)
    obtain ⟨sbkD, spD, fsD, procD⟩ := sbk_of_stackWrites_pp pVf hDFr (fun w hw => ⟨(hDryWrB.1 w hw).1, by have := (hDryWrB.1 w hw).2; omega⟩)
    have hCbEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by unfold coreBase; rw [hDRsp]; exact bv_sub_sub_pp _ 4000 328
    have hCbNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by rw [hCbEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
    have hChkFr := hDry.2.2.2
    obtain ⟨pChk, stdioChk, inputChk, spentChk, loadLoChk, _⟩ :=
      afterStackLocalWrites_pp pD stdioD inputD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨sbkChk, spChk, fsChk, procChk⟩ := sbk_of_stackWrites_pp pD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨footD, sfD, gpD, baseD, slotD⟩ := hDryMemVals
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
        unfold StackWords.slot; rw [hVfRsp, bv_sub_sub_pp]; exact pD.window.at_ (by omega)
      exact pD.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have hCurChk : checked.store.current = vf.mem.current := by
      obtain ⟨_, e1⟩ := hDFr.eq; obtain ⟨_, e2⟩ := hChkFr.eq; rw [e2, e1]
    have hTasksChk : checked.store.tasks = vf.mem.tasks := by
      obtain ⟨_, e1⟩ := hDFr.eq; obtain ⟨_, e2⟩ := hChkFr.eq; rw [e2, e1]
    have hF32 : field checked.store stdout 32 64 = field pCall.mem stdout 32 64 := by
      have eq1 : field checked.store stdout 32 64 = field d.mem stdout 32 64 := loadLoChk _ _ (by decide)
      have eq2 : field d.mem stdout 32 64 = field vf.mem stdout 32 64 := loadLoD _ _ (by decide)
      have eq3 : field vf.mem stdout 32 64 = field pCall.mem stdout 32 64 := by
        have hOut32 : (stdout + 32#64).toNat + 8 ≤ 0x419000 := by decide
        apply hVfFr.load (by decide); intro w hw
        exact p.window.injective.apart (by decide) (by have := (pWrB w hw).2; omega) (.inl (by have := (pWrB w hw).1; dsimp only; omega))
      exact eq1.trans (eq2.trans eq3)
    exact ⟨pChk, stdioChk, inputChk, spentChk.trans (spentD.trans spentVf), hF32, footChk,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans sfD,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans gpD,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans baseD,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans slotD,
      (sbkVf.trans sbkD).trans sbkChk, hCurChk, spChk.trans (spD.trans hVfSp), fsChk.trans (fsD.trans fsVf), hTasksChk,
      procChk.trans (procD.trans procVf)⟩
  -- Render-memory setup (`Vfprintf.renderMem`)
  -- Build `fmtCtx` and `pCtx`
  let rCtx : Call → EmitContext (formatterSink l) Fwritex.stdoutWriterSpecFull := fun actual =>
    ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
     PieceCorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
     stdoutWriterChoiceFull l sp 32⟩
  let fmtCtx : Vfprintf.FormatContext (Musl.Fmt.Print.drySpec .piece)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece) :=
    ⟨vf, id, rCtx, 1244, 1856⟩
  let pCtx : Print.Context (Vfprintf.bufferedSpecWithTimers (dry := Musl.Fmt.Print.drySpec .piece) l.initial l.tid (fun _ => 1244)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece) first) :=
    ⟨pCall, vf, fmtCtx⟩
  have hRenderPost : ∀ {actual mid rs},
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece).post
        (rCtx actual) mid rs →
      actual.Returns mid ∧ ChatPersistent l entry mid.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mid.store } ∧
      PipeInputWindow l { l.initial with external := mid.store } remaining ∧
      Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l actual.mem + bs.length ∧
      (∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte mid.store x = memByte actual.mem x) ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem mid.store ∧
      mid.store.currentSpace? = actual.mem.currentSpace? ∧
      mid.store.fileSystem = actual.mem.fileSystem ∧
      ReachableTimersQuiet { l.initial with external := mid.store } l.tid ∧
      Public.history.holds rs ∧
      mid.store.current = some l.tid ∧
      TaskAlone mid.store l.tid ∧
      mid.store.currentProcess? = actual.mem.currentProcess? := by
    intro actual mid rs ⟨k, elapsed, end_, resK, quietM, _, trace⟩
    obtain ⟨pK, stdioK, inputK, spentK, abK, sbkK, curK, spK, fsK, aloneK, procK⟩ := resK
    exact ⟨end_.1, pK.afterTimers elapsed, Loop.stdioAfterTimers stdioK elapsed,
      Guide.windowAfterTimers elapsed inputK, by rw [Guide.spentAfterTimers l elapsed]; exact spentK,
      fun x hge hlt hd => (memByte_afterTimers_pp elapsed x).trans (abK x hge hlt hd),
      sbkK.trans (fun x _ _ _ _ _ => memByte_afterTimers_pp elapsed x),
      elapsed.memory.1.trans spK, (fs_afterTimers_pp elapsed).trans fsK, quietM, returnTraceFull_replyRule trace,
      (current_afterTimers_pp elapsed).trans curK, taskAlone_afterTimers_pp elapsed aloneK,
      (currentProcess_afterTimers_pw elapsed).trans procK⟩
  -- `Vfprintf.TimedFormatRoom`
  have hRoom : Vfprintf.TimedFormatRoom l.initial l.tid (fun _ => 1244) fmtCtx first := by
    refine ⟨⟨hDryRoom, ?_, fun _ _ _ _ _ h => h.1⟩, fun _ _ _ _ => Nat.le_refl _, ?_, ?_⟩
    · intro d childD dMem _
      have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 := childD.sp.trans hVfCs
      have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
      obtain ⟨pD, _, _, _, _, _⟩ :=
        afterStackLocalWrites_pp pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDryWrB.1 w hw).1, by have := (hDryWrB.1 w hw).2; omega⟩)
      have hCbEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by unfold coreBase; rw [hDRsp]; exact bv_sub_sub_pp _ 4000 328
      have hCbNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by rw [hCbEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
      have hDryMem : DryMemory .piece d := by
        have hCstr := pieceFormatCString pD.rodata
        have tbl := pointerTableLoads_pp pD.rodata
        have hFmtLen : (PrintTemplate.piece.bytes.length + 1) = 3 := by decide +kernel
        have hPcHi : (0x41309d : BitVec 64).toNat + 3 ≤ 0x419000 := by decide
        refine ⟨by rw [hCbEq]; exact regionAt_of_window_pp pD.window (k := 4328) (n := 336) (by decide) (by decide),
          ⟨(childD.format.trans hVfFmt) ▸ hCstr, by rw [childD.format.trans hVfFmt, hFmtLen]; exact pD.window.injective.apart (by decide) (by omega) (.inl (by dsimp only; omega))⟩, ?_⟩
        change DryTable d (coreBase d) .pointer
        refine ⟨⟨tbl.1, tbl.2.1.trans (Musl.Fmt.Print.tableValues .pointer).1.symm, ?_⟩⟩
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        have hSw : (stateWord .pointer).addr.toNat + (stateWord .pointer).size ≤ 0x419000 := by decide +kernel
        exact pD.window.injective.apart (Nat.le_trans hSw (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
      have dRet : d.Returnable := by
        refine ⟨by rw [hDRsp]; exact pD.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change d.ret.toNat < Memory.userLimit
        rw [Vfprintf.dryGuard hDryRoom childD dMem]; decide
      exact ⟨⟨rfl, rfl⟩, dRet, childD.file, hDryMem⟩
    · intro d childD dMem _ checked hDry
      obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, _, curChk, _, _, tasksChk, _⟩ :=
        dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
      obtain ⟨bufRoom, _⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
      exact ⟨by rw [hDry.2.1]; decide, bufRoom, curChk, tasksChk⟩
    · intro d childD dMem _ checked hDry actual childA _ aMem arrA
      obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, footChk, sfChk, gpChk, baseChk, slotChk, sbkChk, curChk, spChk, _, tasksChk, _⟩ :=
        dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
      obtain ⟨bufRoom, pAct, stdioAct, inputAct, spentAct, clearAct, errAct, abAct, sbkAct, curAct, spAct, _⟩ :=
        afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
      obtain ⟨_,renderStores⟩ := Vfprintf.renderFrame first vf checked.store
      have tasksAct : (Vfprintf.renderMem first vf checked.store).tasks = checked.store.tasks := by
        obtain ⟨_,eq⟩ := renderStores.eq
        rw [eq]
      rw [← aMem] at pAct stdioAct inputAct spentAct clearAct errAct abAct sbkAct curAct spAct tasksAct
      have hARsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 := childA.sp.trans hVfCs
      have hANat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by rw [hARsp]; exact pAct.window.at_ (by decide : 4000 ≤ 32712)
      have hAFs : word actual.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst childA.ctrl
        simpa [word, savedControls] using hEq.trans hVfFs
      have hADf : (actual.args[22]'(by decide)).get 1 = 0 := by
        obtain ⟨sA, tA, uA, nA, entVf, entCore, stepsA⟩ := arrA
        have dfEq := Output.Direction.toChild entVf entCore stepsA
        obtain ⟨tP, uP, entP, entVf', stepsP⟩ := arrived.path
        have dfP := Output.Direction.toChild entP entVf' stepsP
        have h1 : actual.args[22] = pCall.args[22] := dfEq.trans dfP
        rw [h1]; exact hDf
      have hARet : actual.Returnable := by
        refine ⟨by rw [hARsp]; exact pAct.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change actual.ret.toNat < Memory.userLimit
        rw [Vfprintf.outputGuard .buffered childA aMem bufRoom.link]; decide
      have hGpA : memLoad actual.mem (Vfprintf.copy vf) 32 = 8 :=
        (load_from_above_pp abAct (by change _ + 4 ≤ _; omega) (by omega)).trans gpChk
      have hBaseA : memLoad actual.mem (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall :=
        (load_from_above_pp abAct (by change _ + 8 ≤ _; omega) (by omega)).trans baseChk
      have hSlotA : memLoad actual.mem (Print.saveArea pCall + 8) 64 = ptr :=
        (load_from_above_pp abAct (by change _ + 8 ≤ _; omega) (by omega)).trans slotChk
      have hPtrCstrA : CString actual.mem ptr bs :=
        cstring_of_sbk hPtrCstr hPtrAway (sbkChk.trans sbkAct) (spAct.trans (spChk.trans hSp.symm))
      have hSize : (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece).size
          (rCtx actual) ≤ 1856 := by
        dsimp only [rCtx, Musl.Fmt.Print.emitSpecWithTimers, Musl.Fmt.Print.emitSpec, stdoutWriterChoiceFull,
          Musl.Fmt.Print.itemCost, Musl.Fmt.Print.Operand.scanCost, Musl.Fmt.Print.Item.chunks,
          Musl.Fmt.Print.Operand.output, stringOutput, Musl.Fmt.Print.OutputPlan.chunks]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change 32 + (24 + (1400 + 9 * bs.length + 108)) + 3 ≤ 1856
        omega
      refine ⟨hSize, ⟨⟨rfl, rfl⟩, ?_, fun k hk => reachableTimersQuiet_pp hk.1 hk.2.2.2.2.2.2.1⟩, ?_⟩
      · exact pieceEmitEntryFull pAct stdioAct inputAct
          (curAct.trans (curChk.trans curVf))
          (by intro u' tk' hu'; change actual.mem.tasks.get? u' = some tk' at hu'; rw [tasksAct, tasksChk] at hu'; exact hAloneVf u' tk' hu')
          (spAct.trans spChk)
          (childA.file.trans hVfStream) (childA.format.trans hVfFmt) childA.copied hAFs hADf hARet
          clearAct hVfRsp hPRsp hARsp hGpA hBaseA hSlotA hPtrNe0 hPtrCstrA hPtrAway hLen (by decide)
          (by rw [spentAct, spentChk]; exact hBudget)
      · intro mid rs hPostM
        obtain ⟨abiM, pM, stdioM, _, _, abM, _, _, _, hQuietM, _, _, _⟩ := hRenderPost hPostM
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
              unfold StackWords.slot; rw [hVfRsp]; exact bv_sub_sub_pp _ 3584 (8 * i.val)
            rw [sEq]; exact pM.window.readAt (k := 3584 + 8 * i.val) (n := 8) (by omega) (by omega)),
            fun i hi => ?_, hVfRetLow⟩
          have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
            unfold StackWords.slot; rw [hVfRsp, bv_sub_sub_pp]; exact pM.window.at_ (by omega)
          have eqR : memLoad (Vfprintf.restored vf mid.store) (StackWords.slot vf i) 64 = memLoad mid.store (StackWords.slot vf i) 64 := by
            apply hRestFr.load (a := StackWords.slot vf i) (n := 64) (by omega)
            intro w hw; obtain rfl := List.mem_singleton.mp hw
            exact pM.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
          have eqM : memLoad mid.store (StackWords.slot vf i) 64 = memLoad actual.mem (StackWords.slot vf i) 64 := by
            apply memLoad_congr; intro j hj
            have addr := toNat_add_ofNat (by omega : (StackWords.slot vf i).toNat + 8 ≤ Memory.userLimit) (by omega : j < 8)
            exact abM (StackWords.slot vf i + BitVec.ofNat 64 j) (by omega) (by omega) (.inr (by dsimp only; omega))
          have eqA : memLoad actual.mem (StackWords.slot vf i) 64 = memLoad checked.store (StackWords.slot vf i) 64 :=
            load_from_above_pp abAct (by change _ + 8 ≤ _; omega) (by omega)
          exact eqR.trans (eqM.trans (eqA.trans (footChk.value i hi)))
        exact ⟨abiM, ⟨hVfStream ▸ pM.stdoutAccess stdioM.staticOut,
          by rw [hVfErr]; exact pM.window.readAt (k := 3980) (n := 4) (by decide) (by decide),
          hFootRest⟩, hErrMid, hQuietM⟩
  have pre : (piecePrintfSpec l first).pre pCtx pCall.args pCall.mem := by
    refine ⟨⟨rfl, rfl⟩, hEntry, arrived, ⟨⟨rfl, rfl⟩, hRoom⟩, ?_⟩
    intro midVf rs ⟨abiVf, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩
    obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, sbkChk, _, _, _, _⟩ := dryPostFacts d childD dMem checked hDry
    have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
    obtain ⟨_, _, _, _, _, _, _, _, sbkAct, _, _, _⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
    rw [← aMem] at sbkAct
    obtain ⟨_, pMid, stdioMid, inputMid, _, _, sbkMid, _, _, _, _, _, _⟩ := hRenderPost hPostM
    have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by
      unfold Vfprintf.restored; rw [hVfStream]; exact KeptBytes.store ..
    have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
      StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have sbkVfOut : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem midVf.store :=
      ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimers_pp elapsedVf x)
    have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
        (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
      rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48_pp _ _
    have pR := (afterStdoutFlags_pp pMid stdioMid inputMid _ hRestMask).1
    have hRestEq : Vfprintf.restored vf mid.store =
        memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
      unfold Vfprintf.restored; rw [hVfStream]
    have pVfOut : ChatPersistent l entry midVf.store := (hRestEq.symm ▸ pR).afterTimers elapsedVf
    have hAb := sbkVfOut.above p (by omega)
    refine ⟨abiVf, by rw [hPRsp]; exact pVfOut.window.readAt (k := 3360) (n := 8) (by decide) (by decide), ?_⟩
    dsimp only [pCtx]
    exact load_from_above_pp (fun x hge hlt => hAb x (by omega) hlt) (by omega) (by omega)
  obtain ⟨actual, route⟩ := renderPrefix (a := pCtx) arrived (show fmtCtx.caller.Holds vf.args vf.mem from ⟨rfl,rfl⟩)
    (Musl.Fmt.Print.dryWithin .piece) hRoom
  obtain ⟨d,checked,childD,dMem,_,hDry,aMem,_⟩ := route.dryAndFooter
  obtain ⟨_,_,_,_,_,childA,_,_,_⟩ := route.active
  obtain ⟨pChk,stdioChk,inputChk,_,f32Eq,_,sfChk,_⟩ := dryPostFacts d childD dMem checked hDry
  have oriented : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
  obtain ⟨_,pAct,stdioAct,_⟩ := afterRenderMem first pChk stdioChk inputChk oriented hVfStream hVfRsp sfChk
  rw [← aMem] at pAct stdioAct
  have window := WriterWindow.ofEntry pAct stdioAct (childA.sp.trans hVfCs)
  apply runReadyPrintf (a := pCtx) pure rfl pre route (emitCoreDirectionFull l .piece)
    (renderer (a := rCtx actual) (sp := sp) window (childA.file.trans hVfStream) (childA.copied.trans hVfCp) rfl rfl route.ready)
  intro o rs ⟨⟨abiP, midVf, _, hPostVf, _, elapsedP⟩, dfP⟩ taskO
  obtain ⟨_, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩ := hPostVf
  obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, _, sfChk, _, _, _, sbkChk, _, spChk, fsChk, _, procChk⟩ :=
    dryPostFacts d childD dMem checked hDry
  have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
  obtain ⟨_, _, _, _, spentAct, _, _, _, sbkAct, _, spAct, fsAct⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
  rw [← aMem] at spentAct sbkAct spAct fsAct
  obtain ⟨_, pMid, stdioMid, inputMid, spentMid, _, sbkMid, spMid, fsMid, _, hHist, curMid, aloneMid, procMid⟩ := hRenderPost hPostM
  have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
      (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
    rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48_pp _ _
  obtain ⟨pR, stdioR, inputR, spentR, _⟩ := afterStdoutFlags_pp pMid stdioMid inputMid _ hRestMask
  have hRestEq : Vfprintf.restored vf mid.store =
      memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
    unfold Vfprintf.restored; rw [hVfStream]
  rw [← hRestEq] at pR stdioR inputR spentR
  have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by rw [hRestEq]; exact KeptBytes.store ..
  have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
    StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
  have hElapsedAll : TimersExpired (Vfprintf.restored vf mid.store) o.store := timersExpired_trans_pp elapsedVf elapsedP
  have spO : o.store.currentSpace? = pCall.mem.currentSpace? := by
    obtain ⟨_, eqR⟩ := kRest.eq
    exact hElapsedAll.memory.1.trans ((by rw [eqR]; rfl : (Vfprintf.restored vf mid.store).currentSpace? = mid.store.currentSpace?).trans
      (spMid.trans (spAct.trans (spChk.trans hSp.symm))))
  have fsO : o.store.fileSystem = pCall.mem.fileSystem := by
    obtain ⟨_, eqR⟩ := kRest.eq
    exact (fs_afterTimers_pp hElapsedAll).trans ((by rw [eqR] : (Vfprintf.restored vf mid.store).fileSystem = mid.store.fileSystem).trans
      (fsMid.trans (fsAct.trans fsChk)))
  exact ⟨abiP, dfP, hHist, pR.afterTimers hElapsedAll, Loop.stdioAfterTimers stdioR hElapsedAll,
    Guide.windowAfterTimers hElapsedAll inputR,
    taskO, by rw [Guide.spentAfterTimers l hElapsedAll, spentR]; rw [spentAct, spentChk] at spentMid; exact spentMid,
    ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimers_pp hElapsedAll x),
    spO, fsO⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
