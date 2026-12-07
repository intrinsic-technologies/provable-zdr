import ProvableZdr.Llama2c.BuildTokenizer.Machine.Loop
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FcloseReturn
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs
open Mallocng ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Build
open Musl.Stdio
open ProvableZdr.Spec

theorem terminalBackSlot
    {FileState : List Decision → HeapState → KernelState → Musl.Stdio.Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry finish : List Decision} {J K : HeapState}
    {fp : Musl.Stdio.Ptr} {s : KernelState}
    (head : LoopHead FileState FrameState l entry finish 32000 J fp)
    (closed : heapCallsClosed l finish)
    (freeCharge : ∀ (J' : HeapState) fixed encodes,
      Receipts l finish J' fixed encodes → ∃ r, Budget.CallCharge none r J J')
    (objects : Tokenized l K s (reg s .rsp)) :
    TokenizerBackSlot l finish K s := by
  exact ⟨objects, closed, head.dataPagesBound⟩

theorem terminalCutExtra
    {FileState : List Decision → HeapState → KernelState → Musl.Stdio.Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry finish : List Decision} {J K : HeapState}
    {fp : Musl.Stdio.Ptr} {s : KernelState}
    (head : LoopHead FileState FrameState l entry finish 32000 J fp)
    (closed : heapCallsClosed l finish)
    (freeCharge : ∀ (J' : HeapState) fixed encodes,
      Receipts l finish J' fixed encodes → ∃ r, Budget.CallCharge none r J J')
    (objects : Tokenized l K s (reg s .rsp)) :
    Concrete.CutExtra .tokenizerBack l finish K s :=
  terminalBackSlot head closed freeCharge objects

theorem fcloseResumeToRow
    {l : Launch} {rowDs call : List Decision}
    {I : List Decision → State Img.image → Prop}
    {suffix : Nat} {outer : List (Frame KernelData)} {a : Fclose.Context}
    {siteEntry : KernelState} {H : HeapState}
    (start : CutState l .tokenizer rowDs H)
    (pc : a.caller.ret = 0x4044db) (head : a.head = Fclose.fp a.caller)
    (nextFile : a.next = 0)
    (normal : ∀ {p : List Decision} {y : State Img.image}, I p y →
      (Ladder.trace Spec.P l.initial (call ++ p)).ending = .exhausted)
    (next : ∀ p i y (out : Fclose.Out) rs,
      I (p++[.run i]) y →
      Agrees Img.instrs.lifting y →
      Running y l.tid (Build.block 21 Img.Fn.build_tokenizer.b21 out.values out.store outer) →
      OnlyTask y.machine l.tid → Fclose.Timer.Outcome a l.tid out rs →
      NativeReplies l call (call++p) rs →
      let finish := (call++p)++[.run i]
      atPrefix l finish = y.machine → out.store = y.machine.external →
      memLoad y.machine.external ListAdd.head 64 = 0 →
      ∃ J, RowReturn l .tokenizer siteEntry rowDs finish J ∧ PipeFrame l y.machine) :
    IndexedResume l Img.instrs .tokenizerBack (RowStop l .tokenizer siteEntry) call call I
      (Fclose.Timer.spec l.tid) a
      (Build.frames 21 0x4044db outer) suffix := by
  apply fcloseThen pc head nextFile
  intro p i y out rs inv agree run only outcome history finish exhausted atY store nextHead
  obtain ⟨J,rowRet,pipe⟩ := next p i y out rs inv agree run only outcome history atY store nextHead
  exact rowRet.finishAt start exhausted atY pipe

theorem fcloseToRow
    {l : Launch} {rowDs call : List Decision}
    {siteEntry : KernelState}
    {F : CallerFrame l Img.instrs (RowStop l .tokenizer siteEntry)}
    {I : List Decision → State Img.image → Prop}
    {suffix : Nat} {outer : List (Frame KernelData)} {a : Fclose.Context}
    {x : State Img.image} {t : Thread KernelData}
    {H : HeapState} (start : CutState l .tokenizer rowDs H)
    (pc : a.caller.ret = 0x4044db) (fileHead : a.head = Fclose.fp a.caller)
    (nextFile : a.next = 0)
    (heap : HeapContracts Img.image (FileHeap.rule l.tid))
    (handoff : NativeHandoff l Img.instrs .tokenizerBack (RowStop l .tokenizer siteEntry) call F I
      (NativeEnd l Img.instrs (Fclose.Timer.spec l.tid) a
        (Build.frames 21 0x4044db outer)))
    (ready : Fclose.Timer.Ready a)
    (mem : a.caller.mem = x.machine.external)
    (entered : Thread.enterFn Img.image "fclose" a.caller.args x.machine.external
      (Build.frames 21 0x4044db outer) = some t)
    (normal : ∀ {p : List Decision} {y : State Img.image}, I p y →
      (Ladder.trace Spec.P l.initial (call ++ p)).ending = .exhausted)
    (next : ∀ p i y (out : Fclose.Out) rs,
      I (p++[.run i]) y →
      Agrees Img.instrs.lifting y →
      Running y l.tid (Build.block 21 Img.Fn.build_tokenizer.b21 out.values out.store outer) →
      OnlyTask y.machine l.tid → Fclose.Timer.Outcome a l.tid out rs →
      NativeReplies l call (call++p) rs →
      let finish := (call++p)++[.run i]
      atPrefix l finish = y.machine → out.store = y.machine.external →
      memLoad y.machine.external ListAdd.head 64 = 0 →
      ∃ J, RowReturn l .tokenizer siteEntry rowDs finish J ∧ PipeFrame l y.machine)
    (live : (Ladder.trace Spec.P l.initial (call ++ [])).ending = .exhausted)
    (atX : atPrefix l call = x.machine)
    (inv : I [] x) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget ≤ suffix) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer siteEntry) call x.machine
      (suffix + 1 + callsBudget Img.image "fclose" (Fclose.Timer.spec l.tid) 0) := by
  let resume := fcloseResumeToRow (rowDs:=rowDs) (call:=call)
    (I:=I) (suffix:=suffix) (outer:=outer) (siteEntry:=siteEntry) start
    pc fileHead nextFile normal next
  have atX' : atPrefix l (call ++ []) = x.machine := by simpa only [List.append_nil] using atX
  have resume' : IndexedResume l Img.instrs .tokenizerBack
      (RowStop l .tokenizer siteEntry) call (call ++ []) I
      (Fclose.Timer.spec l.tid) a (Build.frames 21 0x4044db outer) suffix := by
    simpa only [List.append_nil] using resume
  have result := fcloseToCut heap handoff ready mem entered live atX' inv ag run alone room resume'
  simpa only [List.append_nil] using result

end ProvableZdr.Llama2c.BuildTokenizer.Machine
