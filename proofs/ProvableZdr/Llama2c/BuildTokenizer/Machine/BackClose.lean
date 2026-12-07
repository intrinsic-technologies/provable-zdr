import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileClosure
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Back
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainClose
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFcloseReady
import ProvableZdr.Llama2c.ReadCheckpoint.CloseSite
import ProvableZdr.Mallocng.Public.Contract

/-! Back-half discharge and scoped `fclose` adapter for the `build_tokenizer` row.

    - Discharges the native `fclose` timer contract (`fcloseTimerContract`)
      against `Malloc.Public.heapContracts (FileHeap.rule tid)`.
    - Discharges `Fclose.Timer.Ready` at the tokenizer `fclose` entry
      (`tokFcloseTimerReady`) via `Build.consumedAtEnd` and
      `Llama2c.ReadCheckpoint.TimerReader.fcloseReady` (timer-aware, no `NoArmedTimer`).
    - Upgrades `Back.fcloseToRow` from unscoped `NativeHandoff` to
      `Stdio.Interior.ScopedStdioInterior` (`scopedFcloseToRow`).
    - Generalizes `terminalBackSlot` / `terminalCutExtra` to a
      post-`fclose` finish prefix (`terminalBackSlotAt` / `terminalCutExtraAt`)
      via `PieceAccount.pagesAfterFree`.
-/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls
open Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Build
open ProvableZdr.Llama2c.Musl.Stdio.Interior

/-- Discharged native `fclose` timer contract under `FileHeap.rule tid`. -/
theorem fcloseTimerContract (tid : Tid) :
    SatisfiesCalls Img.image "fclose" (Fclose.Timer.spec tid) :=
  Fclose.Timer.contract (Malloc.Public.heapContracts (FileHeap.rule tid))

/-- The concrete `Fclose.Context` at `build_tokenizer`'s `fclose(fp)` call. -/
noncomputable def tokFcloseContext (l : Launch) (c : Call) (H : HeapState) : Fclose.Context :=
  ⟨c, .tokenizer, l.ports.tokenizer, heapEnv l, H, 0x418078,
    Llama2c.ReadCheckpoint.closeKeep c.rsp 1112, 0, 0, Fclose.fp c⟩

private theorem tokCloseStaticMem {rsp : Ptr} {x : Range} (hx : x ∈ FileHeap.staticRanges) :
    x ∈ Llama2c.ReadCheckpoint.closeKeep rsp 1112 :=
  List.mem_append_left _ (List.mem_append_left _ hx)

private theorem tokCloseSlotMem {c : Call} (i : Fflush.Slot) (hi : i.val ≤ 3) :
    (StackWords.slot c i, 8) ∈ Llama2c.ReadCheckpoint.closeKeep c.rsp 1112 := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩

private theorem tokCloseKeepScratch {c : Call} (w : Window c.mem c.rsp 2208 1112)
    (high : 0x419000 ≤ c.rsp.toNat - 2208) {x : Range}
    (hx : x ∈ Llama2c.ReadCheckpoint.closeKeep c.rsp 1112) :
    NumDisjoint x (c.rsp - BitVec.ofNat 64 (32 + freeScratch), freeScratch) := by
  have h2208 : (32 + freeScratch : Nat) = 2208 := by unfold freeScratch; decide
  rw [h2208]
  have base := w.at_ (k := 2208) (Nat.le_refl _)
  have low := w.low
  unfold Llama2c.ReadCheckpoint.closeKeep at hx
  unfold NumDisjoint freeScratch
  dsimp only
  rw [base]
  rcases List.mem_append.mp hx with earlier | stack
  · rcases List.mem_append.mp earlier with fixed | other
    · have lim : ∀ r ∈ FileHeap.staticRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
      exact .inl (Nat.le_trans (lim _ fixed) high)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
      rcases other with rfl | rfl
      · exact .inl (Nat.le_trans (by decide) high)
      · exact .inr (by dsimp; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp stack
    have small := List.mem_range.mp hi
    dsimp only
    rw [w.at_ (k := 8 * i) (by omega)]
    omega

/-- **Discharged timer-aware `fclose` precondition at record 32,000:**
    constructs `Fclose.Timer.Ready (tokFcloseContext l c J)` directly from
    `StdioLayout`, `HeapHere`, `PipeStdioInv`, and the exhausted tokenizer file
    cursor (`Build.consumedAtEnd`), with no `NoArmedTimer` assumption. -/
theorem tokFcloseTimerReady {l : Launch} {c : Call} {J : HeapState} {s : KernelState}
    (geo : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 c.rsp 2208 1112)
    (heap : HeapHere (heapEnv l) J 0x418078 (Llama2c.ReadCheckpoint.closeKeep c.rsp 1112) c.mem c.rsp 2208 1112)
    (stdio : PipeStdioInv l (FileHeap.owns J) [⟨Fclose.fp c, .tokenizer⟩] s)
    (memEq : s.external = c.mem)
    (cursor : ∃ left, File.Cursor c.mem (Fclose.fp c) l.ports.tokenizer
      Spec.Llama2c.tokBytes.toList (Build.filePos 32000) left)
    (ret : c.Returnable) (align : c.rsp.toNat % 16 = 8)
    (fs : word c.args 53 = 0x418078) (df : c.args[22].get 1 = 0) :
    Fclose.Timer.Ready (tokFcloseContext l c J) := by
  obtain ⟨_, own, rep, fd⟩ := stdio.heapFiles ⟨Fclose.fp c, .tokenizer⟩ List.mem_cons_self
  rw [memEq] at own rep fd
  have links := stdio.links
  rw [memEq] at links
  change memLoad c.mem ListAdd.head 64 = Fclose.fp c ∧
    field c.mem (Fclose.fp c) 104 64 = 0 ∧ field c.mem (Fclose.fp c) 112 64 = 0 at links
  have lh := stdio.listHead; rw [memEq] at lh
  have nl := stdio.needLocks; rw [memEq] at nl
  have ll := stdio.listLock; rw [memEq] at ll
  obtain ⟨_, cur⟩ := cursor
  have read : Fflush.consumed c.mem (Fclose.fp c) := (Build.consumedAtEnd cur).2
  have limits : ∀ x ∈ listGlobals,
      dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ dataBase + dataLen := by
    decide +kernel
  have frame : FcloseFrame c .tokenizer 2208 1112 :=
    ⟨heap.window, by decide, by decide, rep, geo.fileOut heap.inv own rep heap.window,
      ret, read, .inr rfl⟩
  have list : FcloseList c 2208 1112 :=
    ⟨links.2.1, links.2.2, lh.1, lh.2, links.1, nl.1, nl.2, ll.1, ll.2,
      fun x hx => geo.dataOut (limits x hx).2,
      fun x hx => Llama2c.ReadCheckpoint.StdioLayout.fileApart heap.inv own
        (dataForeign geo.data (limits x hx).1 (limits x hx).2)⟩
  have heapFacts : FcloseHeapFacts (tokFcloseContext l c J) 2208 1112 :=
    ⟨heap, by decide, geo.codeEq, fs, align, geo.errnoOut, df, own,
      geo.tpFile heap.inv own, geo.headSafe heap.inv,
      fun _ hx => tokCloseKeepScratch heap.window geo.stackBase hx,
      fun i hi => by
        change FileHeap.Foreign (heapEnv l) (StackWords.slot c i) 8
        rw [Window.slot_eq c rfl i]
        exact heap.window.foreignAt geo.stackForeign (by omega) (by omega),
      tokCloseSlotMem,
      tokCloseStaticMem (by decide)⟩
  exact Llama2c.ReadCheckpoint.TimerReader.fcloseReady (below := 2208) (above := 1112)
    frame list heapFacts fd rfl rfl rfl

/-- Post-`fclose` `TokenizerBackSlot` discharged from the terminal `LoopHead`
    at `ds`, `heapCallsClosed` at `finish`, the `free(FILE)` call-charge
    transport (`PieceAccount.pagesAfterFree`), and `Tokenized` objects. -/
theorem terminalBackSlotAt
    {FileState : List Decision → HeapState → KernelState → Musl.Stdio.Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry ds finish : List Decision} {J K : HeapState}
    {fp : Musl.Stdio.Ptr} {s : KernelState}
    (head : LoopHead FileState FrameState l entry ds 32000 J fp)
    (closed : heapCallsClosed l finish)
    (freeCharge : ∀ (J' : HeapState) fixed encodes,
      Receipts l finish J' fixed encodes → ∃ r, Budget.CallCharge none r J J')
    (objects : Tokenized l K s (reg s .rsp)) :
    TokenizerBackSlot l finish K s := by
  refine ⟨objects, closed, ?_⟩
  intro J' fixed encodes history
  obtain ⟨r, charge⟩ := freeCharge J' fixed encodes history
  exact head.account.pagesAfterFree (by decide) charge

/-- Post-`fclose` `CutExtra .tokenizerBack` discharged via `terminalBackSlotAt`. -/
theorem terminalCutExtraAt
    {FileState : List Decision → HeapState → KernelState → Musl.Stdio.Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry ds finish : List Decision} {J K : HeapState}
    {fp : Musl.Stdio.Ptr} {s : KernelState}
    (head : LoopHead FileState FrameState l entry ds 32000 J fp)
    (closed : heapCallsClosed l finish)
    (freeCharge : ∀ (J' : HeapState) fixed encodes,
      Receipts l finish J' fixed encodes → ∃ r, Budget.CallCharge none r J J')
    (objects : Tokenized l K s (reg s .rsp)) :
    Concrete.CutExtra .tokenizerBack l finish K s :=
  terminalBackSlotAt head closed freeCharge objects

/-- Cost of playing `fclose` and its post-RET epilogue suffix. -/
noncomputable def fcloseRowCost (l : Launch) (suffix : Nat) : Nat :=
  suffix + 1 + callsBudget Img.image "fclose" (Fclose.Timer.spec l.tid) 0

/-- **Scoped `fclose`-to-row bridge:** upgrades `Back.fcloseToRow` from
    unscoped `NativeHandoff` to `Musl.Stdio.Interior.ScopedStdioInterior`
    (instantiated over `tokFileClosure` or any registered closure `C` containing
    `"fclose"`), discharging `HeapContracts` via `fcloseTimerContract l.tid`. -/
theorem scopedFcloseToRow
    {C : Musl.Stdio.Interior.Closure} {readCase : Prop}
    {l : Launch} {entry call : List Decision} {H₀ J : HeapState}
    {budget suffix : Nat} {outer : List (Frame KernelData)} {a : Fclose.Context}
    {x : State Img.image} {t : Thread KernelData}
    (stdio : TokScopedStdioFor C readCase l entry H₀ budget)
    (member : "fclose" ∈ C.names.names)
    (pc : a.caller.ret = 0x4044db) (fileHead : a.head = Fclose.fp a.caller)
    (nextFile : a.next = 0)
    (ready : Fclose.Timer.Ready a)
    (mem : a.caller.mem = x.machine.external)
    (entered : Thread.enterFn Img.image "fclose" a.caller.args x.machine.external
      (Build.frames 21 0x4044db outer) = some t)
    (ex : (Ladder.trace P l.initial call).ending = .exhausted)
    (atX : atPrefix l call = x.machine)
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (frame : TokFrame l entry H₀ call J x.machine 80)
    (heapAt : HeapAt l call J) (phys : AllocatorReplies.PhysicalFacts l x.machine)
    (room : budget ≤ suffix)
    (next : ∀ (I : List Decision → State Img.image → Prop),
      (∀ {p y}, I p y → AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine ∧
        Agrees Img.instrs.lifting y ∧ CallLegs.WalkReceipts l (call ++ p) call (call ++ p) ∧
        (readCase → OrdinaryTravel.NoEntry l call (call ++ p))) →
      ∀ p i y (out : Fclose.Out) rs,
        I (p ++ [.run i]) y →
        Agrees Img.instrs.lifting y →
        Running y l.tid (Build.block 21 Img.Fn.build_tokenizer.b21 out.values out.store outer) →
        OnlyTask y.machine l.tid → Fclose.Timer.Outcome a l.tid out rs →
        NativeReplies l call (call ++ p) rs →
        let finish := (call ++ p) ++ [.run i]
        (Ladder.trace P l.initial finish).ending = .exhausted →
        atPrefix l finish = y.machine → out.store = y.machine.external →
        memLoad y.machine.external ListAdd.head 64 = 0 →
        IndexedToCut l .tokenizerBack (TokStop l entry) finish y.machine suffix) :
    TokCont l entry call x.machine (fcloseRowCost l suffix) := by
  have preF : (Fclose.Timer.spec l.tid).pre a a.caller.args x.machine.external :=
    ⟨⟨rfl, mem.symm⟩, (congrArg KernelData.current mem).trans run.current, ready⟩
  have h := scopedFileCallToCut stdio member (fcloseTimerContract l.tid) preF
    (fun _ _ h => h.elim) entered ex atX ag run alone ⟨J, heapAt, frame⟩ heapAt phys room
    (fun I facts => fcloseThen pc fileHead nextFile (next I facts))
  exact h

/-- Specialized `scopedFcloseToRow` on the 52-function `tokFileClosure`,
    discharging `"fclose" ∈ tokFileClosure.names.names` automatically. -/
theorem tokScopedFcloseToRow
    {l : Launch} {entry call : List Decision} {H₀ J : HeapState}
    {budget suffix : Nat} {outer : List (Frame KernelData)} {a : Fclose.Context}
    {x : State Img.image} {t : Thread KernelData}
    (stdio : TokScopedStdio False l entry H₀ budget)
    (pc : a.caller.ret = 0x4044db) (fileHead : a.head = Fclose.fp a.caller)
    (nextFile : a.next = 0)
    (ready : Fclose.Timer.Ready a)
    (mem : a.caller.mem = x.machine.external)
    (entered : Thread.enterFn Img.image "fclose" a.caller.args x.machine.external
      (Build.frames 21 0x4044db outer) = some t)
    (ex : (Ladder.trace P l.initial call).ending = .exhausted)
    (atX : atPrefix l call = x.machine)
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (frame : TokFrame l entry H₀ call J x.machine 80)
    (heapAt : HeapAt l call J) (phys : AllocatorReplies.PhysicalFacts l x.machine)
    (room : budget ≤ suffix)
    (next : ∀ (I : List Decision → State Img.image → Prop),
      (∀ {p y}, I p y → AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine ∧
        Agrees Img.instrs.lifting y ∧ CallLegs.WalkReceipts l (call ++ p) call (call ++ p) ∧
        (False → OrdinaryTravel.NoEntry l call (call ++ p))) →
      ∀ p i y (out : Fclose.Out) rs,
        I (p ++ [.run i]) y →
        Agrees Img.instrs.lifting y →
        Running y l.tid (Build.block 21 Img.Fn.build_tokenizer.b21 out.values out.store outer) →
        OnlyTask y.machine l.tid → Fclose.Timer.Outcome a l.tid out rs →
        NativeReplies l call (call ++ p) rs →
        let finish := (call ++ p) ++ [.run i]
        (Ladder.trace P l.initial finish).ending = .exhausted →
        atPrefix l finish = y.machine → out.store = y.machine.external →
        memLoad y.machine.external ListAdd.head 64 = 0 →
        IndexedToCut l .tokenizerBack (TokStop l entry) finish y.machine suffix) :
    TokCont l entry call x.machine (fcloseRowCost l suffix) :=
  scopedFcloseToRow stdio tokFileClosure_mem_fclose pc fileHead nextFile ready mem
    entered ex atX ag run alone frame heapAt phys room next

end ProvableZdr.Llama2c.BuildTokenizer.Machine
