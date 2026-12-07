import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenStep
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenPostProof
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FailedOpenExit
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderReadDischarged
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontAssemble
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileClosure

/-! Discharged `fopen`, `headerRead`, and full B1–B4 front
    assembly via the direct `tokFopenToCut` handoff + `OpenPostProof.openPostFailed`,
    `FailedOpenExit` + `ShortReadExit`, `HeaderReadProof` + `FreadCall`,
    and `tokHeadExtra` (`LoopFileState`).

    - Discharges `OpenReady` outright via `openReady cut.extra.1 facts regs`.
    - Discharges `OpenReceipts` outright via
      `OpenPostProof.openPostFailed` (`openPost`) on the handoff's physical RET
      witnesses (`AllocatorInterior`, `NativeReplies`, `ReturnThread`, `go`).
    - Discharges `FailedOpenExit` outright via `failedOpenExitOfCut`
      + `openPostFailed` (`Pristine` + `CString` on NULL return).
    - Discharges the entire B3 header `fread` outright via
      `HeaderRead.headerRead`.
    - Reduces the entire B1–B4 front to the direct `FopenCallAt` handoff (`tokFopenToCut`)
      and `FrontLoopExtra` (`HeaderDone → LoopExtra ... 0`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.MapWeights

/-- Direct `fopen("/t", "rb")` handoff matching `FopenCall.tokFopenToCut`,
    passing the physical RET-step witnesses (`AllocatorInterior`, `NativeReplies`,
    `Running`, `ReturnThread`, `(Fopen.timerSpec l.tid).post`) directly into `resume`
    so `OpenPostProof.openPostFailed` discharges all receipts and postconditions. -/
def FopenCallAt (fopenBudget : Launch → Nat) : Prop :=
  ∀ {l ds x outer a args t stop b pages},
    (Fopen.timerSpec l.tid).pre a args x.machine.external →
    Thread.enterFn image "fopen" args x.machine.external outer = some t →
    (Ladder.trace P l.initial ds).ending = .exhausted →
    atPrefix l ds = x.machine →
    Agrees instrs.lifting x → Running x l.tid t → OnlyTask x.machine l.tid →
    0x401100 + 96 ≤ (reg x.machine .rsp).toNat →
    heapCallsClosed l ds →
    HeapAt l ds a.H →
    a.E = heapEnv l →
    a.token = true →
    a.tokenizer = l.ports.tokenizer →
    PageAllowance l ds pages →
    3 + pages + needPages allocationBytes ≤ 5368709120 / 4096 →
    Calls.AllocatorReplies.PhysicalFacts l x.machine →
    KernelFacts l x.machine →
    (∀ {p z acc u out},
      let q := ds ++ p
      AllocatorInterior l instrs ds x outer q z →
      NativeReplies l ds q acc →
      Agrees instrs.lifting z →
      Running z l.tid u →
      ReturnThread image outer out u →
      (Fopen.timerSpec l.tid).post a out acc →
      ∃ v, Thread.ret image outer out = .next v ∧
        ∀ i y,
          (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
          Agrees instrs.lifting y →
          Running y l.tid v →
          OnlyTask y.machine l.tid →
          (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
          atPrefix l (q ++ [.run i]) = y.machine →
          out.store = y.machine.external →
          Calls.AllocatorReplies.PhysicalFacts l y.machine →
          KernelFacts l y.machine →
          IndexedToCut l .tokenizerBack stop (q ++ [.run i]) y.machine b) →
    IndexedToCut l .tokenizerBack stop ds x.machine (b + fopenBudget l)

/-- Memory preservation contract for a successful native tokenizer fopen. -/
def FopenMemory : Prop :=
  ∀ {l entry H₀ ds J y v w k tables a out rs}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    (shape : OpenContextShape l entry J y v w a)
    (ready : Fopen.TimerReady a)
    (original : ∀ r ∈ H₀.allocs, r ∈ J.allocs)
    (zero : (Memory.space y.machine.external).mappingAt? 0 = none)
    (imageFacts : StdioImageFacts l y.machine)
    (post : (Fopen.timerSpec l.tid).post a out rs)
    (opened : Llama2c.word out.values 0 ≠ 0),
    (Memory.space out.store).mappingAt? 0 = none ∧
    StdioImageFacts l {y.machine with external := out.store} ∧
    FrontMemory (atPrefix l entry) H₀ out.store

/-- Initial `LoopExtra` at `HeaderDone` (block 10, record `0`), feeding
    `tokHeadExtra` to enter `tokLoopWalk` on `LoopFileState`. -/
def FrontLoopExtra : Prop :=
  ∀ {l entry H₀ ds J x tables fp},
    CutState l .tokenizer entry H₀ →
    At l .tokenizer (atPrefix l entry) →
    HeaderDone l entry H₀ ds J x tables fp →
    HeaderReadHandoff l entry H₀ ds J x tables fp →
    LoopExtra l entry H₀ ds J x.machine fp 0

private theorem timersPipesOpen {a b : KernelData} (t : TimersExpired a b) : b.pipes = a.pipes := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem pristineAfterTimers {l} {y1 z : State image} {m : KernelData}
    (h : Pristine l { y1.machine with external := m })
    (times : TimersExpired m z.machine.external) : Pristine l z.machine := by
  have pEq : z.machine.external.pipes = m.pipes := timersPipesOpen times
  have qEq (id : PipeId) : Spec.Llama2c.pipeBytes z.machine id =
      Spec.Llama2c.pipeBytes { y1.machine with external := m } id := by
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pEq]
  refine h.ofFields (qEq _) (qEq _) ?_ (fun f _ off _ => loadTimers times _ _)
  unfold Musl.Stdio.field
  rw [loadTimers times, loadTimers times]
  exact h.empty

private theorem cstringAfterTimers {m k : KernelData} {p : Ptr}
    (h : ProvableZdr.Llama2c.CString m p (Musl.Stdio.Formats.ascii "/t"))
    (times : TimersExpired m k) : ProvableZdr.Llama2c.CString k p (Musl.Stdio.Formats.ascii "/t") :=
  ⟨h.1, ⟨h.2.1.1, Accessible.of_space' (congrArg (·.getD {}) times.memory.1) h.2.1.2⟩,
   fun i hi => (loadTimers times _ _).trans (h.2.2 i hi)⟩

/-- Launch-uniform cost of B2 with the direct `FopenCallAt` handoff and
    `failedOpenBudget` (`16587`). -/
noncomputable def openCost (l : Launch) (fopenBudget : Nat) : Nat :=
  openCostDirect l failedOpenBudget fopenBudget

/-- Launch-uniform cost of B1 + B2 + B3 with discharged B3
    (`headerCost`) and `failedOpenBudget`. -/
noncomputable def frontCost (l : Launch) (fopenBudget : Nat) : Nat :=
  headerCost l + openCost l fopenBudget + tablesCost l

/-- **Discharged B2 (`fopen` step):** eliminates `OpenReady` via
    `openReady`, discharges `OpenReceipts` via
    `openPostFailed`, discharges `FailedOpenExit` via
    `failedOpenExitOfCut`, and runs `fopen` directly via `FopenCallAt`. -/
theorem openStepPreserved {fopenBudget : Launch → Nat} {l entry H₀ ds J x tables b}
    (fopenCall : FopenCallAt fopenBudget)
    (cut : CutState l .tokenizer entry H₀) (h : TablesBack l entry H₀ ds J x tables)
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      (FopenMemory → FrontPreserved l entry H₀ J' x' fp) → TokCont l entry ds' x'.machine b) :
    TokCont l entry ds x.machine (b + openCost l (fopenBudget l)) :=
  openStepDirectWith (fopenBudget := fopenBudget l) (failedBudget := failedOpenBudget)
    (fun y v w a => OpenContextShape l entry J y v w a ∧ Fopen.TimerReady a)
    (fun J' x' fp => FopenMemory → FrontPreserved l entry H₀ J' x' fp)
    (fun y1 out J' =>
      Concrete.StdioInv l { y1.machine with external := out.store } J' ∧
      Pristine l { y1.machine with external := out.store } ∧
      ProvableZdr.Llama2c.CString out.store (reg (atPrefix l entry) .rsi) (Musl.Stdio.Formats.ascii "/t"))
    (fun {y1 out dsZ J' z w2} frameZ heapZ physZ null1 w2_3 timesOutZ exZ stateZ agZ run24 onlyZ => by
      obtain ⟨stdio1, pr1, path1⟩ := null1
      have stdioZ := concreteStdioSameStore (concreteStdioTimers stdio1 timesOutZ) (s' := z.machine) rfl
      have prZ := pristineAfterTimers pr1 timesOutZ
      have aboveZ : (reg (atPrefix l entry) .rsp + 8 + 968).toNat ≤ (Llama2c.word w2 3).toNat := by
        rw [w2_3]; exact cut.extra.1.path.2.2.2.2.1
      have pathZ : ProvableZdr.Llama2c.CString z.machine.external (Llama2c.word w2 3) (Musl.Stdio.Formats.ascii "/t") := by
        rw [w2_3]; exact cstringAfterTimers path1 timesOutZ
      exact (failedOpenExitOfCut cut frameZ heapZ physZ stdioZ prZ aboveZ pathZ exZ stateZ agZ run24 onlyZ).1)
    cut h
    (fun {now y v w k} facts regs => by
      obtain ⟨a, shape, aRet, aReady⟩ := openReady cut.extra.1 facts regs
      have closed0 : heapCallsClosed l now := facts.frame.outside cut.closed
      refine ⟨a, shape.caller, aRet, ⟨shape, aReady⟩, ?_, ?_⟩
      · intro t b' entered' ex state ag run only' resume
        have preF : (Fopen.timerSpec l.tid).pre a w y.machine.external :=
          ⟨⟨congrArg (fun c : Call => c.args) shape.caller.symm,
            congrArg (fun c : Call => c.mem) shape.caller.symm⟩,
           (congrArg (fun c : Call => c.mem.current) shape.caller).trans run.current, aReady⟩
        have rspAt : (reg y.machine .rsp).toNat = (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 1056 := by
          have hsp : reg y.machine .rsp = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
            rw [facts.frame.rsp]; bv_omega
          rw [hsp]; exact facts.frame.heap.window.at_ (k := 1056) (by decide)
        have floor : 0x401100 + 96 ≤ (reg y.machine .rsp).toNat := by
          have fl : 0x419000 ≤ (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712 :=
            facts.frame.layout.stackBase
          omega
        exact fopenCall preF entered' ex state ag run only' floor closed0
          (shape.heap ▸ facts.heap) shape.env shape.token shape.tokenizer
          facts.receipts (frontFits (j := 2) (by decide)) facts.physical facts.frame.kernel resume
      · intro t p' z acc u out i y1 entered' ag run only' inside log runZ retZ go at1 store1
        have hPost := openPostFailed [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] facts shape
          aReady (objectKeepOpen l entry) closed0 entered' ag run only' inside log runZ retZ go at1 store1
        exact ⟨hPost.1, hPost.2.2⟩)
    (fun {_ y v w k a out rs _ J' x'} e ctx post hdr sub tailTimes mx preserve => by
      obtain ⟨shape, ready⟩ := ctx
      have v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - 72 := by
        have sp : a.caller.rsp = Build.slot v := by rw [shape.caller]; exact e.args.stack
        change a.caller.rsp = Llama2c.word v 4 - 8 at sp
        have eq := sp.symm.trans shape.rsp
        bv_omega
      have stdio := (stdioAndPristineOnY e v4 shape.obj).1
      have fr : KeptBytes k y.machine.external (Build.BytePieces.openRanges v) :=
        e.store ▸ Build.BytePieces.openFrame v k
      have zeroY : (Memory.space y.machine.external).mappingAt? 0 = none := by
        rw [fr.space]; exact e.files.zero
      obtain ⟨zero, imageFacts, memOut⟩ := preserve e shape ready h.retained zeroY
        ⟨stdio.rodata, stdio.gotFdopen, fun eof => (stdio.eof eof).1⟩ post hdr.nonnull
      have fresh := fopenResultFresh post hdr.nonnull
      rw [shape.heap] at fresh
      refine ⟨?_, fun n hr => fresh n (h.retained _ hr), ?_, mx.trans h.controls,
        fun r hr => sub r (h.retained r hr), ?_⟩
      · rw [timersSpaceEq tailTimes]; exact zero
      · exact (imageFacts.timers tailTimes).sameStore rfl
      · exact ⟨fun r hr i hi => (timersMemByteEq tailTimes _).trans (memOut.bytes r hr i hi),
          readableTimers memOut.gs.1 tailTimes, (loadTimers tailTimes _ _).trans memOut.gs.2⟩)
    next

/-- Successful open for continuations consuming only the header entry. -/
theorem openStep {fopenBudget : Launch → Nat} {l entry H₀ ds J x tables b}
    (fopenCall : FopenCallAt fopenBudget)
    (cut : CutState l .tokenizer entry H₀) (h : TablesBack l entry H₀ ds J x tables)
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      TokCont l entry ds' x'.machine b) :
    TokCont l entry ds x.machine (b + openCost l (fopenBudget l)) :=
  openStepPreserved fopenCall cut h (fun he _ => next he)

/-- **Discharged front segment (`B1 → B2 → B3`):** composes
    `tablesStep`, `openStep` (discharging `OpenReady`, `OpenReceipts`, and
    `FailedOpenExit`), and `headerRead` (completely discharged via
    `FreadCurrent` + `HeaderReadProof` + `FreadCall` and `ShortReadExit`). -/
theorem frontStepHandoff {fopenBudget : Launch → Nat} {l entry H₀ now y th b}
    (fopenCall : FopenCallAt fopenBudget)
    (preserve : FopenMemory)
    (cut : CutState l .tokenizer entry H₀) (census : FrontBound l now 0)
    (hpos : EntryPos l entry H₀ now y) (ag : Agrees instrs.lifting y)
    (run : Running y l.tid th) (only : OnlyTask y.machine l.tid)
    (pc : Thread.pc image th = some 0x40639d)
    (next : ∀ {ds x J tables fp}, HeaderDone l entry H₀ ds J x tables fp →
      HeaderReadHandoff l entry H₀ ds J x tables fp →
      TokCont l entry ds x.machine b) :
    TokCont l entry now y.machine (b + frontCost l (fopenBudget l)) := by
  have composed := tablesStep cut census hpos ag run only pc
    (b := (b + headerCost l) + openCost l (fopenBudget l))
    (fun tb =>
      openStepPreserved fopenCall cut tb (b := b + headerCost l)
        (fun he preserved => headerReadHandoff cut he (preserved preserve) (b := b) (fun hd read => next hd read)))
  exact indexedToCutWeaken composed (by unfold frontCost; omega)

/-- Front walk for a continuation using the block-10 state alone. -/
theorem frontStep {fopenBudget : Launch → Nat} {l entry H₀ now y th b}
    (fopenCall : FopenCallAt fopenBudget)
    (cut : CutState l .tokenizer entry H₀) (census : FrontBound l now 0)
    (hpos : EntryPos l entry H₀ now y) (ag : Agrees instrs.lifting y)
    (run : Running y l.tid th) (only : OnlyTask y.machine l.tid)
    (pc : Thread.pc image th = some 0x40639d)
    (next : ∀ {ds x J tables fp}, HeaderDone l entry H₀ ds J x tables fp →
      TokCont l entry ds x.machine b) :
    TokCont l entry now y.machine (b + frontCost l (fopenBudget l)) := by
  have composed := tablesStep cut census hpos ag run only pc
    (b := (b + headerCost l) + openCost l (fopenBudget l))
    (fun tb => openStep fopenCall cut tb
      (fun he => headerRead cut he (fun hd => next hd)))
  exact indexedToCutWeaken composed (by unfold frontCost; omega)

/-- **Discharged full front from `.tokenizer` cut to enriched record 0 loop head
    (`entryWalk → B1 → B2 (openStep) → B3 (headerRead) → tokHeadExtra`).** -/
theorem tokenizerEntryToLoopHead {fopenBudget : Launch → Nat} {l entry H₀ b}
    (fopenCall : FopenCallAt fopenBudget)
    (preserve : FopenMemory) (frontExtra : FrontLoopExtra)
    (pipe : PipeDevice l)
    (cut : CutState l .tokenizer entry H₀)
    (here : Here carry l .tokenizer (atPrefix l entry))
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted)
    (next : ∀ {ds' J' fp},
      LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' 0 J' fp →
      TokCont l entry ds' (atPrefix l ds') b) :
    TokCont l entry entry (atPrefix l entry)
      (b + (((4 + armedCount l.initial.external) + frontCost l (fopenBudget l)) +
        (15 + armedCount l.initial.external))) := by
  have walked := entryWalk cut here ex
    (b := b + ((4 + armedCount l.initial.external) + frontCost l (fopenBudget l)))
    (fun hpos ag run only pc => by
      have composed := frontStepHandoff fopenCall preserve cut
        (by obtain ⟨⟨p, rfl, outside⟩, _⟩ := hpos; exact vocabEntryReceipts cut outside)
        hpos ag run only pc (b := b + (4 + armedCount l.initial.external))
        (fun hd read => tokHeadExtra pipe cut hd (frontExtra cut here.1 hd read) (fun lh => next lh))
      exact indexedToCutWeaken composed (by omega))
  exact indexedToCutWeaken walked (by have := cut.kernel.armedBound; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
