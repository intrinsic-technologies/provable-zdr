import ProvableZdr.Llama2c.BuildTokenizer.Machine.ScoresSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenStep
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowCompose

/-! Assembly of `build_tokenizer`'s front half (`RowParts.front`):
- `tablesStep`: `EntryPos` at `0x40639d` → vocabulary `malloc` (`vocabThen`) →
  block 1 (`scoresWalkToEntry`) → scores `malloc` (`scoresThen`) → `TablesBack` at block 2;
- `FrontInterfaces`: the `fopen` and header `fread` interfaces of blocks 2–10 (failed open:
  `FailedOpenExitTail` at block 24; short read: `ShortReadExitTail` at block 22). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

/-- Launch-uniform cost of B1: both table mallocs and the 3-instruction block 1. -/
noncomputable def tablesCost (l : Launch) : Nat :=
  (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount l.initial.external) +
  (3 + armedCount l.initial.external) +
  (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount l.initial.external)

/-- **B1.** From `EntryPos` at `0x40639d`, run the vocabulary `malloc`, block 1,
    and the scores `malloc`, reaching `TablesBack` at block 2 (`0x40421b`). -/
theorem tablesStep {l entry H₀ now y th b}
    (cut : CutState l .tokenizer entry H₀) (census : FrontBound l now 0)
    (hpos : EntryPos l entry H₀ now y) (ag : Agrees instrs.lifting y)
    (run : Running y l.tid th) (only : OnlyTask y.machine l.tid)
    (pc : Thread.pc image th = some 0x40639d)
    (next : ∀ {ds J x tables}, TablesBack l entry H₀ ds J x tables →
      TokCont l entry ds x.machine b) :
    TokCont l entry now y.machine (b + tablesCost l) := by
  let slot := cut.extra.1
  let M := callsBudget image "malloc" (mallocSpec replyRule) 0
  let A := armedCount l.initial.external
  obtain ⟨w, te⟩ := entryPosToTableEntry cut census hpos ag run only pc
  have step1 := vocabThen cut slot slotMainHeap entryEntered mainCaller_rsp entryCall_rsp slot.path te
    (b := (b + (M + 1 + A)) + (3 + A)) (fun {finish1 J1 y1 v1} vb => by
      have step2 := scoresWalkToEntry cut vb (b := b + (M + 1 + A))
        (fun {finish2 y2 w2} se => by
          have step3 := scoresThen cut slot se (b := b) next
          exact indexedToCutWeaken step3 (by
            have hA := se.frame.kernel.armedBound
            dsimp only [M, A]; omega))
      exact indexedToCutWeaken step2 (by
        have hA := vb.frame.kernel.armedBound
        dsimp only [M, A]; omega))
  exact indexedToCutWeaken step1 (by
    have hA := te.frame.kernel.armedBound
    unfold tablesCost; dsimp only [M, A]; omega)

/-- The named external interfaces consumed by the tokenizer front half:
    - the scoped stdio-interior framework (`Musl.Stdio.Interior.ScopedStdioInterior`)
      for `fopen` (closure `openC`, `readCase := False`, expiry reserve `openBudget`)
      and `fread` (closure `readC`, `readCase := True`, expiry reserve `readBudget`),
      both dischargeable via `scopedStdioInterior_of_walk`;
    - D's `OpenReady` / `OpenPost`;
    - V's `FailedOpenExitTail` / `ShortReadExitTail`;
    - FILE owner's `ReadReady` / `ReadPost`. -/
structure FrontInterfaces (openC readC : Musl.Stdio.Interior.Closure) (openBudget readBudget : Nat)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop where
  fopenMem : "fopen" ∈ openC.names.names
  freadMem : "fread" ∈ readC.names.names
  openStdio : Musl.Stdio.Interior.ScopedStdioInterior openC (Calls.AllocatorReplies.PhysicalFacts l) False
    l entry H₀ .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) openBudget (tokFrameAt l)
  readStdio : Musl.Stdio.Interior.ScopedStdioInterior readC (Calls.AllocatorReplies.PhysicalFacts l) True
    l entry H₀ .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) readBudget (tokFrameAt l)
  openReady : OpenReady l entry H₀
  openPost : OpenPost l entry H₀
  failedOpen : FailedOpenExitTail l entry H₀
  readReady : ReadReady l entry H₀
  readPost : ReadPost l entry H₀
  shortRead : ShortReadExitTail l entry H₀

def FrontInterfaces.toOpen {openC readC openBudget readBudget l entry H₀}
    (h : FrontInterfaces openC readC openBudget readBudget l entry H₀) :
    OpenInterfaces openC openBudget l entry H₀ :=
  ⟨h.fopenMem, h.openStdio, h.openReady, h.openPost, h.failedOpen⟩

def FrontInterfaces.toRead {openC readC openBudget readBudget l entry H₀}
    (h : FrontInterfaces openC readC openBudget readBudget l entry H₀) :
    ReadInterfaces readC readBudget l entry H₀ :=
  ⟨h.freadMem, h.readStdio, h.readReady, h.readPost, h.shortRead⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
