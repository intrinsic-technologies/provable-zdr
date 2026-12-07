import ProvableZdr.Llama2c.BuildTokenizer.Machine.EntrySpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Loop
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileState
import ProvableZdr.Llama2c.BuildTokenizer.Machine.EntryReceipts
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadLanding

/-! The `build_tokenizer` row, composed from its segments. Each segment is an
indexed CPS step towards the back cut: the entry walk (block 0, `entryWalk`),
the front (landing at the vocabulary malloc, both table mallocs, fopen and the
header read, to block 10), the step to the first loop head (`tokHead`), the 32,000-record
loop (`loopWalk` over the record kit), and the back half (fclose and the
epilogue to `.tokenizerBack`). The composition yields the composition's
`SatisfiesCallsAt` field and the row's site interval. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

/-- The row's back cut, as the stop predicate of every segment. -/
abbrev TokStop (l : Launch) (entry : List Decision) : KernelState → Prop :=
  RowStop l .tokenizer (atPrefix l entry)

/-- An indexed continuation from a prefix to the tokenizer row's back cut. -/
abbrev TokCont (l : Launch) (entry : List Decision) (ds : List Decision) (s : KernelState) (b : Nat) : Prop :=
  IndexedToCut l .tokenizerBack (TokStop l entry) ds s b

/-- The segments supplied by the row's owners, with launch-uniform costs. -/
structure RowParts (l : Launch) where
  frontCost : Nat
  backCost : Nat
  edge : Nat
  /-- M: from the vocabulary malloc entry reached by block 0 to block 10, with
      the receipt census carried to that prefix (`vocabEntryReceipts`). -/
  front : ∀ {entry H₀ now y th b}, CutState l .tokenizer entry H₀ → FrontBound l now 0 →
    EntryPos l entry H₀ now y → Agrees instrs.lifting y → Running y l.tid th →
    OnlyTask y.machine l.tid → Thread.pc image th = some 0x40639d →
    (∀ {ds x J tables fp}, HeaderDone l entry H₀ ds J x tables fp → TokCont l entry ds x.machine b) →
    TokCont l entry now y.machine (b + frontCost)
  /-- The composition's pipe-device hypothesis, carried by every loop head. -/
  pipe : PipeDevice l
  /-- One record of the piece loop. -/
  kit : ∀ (entry : List Decision) (H₀ : HeapState), LoopKit (FileState l) (TokFrame l entry H₀) l entry
  kitEdge : ∀ entry H₀, (kit entry H₀).edge = edge
  /-- R2: from the loop exit through fclose and the epilogue to the back cut. -/
  back : ∀ {entry H₀ ds J fp}, LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp →
    TokCont l entry ds (atPrefix l ds) backCost

/-- The cost of the step from the header read to the first loop head (`tokHead`). -/
def headCost (l : Launch) : Nat := 4 + armedCount l.initial.external

/-- The whole row's launch-uniform cost. -/
def RowParts.cost {l : Launch} (parts : RowParts l) : Nat :=
  ((parts.backCost + loopCost parts.edge 32000) + headCost l) + parts.frontCost +
    (15 + armedCount l.initial.external)

/-- From the tokenizer cut, the composed row reaches the back cut. -/
theorem RowParts.run {l : Launch} (parts : RowParts l) {entry H₀}
    (cut : CutState l .tokenizer entry H₀) (here : Here carry l .tokenizer (atPrefix l entry))
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) :
    TokCont l entry entry (atPrefix l entry) parts.cost := by
  have walked := entryWalk cut here ex (b := ((parts.backCost + loopCost parts.edge 32000) + headCost l) + parts.frontCost)
    (fun hpos ag run only pc => parts.front cut
      (by obtain ⟨⟨p,rfl,outside⟩,_⟩ := hpos; exact vocabEntryReceipts cut outside)
      hpos ag run only pc (fun done_ =>
      tokHead parts.pipe cut done_ (fun lh => by
        have := loopWalk (parts.kit entry H₀) lh (fun lh' => parts.back lh')
        rw [parts.kitEdge] at this
        exact this)))
  exact indexedToCutWeaken walked (by
    unfold RowParts.cost
    have := cut.kernel.armedBound
    omega)

/-- The composition's tokenizer field and the row's site interval. -/
theorem RowParts.satisfies {l : Launch} (parts : RowParts l) :
    SatisfiesCallsAt carry l .tokenizer ∧ SiteInterval l .tokenizer (some .tokenizerBack) := by
  constructor
  · refine ⟨parts.cost,fun s here _ => ?_⟩
    obtain ⟨entry,H₀,ex,rfl,cut⟩ := here.2.1
    exact ⟨segmentOfToCut parts.cost (fun t ht => by subst ht; exact (parts.run cut here ex).game),
      Nat.le_refl _⟩
  · apply SitesFrom.interval
    intro ds boundary ex
    obtain ⟨here,H₀,cut⟩ := boundary
    exact (parts.run cut here ex).sites

end ProvableZdr.Llama2c.BuildTokenizer.Machine
