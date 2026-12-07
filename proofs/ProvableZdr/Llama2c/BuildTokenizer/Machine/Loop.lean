import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Llama2c.BuildTokenizer.Records
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceRules
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceReceipts
import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.BuildTokenizer.BuildPlan

/-!
The physical prefix interface for the `build_tokenizer` piece loop.

The file and frame predicates are parameters. The stdio owner supplies the
file predicate, while the tokenizer owner supplies the protected caller
frame. This keeps the induction independent of the builder contracts.
-/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec
open Musl.Stdio
open Composition Composition.Concrete Composition.CallLegs
open Mallocng ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Build

/-- The page census carried at every physical prefix of the piece loop. -/
def ReceiptPieceBound (l : Launch) (ds : List Decision) : Prop :=
  ∀ K fixed encodes, Receipts l ds K fixed encodes →
    K.dataPages ≤ beforeSamplerPages

/-- The machine facts retained at one physical loop head. `frame` carries
the six callee-saved words, the caller return word, and the protected main
frame. -/
structure LoopHead
    (FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop)
    (FrameState : List Decision → HeapState → KernelState → Prop)
    (l : Launch) (entry ds : List Decision) (i : Nat) (J : HeapState) (fp : Ptr) : Type where
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  pc : AtPC l (atPrefix l ds)
    (if i < 32000 then 0x404440 else 0x4044d3)
  index : i ≤ 32000
  stack : Ptr
  object : Ptr
  stackAtEntry : stack = reg (atPrefix l entry) .rsp
  objectAtEntry : object = reg (atPrefix l entry) .rsp + 8 + 368
  registers :
    reg (atPrefix l ds) .rsp = stack - 72 ∧
    reg (atPrefix l ds) .rbx = BitVec.ofNat 64 (4*i) ∧
    reg (atPrefix l ds) .r12 = fp ∧
    reg (atPrefix l ds) .r13 = 128000 ∧
    reg (atPrefix l ds) .rbp = object
  firstLimit : i = 0 → (reg (atPrefix l ds) .r15).setWidth 32 = 32000
  frame : FrameState ds J (atPrefix l ds)
  heap : HeapAt l ds J
  account : PieceAccount l J i
  pieceReceipts : PieceReceipts l ds
  tables : Tables
  /-- A table is either the successful allocation or the NULL result whose
      diagnostic is handled by the record step. -/
  tableAlloc :
    (tables.vocab = 0 ∨ (tables.vocab, 256000) ∈ J.allocs) ∧
    (tables.scores = 0 ∨ (tables.scores, 128000) ∈ J.allocs)
  /-- At the first score both table mallocs may independently have failed.
      Reaching any later head witnesses a completed piece and two live tables. -/
  records : i = 0 ∨ Records tables J (atPrefix l ds).external i
  separate : ∀ j < 26,
    let p := ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l ds).external (stack+8+80) j
    p ≠ 0 → p ≠ tables.vocab ∧ p ≠ tables.scores ∧ ∀ k < i, p ≠ tables.ptr (atPrefix l ds).external k
  objectWords : Object (atPrefix l ds).external object tables
  file : FileState ds J (atPrefix l ds) fp i
  pipe : PipeDevice l

/-- Once both tables are allocated, the first head has an empty initialized prefix. -/
theorem LoopHead.liveRecords {file frame l entry ds i J fp}
    (head : LoopHead file frame l entry ds i J fp)
    (vocab : head.tables.vocab ≠ 0) (scores : head.tables.scores ≠ 0) :
    Records head.tables J (atPrefix l ds).external i := by
  rcases head.records with rfl | records
  · refine ⟨by decide, head.tableAlloc.1.resolve_left vocab,
      head.tableAlloc.2.resolve_left scores, ?_, ?_⟩
    · intro j impossible
      omega
    · intro i impossible
      omega
  · exact records

/-- Every head reached by the loop backedge or its final fall-through has a record prefix. -/
theorem LoopHead.completedRecords {file frame l entry ds i J fp}
    (head : LoopHead file frame l entry ds i J fp) (positive : 0 < i) :
    Records head.tables J (atPrefix l ds).external i :=
  head.records.resolve_left (Nat.ne_of_gt positive)

theorem LoopHead.dataPagesBound {file frame l entry ds i J fp}
    (head : LoopHead file frame l entry ds i J fp) : ReceiptPieceBound l ds :=
  fun _ _ _ history => head.pieceReceipts _ _ _ history

/-- The CPS operation supplied by the physical fread/malloc proof.

`record` owns all five operations of one iteration. Its implementation keeps
short reads, a NULL vocabulary-cell store, and NULL-destination piece reads
inside the iteration. Consequently the induction exposes only the next
physical loop head. -/
structure LoopKit
    (FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop)
    (FrameState : List Decision → HeapState → KernelState → Prop)
    (l : Launch) (entry : List Decision) where
  edge : Nat
  record :
    ∀ {dest : Cut} {stop : KernelState → Prop} {ds : List Decision} {i : Nat}
      {J : HeapState} {fp : Ptr} {k : Nat},
      LoopHead FileState FrameState l entry ds i J fp →
      i < 32000 →
      (∀ {ds' : List Decision} {J' : HeapState},
        LoopHead FileState FrameState l entry ds' (i+1) J' fp →
        IndexedToCut l dest stop ds' (atPrefix l ds') k) →
      IndexedToCut l dest stop ds (atPrefix l ds) (k + 5 * edge)

/-! The five physical pieces of one record are kept as separate CPS
obligations.  This is the seam consumed by the tokenizer owner.  Each
field is instantiated at its concrete call site by the corresponding
`freadToCut`/`NullRead.toCut`, allocator-scope, or terminator proof.  A
`RecordPhase` exposes the exact prefix and machine state at that local seam,
while its payload retains the owner-specific native facts. -/

structure RecordPhase
    (FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop)
    (FrameState : List Decision → HeapState → KernelState → Prop)
    (l : Launch) (entry : List Decision) (i : Nat) (fp : Ptr) (Data : Type) where
  /-- The loop head from which this local native phase started.  This keeps
      the table, object, account, receipt, and freshness fields available to
      the phase owner while the physical prefix moves through a call. -/
  originDs : List Decision
  originJ : HeapState
  origin : LoopHead FileState FrameState l entry originDs i originJ fp
  /-- The exact physical prefix at which this phase is exposed. -/
  ds : List Decision
  J : HeapState
  machine : KernelState
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  atPrefixEq : atPrefix l ds = machine
  frame : FrameState ds J machine
  heap : HeapAt l ds J
  file : FileState ds J machine fp i
  pipe : PipeDevice l
  /-- Owner-specific facts, such as `ReadGuard`, allocator receipts, or the
      returned piece pointer.  Keeping this payload existential lets each
      native continuation retain its own local facts without weakening the
      physical endpoint carried by the shared CPS. -/
  data : Data

structure RecordKit
    (FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop)
    (FrameState : List Decision → HeapState → KernelState → Prop)
    (l : Launch) (entry : List Decision) where
  /-- Payloads for the five local native continuations. -/
  ScoreData : Type
  LengthData : Type
  MallocData : Type
  PieceData : Type
  edge : Nat
  /-- `fread` of `scores[4*i]`, field `.score` at 0x404454. -/
  scoreRead :
    ∀ {dest : Cut} {stop : KernelState → Prop} {ds : List Decision} {i : Nat}
      {J : HeapState} {fp : Ptr} {k : Nat},
      LoopHead FileState FrameState l entry ds i J fp →
      i < 32000 →
      (∀ p : RecordPhase FileState FrameState l entry i fp ScoreData,
        IndexedToCut l dest stop p.ds p.machine k) →
      IndexedToCut l dest stop ds (atPrefix l ds) (k + edge)
  /-- `fread` of the four-byte length scratch, field `.length` at 0x404475. -/
  lengthRead :
    ∀ {dest : Cut} {stop : KernelState → Prop} {i : Nat}
      {fp : Ptr} {k : Nat}
      (score : RecordPhase FileState FrameState l entry i fp ScoreData),
      i < 32000 →
      (∀ p : RecordPhase FileState FrameState l entry i fp LengthData,
        IndexedToCut l dest stop p.ds p.machine k) →
      IndexedToCut l dest stop score.ds score.machine (k + edge)
  /-- The `len+1` malloc at 0x404494.  Its callback includes the NULL
      vocabulary-cell store-fault arm supplied by the allocator owner. -/
  pieceMalloc :
    ∀ {dest : Cut} {stop : KernelState → Prop} {i : Nat} {fp : Ptr} {k : Nat}
      (length : RecordPhase FileState FrameState l entry i fp LengthData),
      i < 32000 →
      (∀ p : RecordPhase FileState FrameState l entry i fp MallocData,
        IndexedToCut l dest stop p.ds p.machine k) →
      IndexedToCut l dest stop length.ds length.machine (k + edge)
  /-- `fread` of the newly allocated token bytes at 0x4044aa.  The short
      comparison is routed to the diagnostic endpoint inside this field. -/
  pieceRead :
    ∀ {dest : Cut} {stop : KernelState → Prop} {i : Nat} {fp : Ptr} {k : Nat}
      (malloc : RecordPhase FileState FrameState l entry i fp MallocData),
      i < 32000 →
      (∀ p : RecordPhase FileState FrameState l entry i fp PieceData,
        IndexedToCut l dest stop p.ds p.machine k) →
      IndexedToCut l dest stop malloc.ds malloc.machine (k + edge)
  /-- The NUL byte store and the four-byte back-edge/fall-through at
      0x4044b5--0x4044d3. -/
  nulStore :
    ∀ {dest : Cut} {stop : KernelState → Prop} {i : Nat} {fp : Ptr} {k : Nat}
      (piece : RecordPhase FileState FrameState l entry i fp PieceData),
      i < 32000 →
      (∀ {ds' : List Decision} {J' : HeapState},
        LoopHead FileState FrameState l entry ds' (i+1) J' fp →
        IndexedToCut l dest stop ds' (atPrefix l ds') k) →
      IndexedToCut l dest stop piece.ds piece.machine (k + edge)

theorem RecordKit.record
    {FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry : List Decision}
    (kit : RecordKit FileState FrameState l entry) :
    ∀ {dest : Cut} {stop : KernelState → Prop} {ds : List Decision} {i : Nat}
      {J : HeapState} {fp : Ptr} {k : Nat},
      LoopHead FileState FrameState l entry ds i J fp →
      i < 32000 →
      (∀ {ds' : List Decision} {J' : HeapState},
        LoopHead FileState FrameState l entry ds' (i+1) J' fp →
        IndexedToCut l dest stop ds' (atPrefix l ds') k) →
      IndexedToCut l dest stop ds (atPrefix l ds) (k + 5 * kit.edge) := by
  intro dest stop ds i J fp k head inside next
  have indexedWeaken : ∀ {s : KernelState} {b c : Nat},
      IndexedToCut l dest stop ds s b → b ≤ c → IndexedToCut l dest stop ds s c :=
    fun h le => ⟨h.game.weaken le, h.sites⟩
  have afterNul : ∀ p : RecordPhase FileState FrameState l entry i fp kit.PieceData,
      IndexedToCut l dest stop p.ds p.machine (k + kit.edge) := fun p =>
    kit.nulStore p inside next
  have afterPiece : ∀ p : RecordPhase FileState FrameState l entry i fp kit.MallocData,
      IndexedToCut l dest stop p.ds p.machine (k + kit.edge + kit.edge) := fun p =>
    kit.pieceRead p inside afterNul
  have afterMalloc : ∀ p : RecordPhase FileState FrameState l entry i fp kit.LengthData,
      IndexedToCut l dest stop p.ds p.machine (k + kit.edge + kit.edge + kit.edge) := fun p =>
    kit.pieceMalloc p inside afterPiece
  have afterLength : ∀ p : RecordPhase FileState FrameState l entry i fp kit.ScoreData,
      IndexedToCut l dest stop p.ds p.machine
        (k + kit.edge + kit.edge + kit.edge + kit.edge) := fun p =>
    kit.lengthRead p inside afterMalloc
  have all := kit.scoreRead head inside (fun p => afterLength p)
  exact indexedWeaken all (by omega)

def RecordKit.loopKit
    {FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry : List Decision}
    (kit : RecordKit FileState FrameState l entry) :
    LoopKit FileState FrameState l entry :=
  { edge := kit.edge
    record := kit.record }

theorem indexedToCutWeaken
    {l : Launch} {dest : Cut} {stop : KernelState → Prop}
    {ds : List Decision} {s : KernelState} {b c : Nat}
    (h : IndexedToCut l dest stop ds s b) (le : b ≤ c) :
    IndexedToCut l dest stop ds s c :=
  ⟨h.game.weaken le, h.sites⟩

/-- The cost of the close/final-return suffix and five physical operations per
record. The first argument is supplied by the row's block-cost accounting. -/
def loopCost (edge : Nat) : Nat → Nat
  | 0 => edge
  | n+1 => loopCost edge n + 5 * edge

theorem loopCost_succ (edge n : Nat) :
    loopCost edge (n+1) = loopCost edge n + 5 * edge := rfl

/-- The induction in its general form. The count equation ties the physical
record index to the remaining records. -/
theorem loopWalkFrom
    {FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry : List Decision}
    (kit : LoopKit FileState FrameState l entry)
    {dest : Cut} {stop : KernelState → Prop} {b : Nat}
    {ds : List Decision} {i : Nat} {J : HeapState} {fp : Ptr}
    (head : LoopHead FileState FrameState l entry ds i J fp)
    (remaining : Nat) (count : i + remaining = 32000)
    (exit : ∀ {ds' : List Decision} {J' : HeapState},
      LoopHead FileState FrameState l entry ds' 32000 J' fp →
      IndexedToCut l dest stop ds' (atPrefix l ds') b) :
    IndexedToCut l dest stop ds (atPrefix l ds) (b + loopCost kit.edge remaining) := by
  induction remaining generalizing ds i J with
  | zero =>
      have atEnd : i = 32000 := by omega
      subst i
      exact indexedToCutWeaken (exit head) (by simp [loopCost])
  | succ rem ih =>
      have inside : i < 32000 := by omega
      have next :
          ∀ {ds' : List Decision} {J' : HeapState},
            LoopHead FileState FrameState l entry ds' (i+1) J' fp →
            IndexedToCut l dest stop ds' (atPrefix l ds') (b + loopCost kit.edge rem) := by
        intro ds' J' h'
        apply ih (ds := ds') (i := i+1) (J := J') h'
        omega
      have stepped := kit.record head inside next
      simpa [loopCost, Nat.add_assoc] using stepped

/-- The requested tokenizer loop starts at the first loop head. -/
theorem loopWalk
    {FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry ds : List Decision} {J : HeapState} {fp : Ptr}
    (kit : LoopKit FileState FrameState l entry)
    (head : LoopHead FileState FrameState l entry ds 0 J fp)
    {dest : Cut} {stop : KernelState → Prop} {b : Nat}
    (exit : ∀ {ds' : List Decision} {J' : HeapState},
      LoopHead FileState FrameState l entry ds' 32000 J' fp →
      IndexedToCut l dest stop ds' (atPrefix l ds') b) :
    IndexedToCut l dest stop ds (atPrefix l ds) (b + loopCost kit.edge 32000) :=
  loopWalkFrom kit head 32000 (by simp) exit

/-- The concrete record-stage package feeds the 32,000-step induction at the
    row seam.  The back-half owner supplies `exit` from its fclose endpoint. -/
theorem RecordKit.loopWalk
    {FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry ds : List Decision} {J : HeapState} {fp : Ptr}
    (kit : RecordKit FileState FrameState l entry)
    (head : LoopHead FileState FrameState l entry ds 0 J fp)
    {dest : Cut} {stop : KernelState → Prop} {b : Nat}
    (exit : ∀ {ds' : List Decision} {J' : HeapState},
      LoopHead FileState FrameState l entry ds' 32000 J' fp →
      IndexedToCut l dest stop ds' (atPrefix l ds') b) :
    IndexedToCut l dest stop ds (atPrefix l ds) (b + loopCost kit.edge 32000) :=
  ProvableZdr.Llama2c.BuildTokenizer.Machine.loopWalk kit.loopKit head exit

/-- The page-bound field at the terminal head is exactly the universal receipt
bound consumed by the sampler handoff. -/
theorem dataPagesBound_terminal
    {FileState : List Decision → HeapState → KernelState → Ptr → Nat → Prop}
    {FrameState : List Decision → HeapState → KernelState → Prop}
    {l : Launch} {entry ds : List Decision} {J : HeapState} {fp : Ptr}
    (head : LoopHead FileState FrameState l entry ds 32000 J fp) :
    ∀ K fixed encodes, Receipts l ds K fixed encodes →
      K.dataPages ≤ beforeSamplerPages :=
  head.dataPagesBound

end ProvableZdr.Llama2c.BuildTokenizer.Machine
