import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.CallLegs.Heap

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserProofs Spec Concrete Mallocng

/-- The two observations required at the actual endpoint of a decision prefix. -/
structure SiteFacts (l : Launch) (ds : List Decision) : Prop where
  heap : ∀ pc, AtPC l (atPrefix l ds) pc → (pc = 0x40639d ∨ pc = 0x406040) →
    let s := atPrefix l ds
    let n := if pc = 0x406040 then (reg s .rdi).toNat * (reg s .rsi).toNat else (reg s .rdi).toNat
    n ≤ 9223372036854771710 → (∃ H, HeapAt l ds H) ∧
      ∀ H, HeapAt l ds H → dataPages (Memory.space s.external) ≤ H.dataBase + H.dataPages ∧
        CallLegs.RoomAt ⟨HeapState.dataBase, HeapState.dataPages⟩ s.external H (needPages n)
  exit : AtPC l (atPrefix l ds) 0x401040 →
    let m := (atPrefix l ds).external
    CallLegs.ExitReads m ∧ X86Proofs.memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val ∧
      ∃ sp, m.currentSpace? = some sp

/-- At handoff the heap witness is tied to the prefix consumed so far. -/
def SiteBoundary (l : Launch) (c : Cut) (ds : List Decision) : Prop :=
  Here carry l c (atPrefix l ds) ∧ ∃ H, CutState l c ds H

/-- An interval owner either supplies the observations or hands the remaining suffix
to the next owner at the verified cut in this very trace. None denotes the final interval. -/
def SiteInterval (l : Launch) (a : Cut) (b : Option Cut) : Prop :=
  ∀ ds tail, SiteBoundary l a ds → (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted →
    SiteFacts l (ds ++ tail) ∨ ∃ c front rest, b = some c ∧ tail = front ++ rest ∧
      SiteBoundary l c (ds ++ front)

def SiteChain (l : Launch) (a : Cut) : List Cut → Prop
  | [] => SiteInterval l a none
  | b :: bs => SiteInterval l a (some b) ∧ SiteChain l b bs

theorem SiteChain.cover {l a cuts} (chain : SiteChain l a cuts) {ds tail}
    (start : SiteBoundary l a ds) (done_ : (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted) :
    SiteFacts l (ds ++ tail) := by
  induction cuts generalizing a ds tail with
  | nil =>
    rcases chain ds tail start done_ with h | ⟨_, _, _, h, _⟩
    · exact h
    · cases h
  | cons b bs ih =>
    rcases chain.1 ds tail start done_ with h | ⟨c, front, rest, eq, rfl, next⟩
    · exact h
    · cases eq
      rw [← List.append_assoc] at done_ ⊢
      exact ih chain.2 next done_

def siteCuts : List Cut := [.main, .parsed, .checkpoint, .weights, .weightsBack, .checkpointBack,
  .state, .transformerBack, .tokenizer, .tokenizerBack, .sampler, .samplerBack, .chat, .chatBack,
  .freeSampler, .samplerFreed, .freeTokenizer, .tokenizerFreed, .freeTransformer, .transformerFreed,
  .mainBack, .exit]

theorem siteObligations {l} (launch : LaunchFacts l) (chain : SiteChain l .elf siteCuts) :
    HeapRoom accounts l ∧ ShutdownWords l := by
  have start : SiteBoundary l .elf [] :=
    ⟨⟨initialAt l (initialFds l), (Concrete.start launch).1, initialPipeFrame l,
      (Concrete.start launch).2⟩, _, startState launch⟩
  have all {ds : List Decision} (h : (Ladder.trace P l.initial ds).ending = .exhausted) :
      SiteFacts l ds := chain.cover (tail := ds) start h
  constructor
  · apply CallLegs.heapRoom ⟨HeapState.dataBase, HeapState.dataPages⟩
    intro ds tr exhausted pc atPc alloc n valid
    obtain ⟨⟨H, existsH⟩, every⟩ := (all exhausted).heap pc atPc alloc valid
    refine ⟨⟨_, existsH.recorded⟩, ?_⟩
    rintro _ ⟨J, atJ, rfl⟩
    exact ⟨⟨J, rfl, (every J atJ).1, (every J atJ).2⟩⟩
  · apply CallLegs.shutdownWords
    intro s atPc
    obtain ⟨ds, finished, rfl⟩ := atPc.reached
    exact (all finished).exit atPc

end ProvableZdr.Llama2c.Composition
