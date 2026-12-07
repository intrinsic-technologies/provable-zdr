import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadEntry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadReturn
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Musl.Stdio.Interior

/-! The builder's FILE calls (fopen, fread, fclose) run inside libc's stdio
closure. The row needs, for each such call made from its frame, a caller frame
and native handoff for the callee's interior, together with the physical
facts at every interior state and at the successor of the first RET.

`StdioInterior` is the single hypothesis the tokenizer row takes for this.
It is discharged by the shared stdio-interior construction (also used by the
checkpoint reader): a walk of the stdio closure keeping `PhysicalFacts` and
`KernelFacts` across its instructions (write certificate), its syscall replies
and timer expiries, with the decode table and the pipe-request exclusion. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

/-- The builder's public FILE calls. -/
def fileCalls : List Sym := ["fopen","fread","fclose"]

/-- The builder's call-entry frame predicate passed as `frameAt` to
    `Musl.Stdio.Interior.ScopedStdioInterior` (`depth = 80`). -/
def tokFrameAt (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (x : State image) : Prop :=
  ∃ J, HeapAt l ds J ∧ TokFrame l entry H₀ ds J x.machine 80

/-- The handoff for one FILE call from an exact row prefix `ds` and state `x`:
    a caller frame and interior invariant `I` with the native handoff, holding
    at the entry, with an expiry reserve within the launch's armed timers, and
    giving the physical facts, kernel facts and receipts (of nested heap calls,
    e.g. fopen's FILE allocation and fclose's free) at every interior state,
    the successor of the first RET included. -/
def FileCallHandoff (l : Launch) (entry : List Decision) (S : CallsSpec false) (c : S.Ctx)
    (ds : List Decision) (x : State image) (outer : List (Frame KernelData)) : Prop :=
  ∃ (F : CallerFrame l instrs (RowStop l .tokenizer (atPrefix l entry))) (I : List Decision → State image → Prop),
    NativeHandoff l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds F I (NativeEnd l instrs S c outer) ∧
    I [] x ∧ F.expiryBudget ≤ armedCount l.initial.external ∧
    ∀ {p y}, I p y → Calls.AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine ∧
      Agrees instrs.lifting y ∧ CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
      (S = regularRead → OrdinaryTravel.NoEntry l ds (ds ++ p))

/-- **The stdio-interior hypothesis of the tokenizer row.** Every FILE call the
    builder makes from its frame (at a call entry, RSP 80 below the row's entry
    RSP), on an exhausted prefix, with its contract's precondition on the
    actual entry store, admits the handoff. -/
def StdioInterior (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs} {ds J x t outer},
    f ∈ fileCalls → SatisfiesCalls image f S → S.pre c v x.machine.external →
    (∀ u rs, ¬ S.exit c l.tid u rs) →
    Thread.enterFn image f v x.machine.external outer = some t →
    (Ladder.trace P l.initial ds).ending = .exhausted → atPrefix l ds = x.machine →
    Agrees instrs.lifting x → Running x l.tid t → OnlyTask x.machine l.tid →
    TokFrame l entry H₀ ds J x.machine 80 → HeapAt l ds J → Calls.AllocatorReplies.PhysicalFacts l x.machine →
    FileCallHandoff l entry S c ds x outer

/-- The facts the interior invariant gives at every interior state and at the
    successor of the first RET. -/
abbrev InteriorFacts (l : Launch) (ds : List Decision) (S : CallsSpec false) (I : List Decision → State image → Prop) : Prop :=
  ∀ {p y}, I p y → Calls.AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine ∧
    Agrees instrs.lifting y ∧ CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
    (S = regularRead → OrdinaryTravel.NoEntry l ds (ds ++ p))

/-- Play one FILE call of the builder from its actual entry, with any return
    continuation that uses only the interior facts at the RET. -/
theorem fileCallToCut {l entry H₀} (stdio : StdioInterior l entry H₀)
    {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs} {ds J x t outer suffix}
    (member : f ∈ fileCalls) (contract : SatisfiesCalls image f S) (pre : S.pre c v x.machine.external)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (entered : Thread.enterFn image f v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (state : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : TokFrame l entry H₀ ds J x.machine 80) (heap : HeapAt l ds J)
    (physical : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (room : armedCount l.initial.external ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop, InteriorFacts l ds S I →
      IndexedResume l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds (ds ++ []) I S c outer suffix) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (suffix + 1 + callsBudget image f S (S.size c)) := by
  obtain ⟨F,I,handoff,start,budget,facts⟩ :=
    stdio member contract pre noExit entered ex state ag run only frame heap physical
  obtain ⟨t',en,game⟩ := contract.budget (S.size c) c v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans entered)
  have body := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  have result := allocatorToCutAndSites handoff body (p := []) (by simpa only [List.append_nil] using ex)
    (by simpa only [List.append_nil] using state) start ag run only (Nat.le_trans budget room) noExit
    (resume I facts)
  simpa only [List.append_nil] using result

end ProvableZdr.Llama2c.BuildTokenizer.Machine
