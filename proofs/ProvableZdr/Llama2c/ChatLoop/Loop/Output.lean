import ProvableZdr.Llama2c.ChatLoop.Loop.Registers

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Output Decode Musl.Fmt

/-- Caller memory, callee admissions and prices for the decoded branch. -/
structure DecodeLayout {K : Knows} {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α)
    (s : Site) (v : Regs) (m : KernelData) (tok base : BitVec 64)
    (session : Musl.Stdio.Session) (H : Mallocng.HeapState) (files : List Musl.Stdio.OpenFileSlot) (phase : Musl.Stdio.InputPhase)
    (B : ScanCall → Nat) (scanBudget printBudget flushBudget : Nat)
    (keep : KernelData → Prop) (history : HistoryRule) : Prop where
  input : Decode.Input s v m tok base
  apart : let bos := Lookup.previous s v==1
    Musl.Stdio.StackApart m files (lookupWrites s bos v++Scan.writes s bos v)
  away : Musl.Stdio.StackApart m files (callWrites s (word v 4))
  afterScan : ∀ k, (let bos := Lookup.previous s v==1
    KeptBytes m k (lookupWrites s bos v++Scan.writes s bos v)) → keep k
  price : ∀ c, Scan.Checked c → reachedScanner s v m base c → B c≤scanBudget
  print : ∀ c w store, Scan.Checked c → reachedScanner s v m base c → c.piece.bytes=selectedBytes s v →
    BeforeFlush s v w →
    (let bos := Lookup.previous s v==1
     Filter.pointer s w=Scan.outputPtr c.piece tok (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32
       then source s v m base+1 else source s v m base)) →
    (let bos := Lookup.previous s v==1
     KeptBytes m store (lookupWrites s bos v++Scan.writes s bos v)) →
    CString store (Filter.pointer s w) (Scan.outputBytes c.piece) →
    Filter.emits (Scan.outputBytes c.piece)=true →
    FileReady (K:=K) tid obs Q acc s .print w store session H files phase (Scan.outputBytes c.piece).length printBudget keep history
  flush : ∀ c w store rs, history.holds rs → Scan.Checked c → reachedScanner s v m base c → keep store →
    BeforeFlush s v w → Memory.space store=Memory.space m → InputWindow session H files phase store →
    Musl.Stdio.outputUsed session store ≤ Musl.Stdio.outputUsed session m+Scan.charge c.piece →
    FileReady (K:=K) tid obs Q (acc++callsObserved obs rs) s .flush w store session H files phase 0 flushBudget keep history

/-- Output call layouts at a reached greedy finish. The branch guards let the
    caller establish only the FILE and scanner preconditions that are used. -/
structure OutputLayout {K : Knows} {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α)
    (s : Site) (v : Regs) (m : KernelData) (tok base : BitVec 64)
    (session : Musl.Stdio.Session) (H : Mallocng.HeapState) (files : List Musl.Stdio.OpenFileSlot) (phase : Musl.Stdio.InputPhase)
    (B : ScanCall → Nat) (scanBudget printBudget flushBudget : Nat)
    (keep : KernelData → Prop) (history : HistoryRule) : Prop where
  decoded : eos s v = false → pending v = false →
      DecodeLayout (K:=K) tid obs Q acc s v m tok base session H files phase B scanBudget printBudget flushBudget keep history
  newline : eos s v = true → Musl.Fmt.Region m (word v 4-8) 8 ∧ Musl.Stdio.StackApart m files [(word v 4-8,8)] ∧
      NoArmedTimer m ∧ ∀ w c, Passed s (pending v) v w → Newline.Args (.eos s) w m c → InputWindow session H files phase c.mem →
        Newline.Layout c session files ∧ (∀ off ∈ [8,16], Newline.Protected c (Musl.Stdio.stdin+off) 8)
  afterLF : eos s v = true → ∀ w c o rs, Passed s (pending v) v w → Newline.Args (.eos s) w m c → Newline.Result c o rs →
      keep o.store ∧ history.holds rs

/-- All sampled outcomes return to the same limit test, or to a certified
    endpoint inside a callee. The continuation gets the selected token, the
    cumulative output cap and the reply history from the branch that ran. -/
theorem outputPosition {K : Knows} {L : Lifting Img.image K} {α : Type} {tid : Tid}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s v m session H files phase prior pos fresh tok base} (st : List (Frame KernelData))
    (idBound : (s.index v).toNat < 32000) (i : (Assistant.index v).toNat < 2^31) (n : (Assistant.length v).toNat < 2^31)
    (steps : pos < Spec.Llama2c.nSteps) (spent : Musl.Stdio.outputUsed session prior ≤ prefixLimit pos)
    (guide : Musl.Stdio.outputUsed session m ≤ Musl.Stdio.outputUsed session prior + guideBytes pos fresh)
    (forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat)
    (window : InputWindow session H files phase m) (task : CallsTaskEntry m tid)
    (keep : KernelData → Prop) (history : HistoryRule) (live : keep m)
    {B : ScanCall → Nat} (scanner : ∀ c, Scan.Checked c → Scan.Runs c (B c))
    (scanBudget printBudget flushBudget b : Nat)
    (layout : OutputLayout (K:=K) tid obs Q acc s v m tok base session H files phase B
      scanBudget printBudget flushBudget keep history)
    (next : ∀ w store rs, AtLimit s v w → keep store → history.holds rs → InputWindow session H files phase store →
      Musl.Stdio.outputUsed session store ≤ prefixLimit (pos+1) → CallsTaskEntry store tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (atAction s .next w store st)) :
    CallsSegment L tid obs Q (max 167 (scanBudget+printBudget+flushBudget+67)+b) acc
      ((s.atPhase .finish Img.place_chat v m).withStack st) := by
  cases stop : eos s v with
  | true =>
    obtain ⟨slot, sep, quiet, geometry⟩ := layout.newline stop
    apply (eosPosition st idBound i n stop steps spent guide forced slot sep window task quiet geometry b
      (fun w c o rs passed args result abi sp _ df win cost current => ?_)).mono (by omega)
    obtain ⟨saved, logged⟩ := layout.afterLF stop w c o rs passed args result
    exact next _ _ rs (afterNewline passed args abi sp df stop idBound) saved logged win cost current
  | false =>
    cases more : pending v with
    | true =>
      obtain ⟨w, ⟨j, hj, path⟩, passed, cost⟩ := suppressedPosition st idBound i n more stop spent guide
      have tail_ := next w m [] (afterSkip passed idBound) live history.empty window cost task
      simp only [callsObserved, List.flatMap_nil, List.append_nil] at tail_
      apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
      exact loc "chat" _ (s.label .finish) _ ForwardSite.lookup (by cases s <;> rfl)
    | false =>
      have noGuide : fresh = false := by
        cases fresh with
        | false => rfl
        | true => exact False.elim (by have hit : pending v = true := decide_eq_true (forced rfl); rw [more] at hit; contradiction)
      have available : Musl.Stdio.outputUsed session m ≤ prefixLimit pos := by
        simpa [noGuide, guideBytes] using Nat.le_trans guide (Nat.add_le_add_right spent _)
      have d := layout.decoded stop more
      apply (decodedPosition d.input idBound i n more stop st window task available d.apart d.away scanner keep history
        d.afterScan scanBudget printBudget flushBudget b d.price d.print d.flush
        (fun _ w store rs logged _ _ _ kept regs _ win cost current =>
          next w store rs (afterFlush regs idBound) kept logged win cost current)).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Loop
