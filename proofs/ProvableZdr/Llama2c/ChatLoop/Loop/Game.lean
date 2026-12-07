import ProvableZdr.Llama2c.ChatLoop.Loop.Induction
import ProvableZdr.Llama2c.ChatLoop.Loop.Model
import ProvableZdr.Llama2c.ChatLoop.Loop.Select

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Output

/-- Admission of the concrete model and output calls at a selected token.
    Each FILE layout refers to the state the actual forward call left. -/
def Admitted {K : Knows} {α : Type} (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α) (c : Context) (s : Site)
    (v : Regs) (m : KernelData) (H : Mallocng.HeapState) (phase : Musl.Stdio.InputPhase)
    (persistent : KernelData → Prop) (history : HistoryRule)
    (B : Musl.Fmt.ScanCall → Nat) (scan print flush : Nat) : Prop :=
  ∃ arrays writes,
    ForwardSite.Input s v m arrays writes ∧
    Musl.Stdio.StackApart m c.files ([(word v 4-8,8)]++writes) ∧
    WriteLayout c H ([(word v 4-8,8)]++writes) ∧
    (∀ k, KeptBytes m k ([(word v 4-8,8)]++writes) → persistent k) ∧
    ∀ out k, ForwardSite.Sampled s v out m → KeptBytes m k ([(word v 4-8,8)]++writes) →
      InputWindow c.session H c.files phase k →
      OutputLayout (K:=K) c.tid obs Q acc s out k (word c.caller.args 6) (memLoad k (word c.caller.args 6) 64)
        c.session H c.files phase B scan print flush (fun z => storedCount c H (Assistant.length v) z ∧ persistent z) history

def positionBudget (scan print flush : Nat) := 7 + modelBudget + max 167 (scan+print+flush+67)

/-- From the first encoded token count, run all 512 positions. The only
    recurrent I/O prefix outside the model/output proofs is one repeated user
    prompt through the assistant count load. It has no recursive continuation
    obligation. Certified terminal endpoints may occur inside that prefix. -/
theorem fromFirstCount {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (c : Context) (st : List (Frame KernelData)) (persistent : KernelData → Prop)
    (logged : List α → Prop) (history : HistoryRule)
    (appendLog : ∀ a rs, logged a → history.holds rs → logged (a++callsObserved obs rs))
    {B : Musl.Fmt.ScanCall → Nat} (scanner : ∀ a, Decode.Scan.Checked a → Decode.Scan.Runs a (B a))
    (scan print flush prompt finish : Nat)
    (calls : ∀ s pos fresh acc v m H phase, pos < 512 → Selected c s pos fresh v m → MemoryAt c m H phase →
      persistent m → logged acc → Musl.Stdio.outputUsed c.session m ≤ prefixLimit pos + guideBytes pos fresh →
      Admitted (K:=K) obs Q acc c s v m H phase persistent history B scan print flush)
    (again : ∀ pos acc v m, 0 < pos → pos < 512 → State c pos v m → persistent m → logged acc →
      (word v 5).setWidth 32 = BitVec.ofNat 32 pos → ∀ b,
      (∀ a w k H phase, CountEntry c true pos w k → MemoryAt c k H phase → persistent k → logged a →
        Musl.Stdio.outputUsed c.session k ≤ Musl.Stdio.outputUsed c.session m + guideBytes pos true →
        CallsSegment L c.tid obs Q b a (Assistant.count true w k st)) →
      CallsSegment L c.tid obs Q (prompt+b) acc (Guide.start .again v m st))
    (endGame : ∀ acc v m, State c 512 v m → persistent m → logged acc →
      CallsSegment L c.tid obs Q finish acc (Limit.finalLine v m st))
    {acc v m H phase prior} (first : CountEntry c false 0 v m) (mem : MemoryAt c m H phase)
    (resource : persistent m) (log : logged acc) (spent : Musl.Stdio.outputUsed c.session prior ≤ prefixLimit 0)
    (guide : Musl.Stdio.outputUsed c.session m ≤ Musl.Stdio.outputUsed c.session prior + guideBytes 0 true) :
    let price := positionBudget scan print flush
    CallsSegment L c.tid obs Q (price+remainingBudget (prompt+price) finish 511) acc (Assistant.count false v m st) := by
  let price := positionBudget scan print flush
  let carry := fun a k => persistent k ∧ logged a
  have execute {s pos fresh a regs k h ph before_ b} (ready : Selected c s pos fresh regs k)
      (held : MemoryAt c k h ph) (alive : persistent k) (observed : logged a) (short : pos<512)
      (cap : Musl.Stdio.outputUsed c.session before_ ≤ prefixLimit pos)
      (fee : Musl.Stdio.outputUsed c.session k ≤ Musl.Stdio.outputUsed c.session before_ + guideBytes pos fresh)
      (next : ∀ out w store rs, ForwardSite.Sampled s regs out k → AtLimit s out w →
        State c (pos+1) w store → carry (a++callsObserved obs rs) store →
        CallsSegment L c.tid obs Q b (a++callsObserved obs rs) (atAction s .next w store st)) :
      CallsSegment L c.tid obs Q (modelBudget+max 167 (scan+print+flush+67)+b) a
        ((ForwardSite.block s regs k).withStack st) := by
    obtain ⟨arrays,writes,admits,apart,safe,keep,layout⟩ :=
      calls s pos fresh a regs k h ph short ready held alive observed (Nat.le_trans fee (Nat.add_le_add_right cap _))
    exact modelToLimit c st admits ready.position held apart ready.stack ready.sampler ready.controls ready.df
      ready.count ready.indexBound ready.forced cap fee safe persistent keep history scanner scan print flush b layout
      (fun out w store rs sampled lim state kept evidence =>
        next out w store rs sampled lim state ⟨kept,appendLog a rs observed evidence⟩)
  have freshGame {later pos a regs k h ph before_ b} (entry : CountEntry c later pos regs k)
      (held : MemoryAt c k h ph) (alive : persistent k) (observed : logged a) (short : pos<512)
      (cap : Musl.Stdio.outputUsed c.session before_ ≤ prefixLimit pos)
      (fee : Musl.Stdio.outputUsed c.session k ≤ Musl.Stdio.outputUsed c.session before_ + guideBytes pos true)
      (next : ∀ model out w store rs,
        (ForwardSite.position (Assistant.computeSite later) model).toNat=pos →
        ForwardSite.Sampled (Assistant.computeSite later) model out k → AtLimit (Assistant.computeSite later) out w →
        State c (pos+1) w store → carry (a++callsObserved obs rs) store →
        CallsSegment L c.tid obs Q b (a++callsObserved obs rs) (atAction (Assistant.computeSite later) .next w store st)) :
      CallsSegment L c.tid obs Q (price+b) a (Assistant.count later regs k st) := by
    obtain ⟨model,⟨j,hj,path⟩,selected⟩ := selectFresh held entry st
    have run := execute selected held alive observed short cap fee (next model · · · · selected.position)
    apply (CallsInvariant.steps (fun loc => ?_) path run).mono (by dsimp [price,positionBudget]; omega)
    exact loc "chat" _ (Assistant.countLabel later) _ ForwardSite.lookup (by cases later <;> rfl)
  apply freshGame first mem resource log (by decide) spent guide
  intro model out w store rs _ sampled lim state kept
  apply fromLimit c st (prompt+price) finish carry (fun a u k h ok => endGame a u k h ok.1 ok.2) _ state kept
    (show (Limit.position .initial w).toNat = 1 from rfl) (by decide) (by decide)
  intro pos a u k positive short head ok bp b next
  cases turn : Limit.wantsUser u with
  | true =>
    simp only [↓reduceIte]
    apply (again pos a u k positive short head ok.1 ok.2 bp (price+b) ?_).mono (by omega)
    intro a' r n h ph entry held alive observed fee
    exact freshGame entry held alive observed short head.spent fee
      (fun model out w store rs rank sample lim state kept => next _ model n out w store rank sample lim state kept)
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨h,ph,held⟩ := head.memory
    obtain ⟨model,⟨j,hj,path⟩,selected⟩ := selectNext head bp short st
    have fee : Musl.Stdio.outputUsed c.session k ≤ Musl.Stdio.outputUsed c.session k + guideBytes pos false := by simp [guideBytes]
    have run := execute selected held ok.1 ok.2 short head.spent fee
      (fun out w store rs sample lim state kept => next _ model k out w store selected.position sample lim state kept)
    apply (CallsInvariant.steps (fun loc => ?_) path run).mono (by dsimp [price,positionBudget]; omega)
    exact loc "chat" _ 34 _ ForwardSite.lookup rfl

end ProvableZdr.Llama2c.ChatLoop.Loop
