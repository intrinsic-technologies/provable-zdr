import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerBudget
import ProvableZdr.Llama2c.ChatLoop.ChatSyscallReplies
import ProvableZdr.Llama2c.Parts.Chat
import ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt
import ProvableZdr.Llama2c.ChatLoop.SelectedLedger
import ProvableZdr.Llama2c.ChatLoop.EncodeSiteFacts
import ProvableZdr.Llama2c.CallLegs.InvocationReceipts

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop
open Certificates.ChatCode.RegisteredExt

/-- Prefix correspondence and machine facts for a state of the physical walk. -/
abbrev ChatPhysInv := Llama2c.ChatLoop.ChatPhysInv

/-- All receipt histories are bounded by the incoming sampler census plus
    the token array, the lazy sorted table and the charged scratch visits. -/
def chatPageCap (visits : Nat) : Nat :=
  ProvableZdr.Llama2c.Main.BuildTokenizerSampler.afterSamplerPages + Budget.need 4608 + Budget.need 512000 + visits * Budget.need 57

abbrev ChatPages (l : Launch) (q : List Decision) (visits : Nat) : Prop :=
  ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPagesAt l q (chatPageCap visits)

theorem chatPagesAtCut {l ds H} (cut : CutState l .chat ds H) : ChatPages l ds 512 := by
  intro J ns k recorded
  exact Nat.le_trans (cut.extra.receiptPages J ns k recorded) (by unfold chatPageCap; omega)

/-- The receipts still open at the current prefix, the most recent selected
heap, and the completed ledger on returning to the physical main frame. -/
structure ChatWalkLedger (l : Launch) (ds : List Decision) (H : HeapState)
    (p : List Decision) (x : State Img.image) : Prop where
  log : ∃ active, InvocationLedger l ds (ds ++ p) x active [] ∧
    ∀ a ∈ active,
      (∀ r : InvocationReturn, r.call = a → r.First l → r.Physical l) ∧
      (a.key.request = some 57 → ChatPages l a.key.entry 511)
  selected : ∃ before rest J fixed visits, p = before ++ rest ∧
    ChatLedgerAt l (ds ++ before) J fixed visits ∧ NoReturn l (ds ++ before) rest
  encodeCharges : ChatPages l (ds ++ p) 512
  site : SiteFacts l (ds ++ p)
  returned : ∀ out, Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back out []) →
    let a := chatActivationAt l ds H
    (∃ J t sorted, Public.MainFrame a.env a.session.ckpt a.tp J out t sorted ∧
      HeapAt l (ds ++ p) J ∧ BudgetAt l .chatBack J) ∧
    RowReceiptLog l ds (ds ++ p) []

/-- Discharge the terminal walk fields using the matching native post and
    the ledger at this exact physical successor. -/
theorem ChatWalkLedger.atMainReturn {l ds H p x out rs}
    (ledger : ChatWalkLedger l ds H p x) (cut : CutState l .chat ds H)
    (back : Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back out []))
    (post : Public.Normal (chatActivationAt l ds H) out rs)
    (agrees : Agrees Img.instrs.lifting x) (phys : ChatPhysInv l x.machine)
    (ex : (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted)
    (machine : atPrefix l (ds ++ p) = x.machine) :
    RowStop l .chat (atPrefix l ds) x.machine ∧ SiteBoundary l .chatBack (ds ++ p) := by
  obtain ⟨⟨J, t, sorted, frame, heap, budget⟩, log⟩ := ledger.returned out back
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, before⟩ := post.mainFrame
  have rest : ChatNormalReturnRest l ds (ds ++ p) J :=
    ⟨heap, log.receipts, budget, machine ▸ phys.kernel⟩
  have row := chatNormalRowReturn cut post hp frame before.1 before.2.1 before.2.2.1 before.2.2.2
    (machine ▸ ScratchDepth.Interior.running_relation agrees back) agrees back ex machine rfl
    (machine ▸ phys.safe) rest
  exact ⟨row.back cut ex machine phys.pipe, row.boundary cut ex (machine ▸ phys.pipe)⟩

/-- Boundaries that update the call log on an instruction step. -/
def ChatPending (l : Launch) (x : State Img.image) : Prop :=
  ∃ f site cont stack regs, PendingCall x l.tid f site cont stack regs

def ChatAllocatorRet (l : Launch) (x : State Img.image) (d : Decision) : Prop :=
  ∃ u, Running x l.tid u ∧ u.fn ∈ Mallocng.ScratchDepth.Interior.allocatorNames ∧
    AllocatorRetDecision l u.stack x d

/-- Bounded residual call execution or completed main handoff. The rank uses
the same native reply log as the physical prefix, including at pending calls. -/
structure ChatWalkInv (l : Launch) (ds : List Decision) (H : HeapState)
    (p : List Decision) (x : State Img.image) : Prop where
  reach : ChatWalkReach l ds p x
  phys : ChatPhysInv l x.machine
  agrees : Agrees Img.instrs.lifting x
  exhausted : (Ladder.trace Spec.P l.initial (ds ++ p)).ending = .exhausted
  machine : atPrefix l (ds ++ p) = x.machine
  boundary : RowStop l .chat (atPrefix l ds) x.machine → SiteBoundary l .chatBack (ds ++ p)
  pipeRequest : ∀ e, PendingPipe l x.machine e → Nonempty (PipeRequest l x.machine e)
  pendingMember : ∀ {f site cont stk regs}, PendingCall x l.tid f site cont stk regs → chatAllocMember f
  runningMember : ¬ RowStop l .chat (atPrefix l ds) x.machine →
    ∀ {u}, Running x l.tid u → chatAllocMember u.fn
  progress : RowStop l .chat (atPrefix l ds) x.machine ∨
    ∃ n acc, n ≤ callsBudget Img.image "chat" (Public.spec ((chatCosts l).toPublic l)) 0 + 1 ∧
      NativeReplies l ds (ds ++ p) acc ∧ Musl.Stdio.Interior.ScopedRankMayFault l
        (Public.spec ((chatCosts l).toPublic l)) (chatActivationAt l ds H) mainCaller n acc x
  ledger : ChatWalkLedger l ds H p x

end ProvableZdr.Llama2c.Parts.Chat
