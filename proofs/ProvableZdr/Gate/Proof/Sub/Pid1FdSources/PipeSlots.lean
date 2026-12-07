import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LedgerRow
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved

/-! # Descriptor slots at the three launch pipe calls

The launch arm starts with slots 0 and 1 held and every higher slot free.
Each pipe reply preserves the two held descriptors and can raise the first
guaranteed-free slot by at most two. The third call therefore still has
slots 6 and 7 available, including on a history with an earlier failed reply. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
open Spec Spec.Gate LinuxUser LinuxUser.Machine
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

/-- Slots 0 and 1 are held, and slots from `bound` onwards are free. -/
structure Room (bound : Nat) (L : Ledger) : Prop where
  zero : (L 0).isSome = true
  one : (L 1).isSome = true
  free : ∀ n, bound ≤ n → L n = none

private theorem holds_of_same {L L' : Ledger} {S n} (same : Same S L L')
    (outside : ¬ S n) (held : (L n).isSome = true) : (L' n).isSome = true := by
  obtain ⟨g, old⟩ := Option.isSome_iff_exists.mp held
  obtain ⟨f, new, _, _⟩ := (same n outside).2 g old
  exact Option.isSome_of_eq_some new

/-- The two lowest-free choices lie below `bound + 2`, regardless of earlier holes. -/
theorem Room.piped {bound L L' flags v} (room : Room bound L)
    (piped : Piped flags v L L') : Room (bound + 2) L' := by
  rcases piped with ⟨_, same⟩ | ⟨_, rd, wr, id, reader, writer, _, rdFree, below,
    wrFree, beforeWr, _, _, _, _, _, _, same⟩
  · exact ⟨holds_of_same same not_false room.zero, holds_of_same same not_false room.one,
      fun n le => (same n not_false).1 (room.free n (by omega))⟩
  · have rdBound : rd ≤ bound := Nat.le_of_not_gt fun gt => below bound gt (room.free bound (by omega))
    have wrBound : wr ≤ bound + 1 := by
      apply Nat.le_of_not_gt
      intro gt
      rcases beforeWr (bound + 1) gt with eq | held
      · omega
      · exact held (room.free _ (by omega))
    have outside (n) (held : (L n).isSome = true) : ¬ (n = rd ∨ n = wr) := by
      rintro (rfl | rfl) <;> simp_all
    exact ⟨holds_of_same same (outside 0 room.zero) room.zero,
      holds_of_same same (outside 1 room.one) room.one,
      fun n le => (same n (by omega)).1 (room.free n (by omega))⟩

/-- The backward control-flow rows end at the SYSCALL or at the next CALL.
A row starting at a prior RET ends before the next wrapper so that it contains
no descriptor SYSCALL together with its return. -/
def first : Row where
  anchors := [Span.at 0x402bdf]
  live := [⟨0x402be7, 0x402c16, []⟩, ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
    ⟨0x400100, 0x400115, [0x402c16]⟩]

def secondCall : Row where
  anchors := [Span.at 0x400117 [0x402c16]]
  live := [⟨0x402c1b, 0x402c2e, []⟩]

def thirdCall : Row where
  anchors := [Span.at 0x400117 [0x402c2e]]
  live := [⟨0x402c33, 0x402c3f, []⟩]

def wrapper (site : Nat) : Row where
  anchors := [Span.at site]
  live := [⟨0x400100, 0x400115, [site]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem first_closed : first.closed = true := by kept_closed first
private theorem second_closed : secondCall.closed = true := by kept_closed secondCall
private theorem third_closed : thirdCall.closed = true := by kept_closed thirdCall
private theorem wrapper_closed (site : Nat) (which : site = 0x402c2e ∨ site = 0x402c3f) :
    (wrapper site).closed = true := by rcases which with rfl | rfl <;> decide +kernel

/-- The ledger at a live position comes from the designated anchor instruction. -/
theorem ledger_at_anchor {r : Row} {pc : Nat} {chain : List Nat}
    (closed : r.closed = true) (safe : fdSafe (r.live ++ r.anchors) = true)
    (anchor : r.anchors = [Span.at pc chain])
    (hand : r.byHand = []) (bytes : r.bytes = []) (dead : r.dead = []) (rets : r.returns = [])
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) :
    ∃ g t v, Invariant installed g t v ∧ SourceFacts g t ∧ Control.selected t ∧
      t.RIP.toNat = pc ∧ chain <+: callSites g ∧ pid1FdLedger h = pid1FdLedger g := by
  obtain ⟨g,e,_,v,_,_,before,src,sel,_,⟨p,mem,lo,hi,stack⟩,_,ledger,_⟩ :=
    ledgerRow_anchor closed safe ⟨hand,bytes,dead,rets⟩ inv src here on
  rw [anchor,List.mem_singleton] at mem
  subst p
  exact ⟨g,e.before,v,before,src,sel,Nat.le_antisymm hi lo,stack,ledger⟩

/-- Entry to the launch arm in the repeated session loop. -/
def LaunchEntryRoom : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = 0x402bdf → Room 2 (pid1FdLedger h)

/-- A ledger predicate at PID 1's pipe SYSCALL under a given caller. -/
def AtIssue (site : Nat) (fact : Ledger → Prop) : Prop :=
  ∀ {h s w ctx}, Invariant installed h s w → SourceFacts h s → Here s ctx →
    ctx.RIP.toNat = 0x400115 → [site] <+: callSites h → fact (pid1FdLedger h)

theorem input_issue (entry : LaunchEntryRoom) : AtIssue 0x402c16 (Room 2) := by
  intro h s w ctx inv src here pc chain
  have live : ∃ p ∈ first.live, onSpan h ctx p :=
    ⟨⟨0x400100, 0x400115, [0x402c16]⟩, by decide, by change 0x400100 ≤ ctx.RIP.toNat; omega, Nat.le_of_eq pc, chain⟩
  obtain ⟨g,t,v,old,held,sel,ip,_,same⟩ :=
    ledger_at_anchor first_closed (by decide +kernel) rfl rfl rfl rfl rfl inv src here live
  exact same ▸ entry old held sel ip

private theorem at_return_of_agreement {site : Nat} {beforeFact afterFact : Ledger → Prop} (agree : SourceAgreement) (prior : AtIssue site beforeFact)
    (advance : ∀ {L L' flags v}, beforeFact L → Piped flags v L L' → afterFact L')
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400117) (chain : [site] <+: callSites h) :
    afterFact (pid1FdLedger h) := by
  obtain ⟨pre, x, post, e, v, c, _, before, held, _, ⟨task, found, phase⟩, _, row, back, stack,
    answers, r, _, _, _, eff⟩ := return_effect_of_agreement agree inv src sel (by rw [pc]; decide +kernel)
      (by rw [pc]; decide +kernel)
  have ip : (Pid1Prov.savedIssueContext e).RIP.toNat = 0x400115 := by omega
  rw [ip] at row
  have old := prior before held (.inr ⟨task,e,found,.inl phase,rfl⟩) ip (stack ▸ chain)
  exact advance old (eff.piped (row_number row (by decide +kernel)))

private theorem next_issue_of_agreement {prev site : Nat} {beforeFact afterFact : Ledger → Prop} {path : Row} {lo : Nat}
    (agree : SourceAgreement) (old : AtIssue prev beforeFact)
    (advance : ∀ {L L' flags v}, beforeFact L → Piped flags v L L' → afterFact L')
    (closed : path.closed = true) (safe : fdSafe (path.live ++ path.anchors) = true)
    (anchor : path.anchors = [Span.at 0x400117 [prev]])
    (plain : path.byHand = [] ∧ path.bytes = [] ∧ path.dead = [] ∧ path.returns = [])
    (last : (⟨lo, site, []⟩ : Span) ∈ path.live) (le : lo ≤ site)
    (which : site = 0x402c2e ∨ site = 0x402c3f) : AtIssue site afterFact := by
  intro h s w ctx inv src here pc chain
  have live : ∃ p ∈ (wrapper site).live, onSpan h ctx p :=
    ⟨_, List.mem_singleton_self _, by change 0x400100 ≤ ctx.RIP.toNat; omega, Nat.le_of_eq pc, chain⟩
  have safeWrap : fdSafe ((wrapper site).live ++ (wrapper site).anchors) = true := by
    rcases which with rfl | rfl <;> decide +kernel
  obtain ⟨g,t,v,before,held,sel,ip,_,same⟩ :=
    ledger_at_anchor (wrapper_closed site which) safeWrap rfl rfl rfl rfl rfl inv src here live
  have atCall : ∃ p ∈ path.live, onSpan g (ThreadContext.capture t) p :=
    ⟨_, last, ip.symm ▸ le, Nat.le_of_eq ip, List.nil_prefix⟩
  obtain ⟨g',t',v',before',held',sel',ip',stack,same'⟩ := ledger_at_anchor closed safe anchor
    plain.1 plain.2.1 plain.2.2.1 plain.2.2.2 before held (here_capture sel) atCall
  rw [same, same']
  exact at_return_of_agreement agree old advance before' held' sel' ip' stack

/-- The second pipe issue follows its predecessor's reply and a descriptor-free interval. -/
theorem output_issue_of_agreement {P Q : Ledger → Prop} (agree : SourceAgreement) (old : AtIssue 0x402c16 P)
    (advance : ∀ {L L' flags v}, P L → Piped flags v L L' → Q L') : AtIssue 0x402c2e Q :=
  next_issue_of_agreement agree old advance second_closed (by decide +kernel) rfl
    ⟨rfl,rfl,rfl,rfl⟩ (lo := 0x402c1b) (by decide) (by decide) (.inl rfl)

/-- Recover the saved instruction and the live wrapper caller for a pending pipe allocation. -/
theorem pending_caller {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 293) :
    (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400115 ∧
    ∃ f, (callStack h).head? = some f ∧
      f.edge.before.RIP.toNat ∈ [0x402c16, 0x402c2e, 0x402c3f] ∧
      [f.edge.before.RIP.toNat] <+: callSites h := by
  have found := Option.get_mem call.present
  have phase := Cleanup.phase_of_pending call
  have ⟨row,_⟩ := complete_row src.machine found (.inl phase) 0
  rw [nr] at row
  have uniquePC : ∀ r ∈ Coverage.syscallRows, r.2 = 293 → r.1 = 0x400115 := by decide +kernel
  have pc := uniquePC _ row rfl
  have rip : call.entry.returnPoint.rip = 0x400117 := by
    have sub : call.entry.returnPoint.rip - 2 = (0x400115 : BitVec 64) := BitVec.eq_of_toNat_eq pc
    calc
      _ = call.entry.returnPoint.rip - 2 + 2 := (BitVec.sub_add_cancel ..).symm
      _ = 0x400117 := by rw [sub]; decide
  obtain ⟨_,_,_,f,_,_,head,callers,_⟩ := Pid1Prov.savedPipeCaller_of_table inv src
    ⟨call.task, found, .inl phase⟩ rip
  have chain : [f.edge.before.RIP.toNat] <+: callSites h := by
    unfold callSites
    cases st : callStack h with
    | nil => simp [st] at head
    | cons top tail =>
      obtain rfl : top = f := by simpa [st] using head
      exact ⟨_, rfl⟩
  exact ⟨pc, f, head, callers, chain⟩

/-- Before each pipe allocation, the corresponding upper bound on occupied descriptors. -/
theorem room_at_pipe2_of_agreement (agree : SourceAgreement) (entry : LaunchEntryRoom)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 293) : Room 6 (pid1FdLedger h) := by
  have one : AtIssue 0x402c16 (Room 2) := input_issue entry
  have two : AtIssue 0x402c2e (Room 4) := output_issue_of_agreement agree one (fun a p => a.piped p)
  have three : AtIssue 0x402c3f (Room 6) := next_issue_of_agreement agree two (fun a p => a.piped p) third_closed (by decide +kernel) rfl
    ⟨rfl,rfl,rfl,rfl⟩ (lo := 0x402c33) (by decide) (by decide) (.inr rfl)
  obtain ⟨pc, f, _, callers, chain⟩ := pending_caller inv src call nr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at callers
  have widen {n : Nat} (le : n ≤ 6) (room : Room n (pid1FdLedger h)) : Room 6 (pid1FdLedger h) :=
    ⟨room.zero, room.one, fun k hk => room.free k (Nat.le_trans le hk)⟩
  rcases callers with c | c | c <;> rw [c] at chain
  · exact widen (by decide : 2 ≤ 6) (one inv src (here_pending call) pc chain)
  · exact widen (by decide : 4 ≤ 6) (two inv src (here_pending call) pc chain)
  · exact three inv src (here_pending call) pc chain

theorem pid1Pipe2Site_of_agreement (agree : SourceAgreement) (entry : LaunchEntryRoom)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 293) :
    Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
      ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b := by
  have room := room_at_pipe2_of_agreement agree entry inv src call nr
  exact pid1Pipe2Site_of_ledger (agree inv src) room.zero room.one
    (a := 6) (b := 7) (by decide) (by decide) (by decide) (room.free 6 (by decide)) (room.free 7 (by decide))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
