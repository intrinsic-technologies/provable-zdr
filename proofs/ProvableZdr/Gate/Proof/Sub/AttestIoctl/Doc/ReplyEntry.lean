import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerRows
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.IoctlReply
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4000e0

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup Sub.Kept Pid1Entries.Phase

private def replyRow : Row where
  anchors := [Span.at 0x4000f8 (0x402efc :: ch)]
  live := [Span.at 0x402f01 ch]
  regs := [.rax]
  bytes := [(0x447a68, 0x447a70), (0x44e040, 0x451040)]

private theorem replyRow_closed : replyRow.closed = true := by kept_closed replyRow

/-- The successful wrapper RET and passive decisions up to the first caller
instruction preserve the observed response and its length. -/
theorem replyEntry {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402f01) (chain : ch <+: callSites h) (zero : s.regValue .rax = 0) :
    ∃ raw : ByteArray, (∀ doc, document raw = some doc → Carry h doc) ∧ raw.size ≤ 12288 ∧
      wordAt s 0x447a68 raw.size ∧ bytesAt s 0x44e040 raw := by
  have on : ∃ p ∈ replyRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x402f01 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402f01; rw [pc]; decide, chain⟩
  obtain ⟨hist,e,c,rest,i,cut,prior,dec,active,anchor,regs,bytes,stay,_⟩ :=
    Caller.holds replyRow_closed rfl rfl (by decide +kernel) inv (ctxOf s) (here_of sel) on
  obtain ⟨p,mem,lo,hi,site⟩ := anchored_at rfl anchor
  change p ∈ [Span.at 0x4000f8 (0x402efc :: ch)] at mem
  obtain rfl := List.mem_singleton.mp mem
  have ip : e.before.RIP.toNat = 0x4000f8 := Nat.le_antisymm hi lo
  have step := anchor_step inv cut dec
  have rax := RegRows.R4000e0.reg4000f8 prior active ip step .rax (by decide)
  have same : s.regValue .rax = e.before.regValue .rax := (regs .rax (by decide)).trans rax
  have ext := (gate_ret_step prior.endpoint.refined.machine active (by rw [ip]; decide)
    (by rw [ip]; decide) (by rw [ip]; decide +kernel) step).2.2
  obtain ⟨pre,post,raw,split,quiet,sent,bound,word,stored⟩ :=
    ioctlReplyAtBounded prior active ip site (same ▸ zero)
  have kept (a : Nat) (member : replyRow.Q a) : Control.gateByte s a = Control.gateByte e.before a :=
    (bytes a member).trans (by unfold Control.gateByte; rw [ext])
  refine ⟨raw, ?_, bound, ?_, ?_⟩
  · intro doc decoded
    have carry : Carry hist doc := ⟨pre,post,split,sent doc decoded,quiet⟩
    exact (carry.extend (row_quiet' (r := replyRow) (by decide +kernel) (cut ▸ inv) active stay)).of_eq cut
  · apply Receive.bytesAt_of_gateBytes inv.endpoint.refined.machine sel
    intro j
    have lt : j.val < 8 := Nat.lt_of_lt_of_eq j.isLt (SegC.little_size _)
    exact (kept _ ⟨(0x447a68,0x447a70), by decide, by omega, by omega⟩).trans
      (Receive.gateByte_of_bytesAt word j.val j.isLt)
  · apply Receive.bytesAt_of_gateBytes inv.endpoint.refined.machine sel
    intro j
    have lt := j.isLt
    exact (kept _ ⟨(0x44e040,0x451040), by decide, by omega, by omega⟩).trans
      (Receive.gateByte_of_bytesAt stored j.val j.isLt)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
