import ProvableZdr.Gate.Proof.Pid1Prov.EncoderCopyInputs

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept Receive AttestEnc

private def headInputs (p : EncodeField) : Row where
  anchors := [Span.at p.call.toNat]
  live := [⟨p.entry.toNat,(p.entry + 0x16).toNat,[p.call.toNat]⟩]
  regs := [.rdx,.rdi]
  bytes := [(0x447a50,0x447a68)]

set_option maxRecDepth 65536 in
private theorem headRows (p : EncodeField) : (headInputs p).closed = true ∧
    ((headInputs p).live.all (fun span => PhaseSrc.noSys span && PhaseSrc.noCrypto span)) = true := by
  cases p <;> decide +kernel

/-- The selected nested call to Encoder::head retains the descriptor initialized
for this dispatcher field and the field's exact source byte count. -/
theorem encoderHeadInputs_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4063c6 ∨ s.RIP = 0x406536) :
    ∃ p : EncodeField, [p.call.toNat] <+: callSites h ∧
      AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a58 0xa0 ∧
      AttestWord s 0x447a60 (BitVec.ofNat 64 p.cursor) ∧ s.regValue .rdi = 0x447a50 ∧
      s.regValue .rdx = BitVec.ofNat 64 p.count ∧ (s.regValue .rdx).toNat ≤ 255 := by
  obtain ⟨p,ip,chain⟩ := EncoderCallKind.head.field inv src sel pc
  have onRow : ∃ span ∈ (headInputs p).live, onSpan h (ThreadContext.capture s) span :=
    ⟨_,List.mem_singleton_self _,by change p.entry.toNat ≤ s.RIP.toNat; rw [ip]; cases p <;> decide,
      by change s.RIP.toNat ≤ (p.entry+0x16).toNat; rw [ip]; exact Nat.le_refl _,chain⟩
  obtain ⟨pre,e,v,rest,j,split,prior,dec,on,anchor,regs,bytes,_,_⟩ :=
    (headInputs p).holds_src (headRows p).1 (by intro a mem; cases mem)
      (fun span mem => by
        have both := List.all_eq_true.mp (headRows p).2 span mem
        simp only [Bool.and_eq_true] at both
        exact PhaseSrc.calls_quiet both.1 both.2) (by intro a mem; cases mem) inv src _ (here_capture sel) onRow
  have caller : e.before.RIP = p.call := by
    rcases anchor with ⟨_,span,mem,lo,hi,_⟩ | ⟨span,mem,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    · cases mem
  have full : Invariant installed (pre ++ e :: rest) s w := split ▸ inv
  obtain ⟨vAfter,post⟩ := attest_after_edge full
  have eq : (⟨e.before,.run j,e.after,e.events⟩ : Edge) = e := by rw [← dec]
  have entered := p.entered prior (src_prefix src split) on caller (PhaseSrc.anchor_step inv split dec) (eq ▸ post)
  have transport {a : Nat} {v : BitVec 64} (lo : 0x447a50 ≤ a) (hi : a+8 ≤ 0x447a68)
      (word : AttestWord e.after a v) : AttestWord s a v := by
    intro j hj
    exact (bytes _ ⟨(0x447a50,0x447a68),List.mem_singleton_self _,by dsimp; omega,by dsimp; omega⟩).trans (word j hj)
  have dx : s.regValue .rdx = BitVec.ofNat 64 p.count :=
    (regs .rdx (by simp [headInputs])).trans entered.dx
  refine ⟨p,chain,transport (by decide) (by decide) entered.ptr, transport (by decide) (by decide) entered.cap,
    transport (by decide) (by decide) entered.cur,(regs .rdi (by simp [headInputs])).trans entered.di,dx,?_⟩
  rw [dx]; cases p <;> decide

end ProvableZdr.Gate.Proof.Pid1Prov
