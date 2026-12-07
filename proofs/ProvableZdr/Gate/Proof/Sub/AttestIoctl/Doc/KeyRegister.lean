import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.KeyRegisterRows
import ProvableZdr.Gate.Census.Rows.F4011a0P06

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.KeyRegister
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept
open Pid1Entries.Phase

private theorem push_origin {h s} {p}
    (mem : p ∈ saved.anchors) (entry : onSpan h (ctxOf s) p) :
    (s.RIP.toNat = 0x4063b2 ∨ s.RIP.toNat = 0x406522) ∧
      ∃ r ∈ literal.live, onSpan h (ctxOf s) r := by
  obtain ⟨lo,hi,chain⟩ := entry
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have pc := Session.rip_of_at lo hi
    exact ⟨.inl pc, ⟨0x4063b0, 0x4063b2, [0x402df9]⟩, by decide,
      by change 0x4063b0 ≤ s.RIP.toNat; rw [pc]; decide, hi, chain⟩
  · have pc := Session.rip_of_at lo hi
    exact ⟨.inl pc, ⟨0x4063b0, 0x4063b2, [0x402e47]⟩, by decide,
      by change 0x4063b0 ≤ s.RIP.toNat; rw [pc]; decide, hi, chain⟩
  · have pc := Session.rip_of_at lo hi
    exact ⟨.inr pc, ⟨0x406520, 0x406522, [0x402e68]⟩, by decide,
      by change 0x406520 ≤ s.RIP.toNat; rw [pc]; decide, hi, chain⟩
  · have pc := Session.rip_of_at lo hi
    exact ⟨.inl pc, ⟨0x4063b0, 0x4063b2, [0x402e89]⟩, by decide,
      by change 0x4063b0 ≤ s.RIP.toNat; rw [pc]; decide, hi, chain⟩
  · have pc := Session.rip_of_at lo hi
    exact ⟨.inr pc, ⟨0x406520, 0x406522, [0x402eab]⟩, by decide,
      by change 0x406520 ≤ s.RIP.toNat; rw [pc]; decide, hi, chain⟩

private theorem saved_value {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (on : ∃ p ∈ saved.live, onSpan h (ctxOf s) p) :
    ∃ (pre : List Edge) (e : Edge) (v : Cursor), pre.length < h.length ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ (∃ p ∈ literal.live, onSpan pre (ctxOf e.before) p) ∧
      memLoad s.external 0x4479b8 64 = e.before.regValue .r14 := by
  obtain ⟨pre,e,v,tail,i,cut,prior,decision,sel,anch,_,bytes,_⟩ :=
    saved_holds inv (ctxOf s) (here_of active) on
  obtain ⟨p,mem,lo,hi,chain⟩ := anchored_at rfl anch
  obtain ⟨atPush,live⟩ := push_origin mem ⟨lo,hi,chain⟩
  have step := anchor_step inv cut decision
  have sp := rsp_in (parts_of_inv prior).frames.2.1 sel
  have write : memLoad e.after.external 0x4479b8 64 = e.before.regValue .r14 ∧ Control.selected e.after := by
    rcases atPush with ip | ip
    · have rip : e.before.RIP = 0x4063b2 := BitVec.eq_of_toNat_eq ip
      rw [ip, show Sub.Pid1Stack.rspIn 0x4063b2 = (0x4479c0,0x4479c0) by decide +kernel] at sp
      have rsp : e.before.regValue .rsp = 0x4479c0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2 sp.1)
      have wr := (effectAt F4063b0.row4063b2 prior sel step rip).writes.2
      change memLoad e.after.external (e.before.regValue .rsp - 8) 64 = _ at wr
      rw [rsp] at wr
      exact ⟨wr,selected_after F4063b0.row4063b2 prior sel step rip⟩
    · have rip : e.before.RIP = 0x406522 := BitVec.eq_of_toNat_eq ip
      rw [ip, show Sub.Pid1Stack.rspIn 0x406522 = (0x4479c0,0x4479c0) by decide +kernel] at sp
      have rsp : e.before.regValue .rsp = 0x4479c0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2 sp.1)
      have wr := (effectAt F406520.row406522 prior sel step rip).writes.2
      change memLoad e.after.external (e.before.regValue .rsp - 8) 64 = _ at wr
      rw [rsp] at wr
      exact ⟨wr,selected_after F406520.row406522 prior sel step rip⟩
  obtain ⟨_,afterInv⟩ := after_inv inv cut
  have read : memLoad s.external 0x4479b8 64 = memLoad e.after.external 0x4479b8 64 :=
    Receive.memLoad_of_gateByte_eq afterInv.endpoint.refined.machine write.2 inv.endpoint.refined.machine
      active (by decide) (by decide) (by decide) (fun j lt => bytes _
        ⟨(0x4479b8,0x4479c0), by decide, by change 0x4479b8 ≤ 0x4479b8 + j; omega,
          by change 0x4479b8 + j < 0x4479c0; change j < 8 at lt; omega⟩)
  exact ⟨pre,e,v,by simp [cut],prior,sel,live,read.trans write.1⟩

private theorem pop_value {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (atPop : s.RIP.toNat = 0x406403 ∨ s.RIP.toNat = 0x406573)
    (on : ∃ p ∈ saved.live, onSpan h (ctxOf s) p)
    (earlier : ∀ {p t v}, p.length < h.length → Invariant installed p t v → Control.selected t →
      (∃ r ∈ literal.live, onSpan p (ctxOf t) r) → t.regValue .r14 = 0x7461747365747441) :
    u.regValue .r14 = 0x7461747365747441 := by
  obtain ⟨pre,e,v,lt,prior,active,span,read⟩ := saved_value inv sel on
  have sp := rsp_in (parts_of_inv inv).frames.2.1 sel
  have pop : u.regValue .r14 = memLoad s.external 0x4479b8 64 := by
    rcases atPop with ip | ip
    · rw [ip, show Sub.Pid1Stack.rspIn 0x406403 = (0x4479b8,0x4479b8) by decide +kernel] at sp
      have rsp : s.regValue .rsp = 0x4479b8 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2 sp.1)
      have wr := (effectAt F4063b0.row406403 inv sel run (BitVec.eq_of_toNat_eq ip)).writes.1
      change u.regValue .r14 = memLoad s.external (s.regValue .rsp) 64 at wr
      rwa [rsp] at wr
    · rw [ip, show Sub.Pid1Stack.rspIn 0x406573 = (0x4479b8,0x4479b8) by decide +kernel] at sp
      have rsp : s.regValue .rsp = 0x4479b8 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2 sp.1)
      have wr := (effectAt F406520.row406573 inv sel run (BitVec.eq_of_toNat_eq ip)).writes.1
      change u.regValue .r14 = memLoad s.external (s.regValue .rsp) 64 at wr
      rwa [rsp] at wr
  exact pop.trans (read.trans (earlier lt prior active span))

private theorem known : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w →
    Control.selected s → (∃ p ∈ literal.live, onSpan h (ctxOf s) p) →
    s.regValue .r14 = 0x7461747365747441 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sel live
    obtain ⟨pre,e,v,tail,i,cut,_⟩ := literal_holds inv _ (here_of sel) live
    simp [cut] at len
  | succ n ih =>
    intro h s w len inv sel live
    obtain ⟨pre,e,v,tail,i,cut,prior,dec,active,anchor,regs,_⟩ := literal_holds inv _ (here_of sel) live
    apply (regs .r14 (by decide)).trans
    have step := anchor_step inv cut dec
    have shorter : pre.length ≤ n := by simp [cut] at len; omega
    obtain ⟨p,member,lo,hi,chain⟩ := anchored_at rfl anchor
    simp only [literal, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (F4011a0P06.row402db4.step prior.endpoint.refined.machine active
        (BitVec.eq_of_toNat_eq (Session.rip_of_at lo hi)) step).1.writes
    · have ip := Session.rip_of_at lo hi
      exact pop_value prior active step (.inl ip)
        ⟨⟨0x4063b4, 0x406403, [0x402df9]⟩, by decide, by change 0x4063b4 ≤ e.before.RIP.toNat; rw [ip]; decide, hi, chain⟩
        (fun lt iv on span => ih (by omega) iv on span)
    · have ip := Session.rip_of_at lo hi
      exact pop_value prior active step (.inl ip)
        ⟨⟨0x4063b4, 0x406403, [0x402e47]⟩, by decide, by change 0x4063b4 ≤ e.before.RIP.toNat; rw [ip]; decide, hi, chain⟩
        (fun lt iv on span => ih (by omega) iv on span)
    · have ip := Session.rip_of_at lo hi
      exact pop_value prior active step (.inr ip)
        ⟨⟨0x406524, 0x406573, [0x402e68]⟩, by decide, by change 0x406524 ≤ e.before.RIP.toNat; rw [ip]; decide, hi, chain⟩
        (fun lt iv on span => ih (by omega) iv on span)
    · have ip := Session.rip_of_at lo hi
      exact pop_value prior active step (.inl ip)
        ⟨⟨0x4063b4, 0x406403, [0x402e89]⟩, by decide, by change 0x4063b4 ≤ e.before.RIP.toNat; rw [ip]; decide, hi, chain⟩
        (fun lt iv on span => ih (by omega) iv on span)
    · have ip := Session.rip_of_at lo hi
      exact pop_value prior active step (.inr ip)
        ⟨⟨0x406524, 0x406573, [0x402eab]⟩, by decide, by change 0x406524 ≤ e.before.RIP.toNat; rw [ip]; decide, hi, chain⟩
        (fun lt iv on span => ih (by omega) iv on span)

theorem atDecoder {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x402f52) : s.regValue .r14 = 0x7461747365747441 :=
  known h.length (Nat.le_refl _) inv sel ⟨⟨0x402dbe,0x402f52,[]⟩, by decide,
    by change 0x402dbe ≤ s.RIP.toNat; rw [pc]; decide,
    by change s.RIP.toNat ≤ 0x402f52; rw [pc]; decide, List.nil_prefix⟩

theorem sessionBase {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : 0x402bdf ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4030d6) : s.regValue .rbx = 0x44e040 :=
  Session.rbx_at h.length (Nat.le_refl _) inv (ctxOf s) (here_of sel)
    ⟨⟨0x402bdf,0x4030d6,[]⟩, by decide +kernel, pc.1, pc.2, List.nil_prefix⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.KeyRegister
