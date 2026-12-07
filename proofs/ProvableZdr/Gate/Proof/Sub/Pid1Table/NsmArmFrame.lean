import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmArmRow
import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmSpillTransport
import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmCopyBounds

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmArm
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources
open KfSigkill.SessionRbxParts

private theorem callerCases : ∀ p ∈ arm.live, ∀ pc ∈ arm.byHand, p.lo ≤ pc → pc ≤ p.hi →
    ∃ c ∈ NsmCopies.callers, p.chain = [c] := by decide +kernel

/-- Every ordinary store in the arm misses the fd. At the three repeat instructions the
dynamic destination comes from the calling memcpy, including the retry paths. -/
private theorem gate_keeps {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (reach : ReleasePC.reached s.RIP.toNat = true)
    {p : Span} (mem : p ∈ arm.live) (live : onSpan h (ThreadContext.capture s) p)
    (step : Engine.step P s (.run i) = .next u es)
    {a : Nat} (lo : 0x447a98 ≤ a) (hi : a < 0x447aa0) : Control.gateByte u a = Control.gateByte s a := by
  have q : arm.Q a := ⟨(0x447a98,0x447aa0),by decide,lo,hi⟩
  by_cases hand : s.RIP.toNat ∈ arm.byHand
  · obtain ⟨c,member,eq⟩ := callerCases p mem _ hand live.1 live.2.1
    have lower := NsmCopies.rep_lower inv src on hand member (eq ▸ live.2.2)
    have frame {pc : BitVec 64} {width : Nat} (spec : WriteCensus.WriteSpec pc (.rep width))
        (ip : s.RIP.toNat = pc.toNat) (small : width ≤ 8) : Control.gateByte u a = Control.gateByte s a := by
      apply (spec inv on (BitVec.eq_of_toNat_eq ip) step).1
      intro may
      rcases LibStores.rep_addr lower small may with bottom | top <;> omega
    change s.RIP.toNat ∈ [0x406807,0x406813,0x40681c] at hand
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hand
    rcases hand with ip | ip | ip
    · exact frame WriteCensus.SpecialRows.w406807 ip (by decide)
    · exact frame WriteCensus.SpecialRows.w406813 ip (by decide)
    · exact frame WriteCensus.SpecialRows.w40681c ip (by decide)
  · obtain ⟨_,_,_,_,writes⟩ := liveOK_parts (Row.closed_live armClosed mem)
    apply own_bytes_of_ok (r := arm) inv (Pid1FdSources.parts_of_src src)
      (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) on reach _ step a q
    intro wk row
    rcases writes (s.RIP,wk) row (has_of_on live) with byHand | ok
    · exact False.elim (hand (by simpa using byHand))
    · exact ok

private theorem spill_since (spill : SlotCalls.OutputSpill) {g : List Edge} {e : Edge} {tail s w a}
    (inv : Invariant installed (g ++ e :: tail) s w) (src : SourceFacts (g ++ e :: tail) s)
    (lo : 0x447a98 ≤ a) (hi : a < 0x447aa0)
    (gate : ∀ pre x post, tail = pre ++ x :: post → ∀ i, x.decision = .run i → Control.selected x.before →
      ReleasePC.reached x.before.RIP.toNat = true → Control.gateByte x.after a = Control.gateByte x.before a) :
    Control.gateByte s a = Control.gateByte e.after a := by
  induction tail generalizing g e with
  | nil => cases (last_segment inv.reached).2; rfl
  | cons x tail ih =>
    have cut : g ++ e :: x :: tail = (g ++ [e]) ++ x :: tail := by simp
    obtain ⟨_,prior⟩ := inv_at inv cut
    have same := spill_kept_of_gate_steps spill prior (src_at src cut) (step_at inv cut) lo hi (gate [] x tail rfl)
    have join : x.before = e.after := by cases (last_segment inv.reached).2; rfl
    rw [cut] at inv src
    exact (ih inv src (fun p y b sp => gate (x :: p) y b (by simp [sp]))).trans
      (same.trans (congrArg (fun t => Control.gateByte t a) join))

/-- The descriptor stored from CONFIG survives the whole ATTEST arm to the encoder entry. -/
theorem fd_at_encoder (frame : Sub.Pid1OpenSites.Pid1FdsFrame) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x402d7e) : memLoad s.external 0x447a98 64 = 0 := by
  have pos : ∃ p ∈ route.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x402d20,0x402d7e,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,i,cut,prior,dec,active,anch,_,_,stay,no⟩ :=
    Row.holds_of_regs _ routeClosed (by simp [route]) rfl (by simp [route,arm]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) pos
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x401400 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := anchor_step inv cut dec
    have written := nsm_spill_at_store frame prior (src_at src cut) active ip step
    have effect := (F4011a0P00.step401400 prior active ip step).1
    have both : Control.selected e.after := ⟨effect.current.trans active.1,effect.task ▸ active.2⟩
    obtain ⟨_,after⟩ := after_inv inv cut
    apply Eq.trans _ written
    apply Receive.memLoad_of_gateByte_eq after.endpoint.refined.machine both inv.endpoint.refined.machine on
      (by decide) (by decide) (by decide)
    intro j small
    change j < 8 at small
    change Control.gateByte s (0x447a98+j) = Control.gateByte e.after (0x447a98+j)
    apply spill_since spill (cut ▸ inv) (cut ▸ src) (by omega) (by omega)
    intro pre x post split k dx selected reached
    obtain ⟨p,member,live⟩ := stay pre x post split _ (here_capture selected) reached
    have inner : h = (g ++ e :: pre) ++ x :: post := by simp [cut,split]
    obtain ⟨_,before⟩ := inv_at inv inner
    rcases List.mem_append.mp member with ordinary | start
    · exact gate_keeps before (src_at src inner) selected reached ordinary live (dx ▸ step_at inv inner)
        (by omega) (by omega)
    · exact False.elim (no pre x post k split dx selected (.inl ⟨reached,p,start,live⟩))
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmArm
