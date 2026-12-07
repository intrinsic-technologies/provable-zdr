import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAttestSwitch
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ArmsRow
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Attest
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge Sub.Kept
open Sub.AttestIoctl.Doc (jaRow ja_closed armsRow arms_closed)

private theorem earlier_at {h pre e rest} (past : Earlier h)
    (split : h = pre ++ e :: rest) : Earlier pre :=
  fun {a x b} eq => past (tail := b ++ e :: rest) (by simp [split,eq])

theorem ja_row_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ jaRow.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs jaRow ja_closed (by simp [jaRow]) rfl
    (by simp [jaRow]) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ jaRow.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [jaRow] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (Sub.Kept.after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  simp only [jaRow, List.mem_cons, List.not_mem_nil, or_false] at pm
  subst pm
  have ip0 : e0.before.RIP = 0x4011ba := by
    apply BitVec.eq_of_toNat_eq
    change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
    change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
    exact Nat.le_antisymm hi lo
  have flag := guard_falls inv0 (past hEq) (earlier_at past hEq) sel0 ip0 chain
  obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m0 sel0
    (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
  change e0.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
    (JumpForm.jcc32 7 0xed).target e0.before.RIP
    else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
  rw [flag, ip0] at dest
  have dest' : e0.after.RIP = 0x4011c0 := dest.trans (by decide +kernel)
  have selU : Control.selected e0.after :=
    Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])
  obtain ⟨g, p, pm, pon⟩ :=
    after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
  exact not_on_of_all (L := jaRow.live ++ jaRow.anchors) (pc := 0x4011c0) (by decide)
    (by show e0.after.RIP.toNat = _; rw [dest']; rfl) ⟨p, pm, pon⟩

/-- `0x4012ad` (the JA's target) is never reached under the ATTEST chain. -/
theorem ja_never : Never (Span.at 0x4012ad [0x400020, 0x400d48]) := by
  intro h s w inv parts past ctx here on
  exact ja_row_never inv parts past here ⟨_, by simp [jaRow], on⟩

theorem arms_row_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ armsRow.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs armsRow arms_closed (by simp [armsRow]) rfl
    (fun p mem => by
      simp only [armsRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact ja_never) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ armsRow.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [armsRow] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (Sub.Kept.after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  simp only [armsRow, List.mem_cons, List.not_mem_nil, or_false] at pm
  subst pm
  have ip0 : e0.before.RIP = 0x4011c0 := by
    apply BitVec.eq_of_toNat_eq
    change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
    change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
    exact Nat.le_antisymm hi lo
  have rax0 := index_zero inv0 (past hEq) (earlier_at past hEq) sel0 (by rw [ip0]; decide) chain
  have dest := (dispatcher_jump_row inv0 sel0 ip0 ⟨0, by decide⟩ (by rw [rax0]; rfl) step0).1
  have dest' : e0.after.RIP.toNat = 0x4013fd :=
    dest.trans (by decide +kernel : Successor.phaseTarget ⟨0, by decide⟩ = 0x4013fd)
  have selU : Control.selected e0.after :=
    Receive.selected_of_tables sel0 (dispatcher_jump_frame m0 sel0 ip0 step0).1
  obtain ⟨g, p, pm, pon⟩ :=
    after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
  exact not_on_of_all (L := armsRow.live ++ armsRow.anchors) (pc := 0x4013fd) (by decide)
    (by show e0.after.RIP.toNat = _; rw [dest']) ⟨p, pm, pon⟩


private def overflowRow : Row where
  anchors := [⟨0x4036e3,0x40375b,chain⟩]
  live := [.at 0x40398d chain]

set_option maxRecDepth 65536 in
private theorem overflow_closed : overflowRow.closed = true := by kept_closed overflowRow

theorem overflow_never : Never (Span.at 0x40398d chain) := by
  intro h s w inv parts past ctx here on
  obtain ⟨pre,e,v,rest,i,split,inv0,_,active,anchor,_⟩ := Row.holds_of_regs overflowRow overflow_closed
    (by simp [overflowRow]) rfl (by simp [overflowRow]) inv parts past ctx here ⟨_,by simp [overflowRow],on⟩
  rcases anchor with ⟨_,p,mem,lo,hi,under⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    apply arms_row_never inv0 (past split) (earlier_at past split) (.inl (Control.activeContext active.1 active.2))
    exact ⟨⟨0x4030e0,0x40398b,chain⟩,by decide, Nat.le_trans (by decide : 0x4030e0 ≤ 0x4036e3) lo,
      Nat.le_trans hi (by decide : 0x40375b ≤ 0x40398b),under⟩
  · simp [overflowRow] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Attest
