import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerRows
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.OuterMap
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs Sub.Kept Pid1Entries.Phase Caller

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def dataRow : Row where
    anchors := [Span.at 0x4062f6 (0x402f52 :: ch), Span.at 0x406304 (0x402f52 :: ch)]
    live := [⟨0x402f57, 0x402f84, ch⟩]
    regs := [.rbx, .r14]
    bytes := [(0x447a50, 0x447a69), (0x447b10, 0x447b20), (0x44e040, 0x451040)]

private theorem dataRow_closed : dataRow.closed = true := by kept_closed dataRow

private theorem dataRow_holds {h s w} (inv : Invariant installed h s w) : dataRow.Holds h s :=
  Caller.holds dataRow_closed rfl rfl (by decide +kernel) inv

private def tagRow : Row := slice 0x402f57 0x402f5f 0x402f84 [] [(0x447b10, 0x447b11)]

private theorem tagRow_closed : tagRow.closed = true := by kept_closed tagRow

private theorem tagRow_holds {h s w} (inv : Invariant installed h s w) : tagRow.Holds h s :=
  Caller.holds tagRow_closed rfl rfl (by decide +kernel) inv

private def countRow : Row := slice 0x402f65 0x402f6e 0x402f84 [] [(0x447b18, 0x447b20)]

private theorem countRow_closed : countRow.closed = true := by kept_closed countRow

private theorem countRow_holds {h s w} (inv : Invariant installed h s w) : countRow.Holds h s :=
  Caller.holds countRow_closed rfl rfl (by decide +kernel) inv

private def destRow : Row := slice 0x402f74 0x402f7c 0x402f84 [.rdi] []

private theorem destRow_closed : destRow.closed = true := by kept_closed destRow

private theorem destRow_holds {h s w} (inv : Invariant installed h s w) : destRow.Holds h s :=
  Caller.holds destRow_closed rfl rfl (by decide +kernel) inv

private def decRow : Row := slice 0x402f7c 0x402f84 0x402f84 [.rsi] []

private theorem decRow_closed : decRow.closed = true := by kept_closed decRow

private theorem decRow_holds {h s w} (inv : Invariant installed h s w) : decRow.Holds h s :=
  Caller.holds decRow_closed rfl rfl (by decide +kernel) inv

private theorem rdi_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x402f84) (site : ch <+: Sub.Kept.callSites h) : s.regValue .rdi = 0x447b10 := by
  apply Caller.reg (@destRow_holds) _ inv sel (by rw [pc]; decide) (by rw [pc]; decide) site
  intro g t v i u es iv active atPC step
  have addr : t.RIP = 0x402f74 := BitVec.eq_of_toNat_eq atPC
  have wr := (Census.F4011a0P07.row402f74.step iv.endpoint.refined.machine active addr step).1.writes
  change u.regValue .rdi = t.regValue .rsp + 0x140 at wr
  rw [wr, Key.rsp_body iv active (by rw [atPC]; decide) (by rw [atPC]; decide)]
  rfl

private theorem rsi_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x402f84) (site : ch <+: Sub.Kept.callSites h) : s.regValue .rsi = 0x447a50 := by
  apply Caller.reg (@decRow_holds) _ inv sel (by rw [pc]; decide) (by rw [pc]; decide) site
  intro g t v i u es iv active atPC step
  have addr : t.RIP = 0x402f7c := BitVec.eq_of_toNat_eq atPC
  have wr := (Census.F4011a0P07.row402f7c.step iv.endpoint.refined.machine active addr step).1.writes
  change u.regValue .rsi = t.regValue .rsp + 0x80 at wr
  rw [wr, Key.rsp_body iv active (by rw [atPC]; decide) (by rw [atPC]; decide)]
  rfl

private theorem tag_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x402f84) (site : ch <+: Sub.Kept.callSites h) : Control.gateByte s 0x447b10 ≠ some 1 := by
  have jump : SegC.JccStep 0x402f5f 4 0x4057dd :=
    SegC.jcc32_step 4 0x2878 (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨pre, t, v, i, u, es, iv, active, atPC, st, fall, mem⟩ :=
    Caller.checked (@tagRow_holds) jump (by decide +kernel) (by decide) (by
      intro g t v i u es iv active ip st
      have addr : t.RIP = 0x402f57 := BitVec.eq_of_toNat_eq ip
      have ef := (Census.F4011a0P07.row402f57.step iv.endpoint.refined.machine active addr st).1
      exact ⟨Receive.selected_of_tables active (CryptoBridge.kernelTables_of_effect ef),
        congrArg BitVec.toNat ef.rip⟩)
      inv sel (by rw [pc]; decide) (by rw [pc]; decide) site
  have addr : t.RIP = 0x402f57 := BitVec.eq_of_toNat_eq atPC
  obtain ⟨_, ef, same⟩ := AttestEnc.fast_step_quiet Census.F4011a0P07.row402f57 iv.endpoint.refined.machine active addr st rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (memLoad t.external (t.regValue .rsp + 0x140) 8) 1).ZF := ef.flags.2.2.2.1
  rw [Key.rsp_body iv active (by rw [atPC]; decide) (by rw [atPC]; decide), SegC.cmp_zf] at zf
  rw [SegC.cond4, zf] at fall
  have byte := SegC.byte_of_load iv.endpoint.refined.machine active (a := 0x447b10) (by decide) (by decide)
  rw [mem _ ⟨_, List.mem_singleton_self _, by decide, by decide⟩]
  change Control.gateByte t _ = _ at byte
  change (memLoad t.external 0x447b10 8 == 1) = false at fall
  rw [same, byte]
  intro eq
  exact SegC.byte_ne_one (fun eqw => Bool.noConfusion (fall.symm.trans (beq_iff_eq.mpr eqw))) (Option.some.inj eq)

private theorem count_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x402f84) (site : ch <+: Sub.Kept.callSites h) : wordAt s 0x447b18 1 := by
  have jump : SegC.JccStep 0x402f6e 5 0x4057dd :=
    SegC.jcc32_step 5 0x2869 (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨pre, t, v, i, u, es, iv, active, atPC, st, fall, mem⟩ :=
    Caller.checked (@countRow_holds) jump (by decide +kernel) (by decide) (by
      intro g t v i u es iv active ip st
      have addr : t.RIP = 0x402f65 := BitVec.eq_of_toNat_eq ip
      have ef := (Census.F4011a0P07.row402f65.step iv.endpoint.refined.machine active addr st).1
      exact ⟨Receive.selected_of_tables active (CryptoBridge.kernelTables_of_effect ef),
        congrArg BitVec.toNat ef.rip⟩)
      inv sel (by rw [pc]; decide) (by rw [pc]; decide) site
  have addr : t.RIP = 0x402f65 := BitVec.eq_of_toNat_eq atPC
  obtain ⟨_, ef, same⟩ := AttestEnc.fast_step_quiet Census.F4011a0P07.row402f65 iv.endpoint.refined.machine active addr st rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (memLoad t.external (t.regValue .rsp + 0x148) 64) 1).ZF := ef.flags.2.2.2.1
  rw [Key.rsp_body iv active (by rw [atPC]; decide) (by rw [atPC]; decide), SegC.cmp_zf] at zf
  rw [SegC.cond5, zf] at fall
  have load : memLoad t.external 0x447b18 64 = 1 := by simpa using fall
  apply SegC.word_of_load (a := 0x447b18) iv.endpoint.refined.machine active (by decide) (by decide) load
  intro j lt
  rw [mem _ ⟨_, List.mem_singleton_self _, by omega, by omega⟩]
  exact same _

theorem segment : Seg1 := by
  intro h s w inv sel pc site
  have on : ∃ p ∈ dataRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x402f57 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402f84; rw [pc]; decide, site⟩
  have since := dataRow_holds inv (ctxOf s) (here_of sel) on
  apply SegC.seg_from (r := dataRow) (by decide) rfl (by decide +kernel) inv since
  intro pre e v rest i eq iv dec active ret regs mem
  have kept : ∀ a, DecodeBytes a → Control.gateByte s a = Control.gateByte e.after a := by
    intro a within
    apply mem
    rcases within with m | m | m
    · exact ⟨(0x447a50, 0x447a69), by decide, m⟩
    · exact ⟨(0x447b10, 0x447b20), by decide, m⟩
    · exact ⟨(0x44e040, 0x451040), by decide, m⟩
  have sig := tag_at inv sel pc site
  have cnt := count_at inv sel pc site
  have tag : Control.gateByte e.after 0x447b10 ≠ some 1 := by
    rwa [← kept _ (Or.inr (Or.inl (by decide)))]
  have count : wordAt e.after 0x447b18 1 := by
    apply SealSite.bytesAt_of_same cnt (by rw [SegC.little_size]; decide)
    intro j lt
    rw [SegC.little_size] at lt
    exact (kept _ (Or.inr (Or.inl (by omega)))).symm
  exact ⟨⟨kept, regs .rbx (by decide), rdi_at inv sel pc site, rsi_at inv sel pc site⟩, regs .r14 (by decide), tag, count⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.OuterMap
