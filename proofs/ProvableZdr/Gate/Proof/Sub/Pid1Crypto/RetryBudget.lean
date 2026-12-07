import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryRows
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Record
import ProvableZdr.Gate.Proof.Pid1Prov.Retry
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Table

/-! # The eight-draw budget at each visit to the retry head -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup
open Sub.Kept Pid1Entries.Phase
open Sub.AttestIoctl.Key

theorem head_anchor_cases {h e} (found : headEntryRow.Anchored h e) :
    e.before.RIP = 0x401447 ∨ e.before.RIP = 0x401dba := by
  rcases found with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · simp only [headEntryRow, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (pc_of_at rfl rfl lo hi)
    · exact .inr (pc_of_at rfl rfl lo hi)
  · cases mem

theorem dec_effect : SlotLoops.OwnStep 0x401db7 fun t u =>
    u.regValue .r15 = (((t.regValue .r15).setWidth 32 - 1).setWidth 64) ∧
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((t.regValue .r15).setWidth 32 - 1) == 0) := by
  refine ⟨fun inv sel ip step => ?_⟩
  have pc : _ = (0x401db7 : BitVec 64) := BitVec.toNat_inj.mp ip
  have eff := (Census.F4011a0P03.row401db7.step inv.endpoint.refined.machine sel pc step).1
  exact ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff), eff.writes,
    eff.flags.2.2.2.1⟩

private theorem guard_effect : SlotLoops.OwnStep 0x401db1 fun t u =>
    u.regValue .r15 = t.regValue .r15 := by
  refine ⟨fun inv sel ip step => ?_⟩
  have pc : _ = (0x401db1 : BitVec 64) := BitVec.toNat_inj.mp ip
  obtain ⟨_, ext, gpr, _⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xf69)
    inv.endpoint.refined.machine sel (by rw [ip]; decide) (by rw [ip]; decide)
    (by rw [pc]; decide +kernel) step
  exact ⟨selected_ext ext sel, reg_gpr gpr _⟩

/-- On arrival at the acceptance test, R15 still has its value at the head of
this iteration. The witness includes the head instruction itself. -/
theorem budget_at_test {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x401db1) :
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x401450 ∧ e.before.regValue .r15 = s.regValue .r15 := by
  have onS : ∃ p ∈ iterationBudgetRow.live, onSpan h (ctxOf s) p :=
    ⟨⟨0x401453, 0x401db1, []⟩, by decide, by change 0x401453 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x401db1; omega, List.nil_prefix⟩
  obtain ⟨pre, e, v, rest, i, eq, invE, dec, selE, anch, regs, _⟩ :=
    iterationBudget_holds inv _ (here_of sel) onS
  have ip := at_anchor (r := iterationBudgetRow) rfl rfl anch
  have kept := own_regs (r := iterationBudgetRow) (pc := 0x401450) (by decide +kernel)
    invE selE (by rw [ip]; rfl) (anchor_step inv eq dec) .r15 (by decide)
  exact ⟨pre, e, rest, v, eq, invE, selE, ip, kept.symm.trans (regs .r15 (by decide)).symm⟩

/-- The initial incoming edge sets the budget at eight. A back edge comes
from an earlier head with the 32-bit decrement and a nonzero result. -/
theorem budget_predecessor {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401450) :
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧ Control.selected e.before ∧
      ((e.before.RIP = 0x401447 ∧ s.regValue .r15 = 8) ∨
       (e.before.RIP = 0x401450 ∧ s.regValue .r15 = (((e.before.regValue .r15).setWidth 32 - 1).setWidth 64)
         ∧ s.regValue .r15 ≠ 0)) := by
  have onS : ∃ p ∈ headEntryRow.live, onSpan h (ctxOf s) p :=
    ⟨Span.at 0x401450, by decide, by change 0x401450 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401450; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre, e, v, rest, i, eq, invE, dec, selE, anch, regs, _, stay, _⟩ :=
    headEntry_holds inv _ (here_of sel) onS
  have reg : s.regValue .r15 = e.after.regValue .r15 := regs _ (by decide)
  have step := anchor_step inv eq dec
  rcases head_anchor_cases anch with initial | back
  · have row := invE.extra.pid1Frames.2.2.2.2.1 selE (Sub.Pid1Stack.row_of_reached
      (by change ReleasePC.reached e.before.RIP.toNat = true; rw [initial]; decide +kernel))
    exact ⟨pre, e, rest, v, eq, invE, selE, .inl ⟨initial,
      reg.trans (Census.Prov.firstDrawRegisters invE selE initial row step).2.1⟩⟩
  · obtain ⟨_, ext, gpr, _⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffff690)
      invE.endpoint.refined.machine selE (by rw [back]; decide) (by rw [back]; decide)
      (by rw [back]; decide +kernel) step
    have rip := Pid1Prov.retry_branch invE.endpoint.refined.machine selE back step
    have nz : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false := by
      cases z : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF
      · rfl
      · rw [z] at rip
        have bad : e.after.RIP.toNat = 0x401dc0 := by rw [rip]; rfl
        obtain ⟨p, mem, lo, hi⟩ := after_on inv onS eq stay (selected_ext ext selE)
          (by rw [bad]; decide +kernel)
        simp only [headEntryRow, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> (simp at lo hi; omega)
    obtain ⟨g, d, suf, vd, hd, sd, pd, id, ⟨out, zf⟩, cap⟩ :=
      SlotLoops.prev_step invE selE (cur := 0x401dba) (by rw [back]; rfl) (by decide +kernel) dec_effect
    obtain ⟨f, b, tail, vb, hb, sb, pb, ib, keep, capB⟩ :=
      SlotLoops.prev_step id sd pd (by decide +kernel) guard_effect
    obtain ⟨p, hdE, mid, vp, hp, ip, sp, pcH, same⟩ := budget_at_test ib sb pb
    have src : d.before.regValue .r15 = hdE.before.regValue .r15 :=
      (SlotLoops.reg_of_cap capB _).trans (keep.trans same.symm)
    have endReg := reg.trans ((reg_gpr gpr _).trans ((SlotLoops.reg_of_cap cap _).trans out))
    rw [SlotLoops.flags_of_cap cap, zf] at nz
    refine ⟨p, hdE, mid ++ b :: tail ++ d :: suf ++ e :: rest, vp, ?_, ip, sp,
      .inr ⟨pcH, by simpa only [src] using endReg, ?_⟩⟩
    · simp [eq, hd, hb, hp, List.append_assoc]
    · rw [endReg]
      intro zero
      have lo := congrArg (BitVec.setWidth 32) zero
      simp at lo
      simp [lo] at nz

/-- At a retry head R15 lies in `1..8`. In particular the 32-bit subtraction
in the predecessor calculation cannot wrap. -/
theorem budget_bounds {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401450) : 0 < (s.regValue .r15).toNat ∧ (s.regValue .r15).toNat ≤ 8 := by
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h s w with
  | ind n ih =>
    obtain ⟨pre, e, rest, v, eq, invE, selE, initial | back⟩ := budget_predecessor inv sel pc
    · rw [initial.2]; decide
    · obtain ⟨pcE, out, nz⟩ := back
      have shorter : pre.length < n := by simp [eq] at len; omega
      obtain ⟨pos, lim⟩ := ih pre.length shorter invE selE pcE rfl
      rw [out] at nz ⊢
      bv_omega

end ProvableZdr.Gate.Proof.Sub.Pid1Crypto
