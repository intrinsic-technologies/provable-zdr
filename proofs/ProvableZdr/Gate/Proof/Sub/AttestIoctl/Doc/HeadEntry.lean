import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadLeg
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

open MapMaxDraft

/-- The CALL in tstr has a deeper frame than the CALLs in map_max and bstr_max. -/
theorem stack_at_call {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (site : s.RIP.toNat ∈ headSites) : 0x408038 ≤ (s.regValue .rsp).toNat := by
  have parts := Sub.Kept.parts_of_inv inv
  simp only [headSites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with pc | pc | pc
  · change 0x408038 ≤ (stackPtr s).toNat
    rw [Sub.Kept.rsp_exact (v := 0x447990) parts sel pc (by decide +kernel)]
    decide
  · change 0x408038 ≤ (stackPtr s).toNat
    rw [Sub.Kept.rsp_exact (v := 0x4479a0) parts sel pc (by decide +kernel)]
    decide
  · change 0x408038 ≤ (stackPtr s).toNat
    rw [Sub.Kept.rsp_exact (v := 0x4479a0) parts sel pc (by decide +kernel)]
    decide

theorem ok_of_args {a : KernelState} {o d b : Nat} {raw : ByteArray} {pos : Nat} (stk : 0x408038 ≤ (a.regValue .rsp).toNat)
    (args : ArgsF a o 0x18 d b raw pos) : (Env.mk a o d b raw pos).Ok := by
  obtain ⟨_, _, dec, p, ro, rd, rb, oh, dh, bh, od, ob, db⟩ := args
  exact ⟨stk, ro, rd, od, rb, oh, dh, ob, db, bh, by change pos < 2^64; omega, dec⟩

/-- The only write at entry is the return address in the first stack slot. -/
theorem enter_of_stack {a u : KernelState} {h w i es} (inv : Invariant installed h a w)
    (sel : Control.selected a) (site : a.RIP.toNat ∈ headSites)
    (stk : 0x408038 ≤ (a.regValue .rsp).toNat)
    (run : Engine.step P a (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405e70 ∧
    ∀ o d b raw pos, ArgsF a o 0x18 d b raw pos →
      HPos.e70.holds ⟨a, o, d, b, raw, pos⟩ u := by
  have room : (a.regValue .rsp - 8).toNat = (a.regValue .rsp).toNat - 8 := by
    have sp := (a.regValue .rsp).isLt
    rw [BitVec.toNat_sub]
    change (2^64 - 8 + (a.regValue .rsp).toNat) % 2^64 = _
    omega
  simp only [headSites, List.mem_cons, List.not_mem_nil, or_false] at site
  obtain ⟨tbl, pc, sp, _, regs, frame⟩ := AttestEnc.gate_call_direct_mem (target := 0x405e70)
    inv.endpoint.refined.machine sel
    (by rcases site with p | p | p <;> rw [p] <;> decide +kernel)
    (by rcases site with p | p | p <;> rw [p] <;> decide +kernel) run
    (by rw [room]; have := (a.regValue .rsp).isLt; omega)
  refine ⟨Receive.selected_of_tables sel tbl, pc, ?_⟩
  intro o d b raw pos args
  let E : Env := ⟨a, o, d, b, raw, pos⟩
  have ok : E.Ok := ok_of_args stk args
  have spE : u.regValue .rsp = E.sp 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [sp, room, E.sp_toNat]
    rfl
  have mem : Mem E u := by
    intro x hx
    apply frame
    rw [room]
    change ¬ ((_ ∧ _) ∨ (_ ∧ _) ∨ ((a.regValue .rsp).toNat - 56 ≤ x ∧ x < (a.regValue .rsp).toNat)) at hx
    omega
  have eqR (r : X86.Syntax.Reg) (n : Nat) (hr : r ≠ .rsp) (hn : (a.regValue r).toNat = n) :
      u.regValue r = BitVec.ofNat 64 n := by rw [regs r hr, ← hn]; simp
  refine ⟨pc, ⟨eqR _ _ (by decide) args.2.1, regs _ (by decide), regs _ (by decide),
    regs _ (by decide), mem⟩, spE, ⟨eqR _ _ (by decide) args.1, ?_⟩, regs _ (by decide),
    regs _ (by decide), regs _ (by decide)⟩
  exact AttestWord.same (fun j hj => frame _ (by rw [room]; change d + 16 + j < _ ∨ _ ≤ d + 16 + j; have := args.2.2.2.2.2.1; omega))
    (attest_of_word ok.pos args.2.2.1.2.2.1)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
