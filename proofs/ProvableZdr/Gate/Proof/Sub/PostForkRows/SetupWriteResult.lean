import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupWriteCall

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open X86.UserProcess X86.Helpers Kept Kept.RegRows.R4011a0P08 Pid1Prov Pid1OpenSites.NoChild

private abbrev positive (s : KernelState) := 0 < (s.regValue .rax).toInt
private abbrev dataClear (s : KernelState) := (s.regValue .rdx).extractLsb' 0 8 = 0
private abbrev countClear (s : KernelState) := (s.regValue .rcx).extractLsb' 0 8 = 0

private theorem resultPositive : AtTest 0x40338a positive := by
  have r37e : AtTest 0x40337e positive := writeCont atWriteCall
  have r382 : AtTest 0x403382 positive := keepReg 0x40337e .rax (fun x => 0 < x.toInt)
    (keeps_fast F4011a0P08.row40337e reg40337e .rax (by decide)) r37e
  have r384 : AtTest 0x403384 positive := keepReg 0x403382 .rax (fun x => 0 < x.toInt) (keeps_jump .rax) r382
  have r387 : AtTest 0x403387 positive := keepReg 0x403384 .rax (fun x => 0 < x.toInt)
    (keeps_fast F4011a0P08.row403384 reg403384 .rax (by decide)) r384
  intro h s w
  exact keepReg 0x403387 .rax (fun x => 0 < x.toInt) (keeps_fast F4011a0P08.row403387 reg403387 .rax (by decide)) r387

private theorem atResultByte : AtTest 0x40338a dataClear := by
  intro h s w inv sel pc zero
  obtain ⟨f,st⟩ := postWriteAt inv inv.sourceFacts sel (by rw [pc]; decide)
  have dl := st.hdl (by rw [pc]; decide)
  have ax := st.hrax (by rw [pc]; decide)
  cases f with
  | true => simp [dataClear,dl] at zero
  | false =>
    have ⟨lo,hi⟩ := st.hr13Pos (by rw [pc]; decide)
    change s.regValue .rax = s.regValue .r13 at ax
    apply resultPositive inv sel pc
    change 0 < (s.regValue .rax).toInt
    rw [ax,BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))]
    omega

private theorem beforeOr : AtTest 0x403390 dataClear := by
  have prev : AtTest 0x40338d dataClear := keepReg 0x40338a .rdx (fun x => x.extractLsb' 0 8 = 0)
    (keeps_fast F4011a0P08.row40338a reg40338a .rdx (by decide)) atResultByte
  intro h s w
  exact keepReg 0x40338d .rdx (fun x => x.extractLsb' 0 8 = 0)
    (keeps_fast F4011a0P08.row40338d reg40338d .rdx (by decide)) prev

private def wipeStatus : Row where
  anchors := [Span.at 0x403390]
  live := [⟨0x403392,0x4033e7,[]⟩]
  regs := [.rcx]

set_option maxRecDepth 100000 in
private theorem wipeStatusClosed : wipeStatus.closed = true := by kept_closed wipeStatus

/-- The wipe loop preserves CL. A clear CL after the OR requires a clear write-result byte before it. -/
private theorem afterWipe : AtTest 0x4033e7 countClear := by
  intro h s w inv sel pc zero
  apply rowFromValues (r := wipeStatus) inv (Row.holds_regs_src wipeStatus wipeStatusClosed (by simp [wipeStatus]) rfl
    (by simp [wipeStatus]) inv inv.sourceFacts) (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x403392,0x4033e7,[]⟩,by decide,by change 0x403392 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4033e7; rw [pc]; decide,List.nil_prefix⟩ (by decide +kernel)
  intro pre e v i before on anchor ran regs
  have ip : e.before.RIP = 0x403390 := BitVec.eq_of_toNat_eq (anchorPC (r := wipeStatus) rfl rfl anchor)
  have solo := dispatcher_solo before.endpoint on (by rw [ip]; decide +kernel)
  obtain ⟨holds,_,_,_,_⟩ := Launch.prep_pure_step Launch.prepRow403390 before.endpoint.refined.machine solo ip
    rfl (by decide +kernel) ran
  have hw : e.after.regValue .rcx = mergeGPR 8
      (((Operand.reg 1 : Operand 8).read (attemptState e.before i.bits)) |||
       ((Operand.reg 2 : Operand 8).read (attemptState e.before i.bits))) (e.before.regValue .rcx) := holds.writes
  have same : s.regValue .rcx = e.after.regValue .rcx := regs .rcx (by decide)
  change (s.regValue .rcx).extractLsb' 0 8 = 0 at zero
  rw [same,hw,Launch.mergeGPR8_extract] at zero
  have bits : (e.before.regValue .rcx).extractLsb' 0 8 ||| (e.before.regValue .rdx).extractLsb' 0 8 = 0 := zero
  exact beforeOr before on ip (BitVec.or_eq_zero_iff.mp bits).2

private theorem beforeErrorBranch : AtTest 0x4033e9 (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true) := by
  intro h s w inv sel pc
  apply clearBack inv sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true) (flagView (·.ZF = true))
  intro pre t v i u es _ before on solo mem ran
  have ip : t.RIP = 0x4033e7 := pred1 mem (by decide +kernel)
  obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow4033e7 before.endpoint.refined.machine solo ip
    rfl (by decide +kernel) ran
  have hz := Launch.testFlags8_self_z holds.flags
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((t.regValue .rcx).extractLsb' 0 8 == 0) at hz
  exact ⟨by unfold KernelTables; rw [ext],fun _ q => afterWipe before on ip (beq_iff_eq.mp (hz.symm.trans q))⟩

theorem writePassed : AtPC 0x4033ef := by
  intro h s w
  refine fallthrough (target := 0x4033ef) (p := 0x4033e9) 5 0x2bc ?_
  intro pre t v prior on ip flag
  exact beforeErrorBranch prior on ip (by simpa [condHolds] using flag)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
