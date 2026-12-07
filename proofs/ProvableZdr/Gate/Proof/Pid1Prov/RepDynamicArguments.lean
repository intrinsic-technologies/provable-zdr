import ProvableZdr.Gate.Proof.Pid1Prov.RepCallArguments
import ProvableZdr.Gate.Proof.Sub.Kept.LibRowsSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def loadDestination : Row where
  anchors := [Span.at 0x40262a]
  live := [⟨0x402632,0x4028cd,[]⟩,⟨0x40341a,0x40342c,[]⟩,⟨0x4067f0,0x40681e,[0x40267c]⟩]
  regs := [.r15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem loadDestination_closed : loadDestination.closed = true := by kept_closed loadDestination

theorem loadCopyArguments {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40342c) : s.regValue .rdi = 0x447bb0 ∧ s.regValue .rdx = 65 := by
  obtain ⟨dest,count⟩ := args40342c inv src sel pc
  rw [dest]
  refine ⟨?_,count⟩
  have on : ∃ p ∈ loadDestination.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40341a,0x40342c,[]⟩,by simp [loadDestination],by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,split,prior,dec,sel0,anchor,regs,_⟩ := Row.holds_regs_src
    loadDestination loadDestination_closed (by simp [loadDestination]) rfl (by simp [loadDestination])
      inv src _ (here_capture sel) on
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
  · cases List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x40262a := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := step_at inv split
    rw [dec] at step
    have wr := (F4011a0P04.row40262a.step prior.endpoint.refined.machine sel0 ip step).1.writes
    change e.after.regValue .r15 = e.before.regValue .rsp + _ at wr
    have sp := phaseRsp_eq prior.endpoint.refined.machine sel0 ip (by decide)
    rw [sp] at wr
    exact (regs .r15 (by simp [loadDestination])).trans wr
  · simp [loadDestination] at mem

private theorem predecessor {h s w} {pc q : Nat} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (ip : s.RIP.toNat = pc)
    (edge : incomingOnly pc [q] = true)
    (notSys : Coverage.syscallRows.all (fun r => r.1 + 2 != pc) = true) :
    ∃ (pre : List Edge) (e : Edge) (i : StepInputs) (v : Cursor),
      Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧ Control.selected e.before ∧
      e.before.RIP.toNat = q ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      ThreadContext.capture s = ThreadContext.capture e.after :=
  (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) inv src sel ip edge notSys

private theorem ctxReg {s u : KernelState} (eq : ThreadContext.capture s = ThreadContext.capture u)
    (r : X86.Syntax.Reg) : s.regValue r = u.regValue r := congrArg (fun ctx : ThreadContext => ctx.get r) eq

/-- The length used by the session memcpy passed the measured unsigned comparison. -/
theorem sessionCopyArguments {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40309a) : s.regValue .rdi = 0x5510e9 ∧ (s.regValue .rdx).toNat < 0x363a := by
  refine ⟨LibStores.cpyRdi_atS inv src (here_capture sel) ⟨⟨0x403097,0x40309a,[]⟩,
    by simp [LibStores.cpyRdiRow], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
    by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩,?_⟩
  obtain ⟨_,copy,_,_,ic,sc,ac,pcC,stepC,ctxC⟩ := predecessor (q := 0x403097) inv src sel
    (congrArg BitVec.toNat pc) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,lea,_,_,il,sl,al,pcL,stepL,ctxL⟩ := predecessor (q := 0x403090) ic sc ac pcC
    (by decide +kernel) (by decide +kernel)
  obtain ⟨_,jump,_,_,ij,sj,aj,pcJ,stepJ,ctxJ⟩ := predecessor (q := 0x40308a) il sl al pcL
    (by decide +kernel) (by decide +kernel)
  obtain ⟨_,cmp,_,_,im,sm,am,pcM,stepM,ctxM⟩ := predecessor (q := 0x403084) ij sj aj pcJ
    (by decide +kernel) (by decide +kernel)
  obtain ⟨_,mov,_,_,iv,_,av,pcV,stepV,ctxV⟩ := predecessor (q := 0x403081) im sm am pcM
    (by decide +kernel) (by decide +kernel)
  have copyR := (F4011a0P07.row403097.step ic.endpoint.refined.machine ac (BitVec.eq_of_toNat_eq pcC) stepC).1
  have leaR := (F4011a0P07.row403090.step il.endpoint.refined.machine al (BitVec.eq_of_toNat_eq pcL) stepL).1
  have movR := (F4011a0P07.row403081.step iv.endpoint.refined.machine av (BitVec.eq_of_toNat_eq pcV) stepV).1
  have cmpR := (F4011a0P07.row403084.step im.endpoint.refined.machine am (BitVec.eq_of_toNat_eq pcM) stepM).1
  have pcB : jump.before.RIP = 0x40308a := BitVec.eq_of_toNat_eq pcJ
  have pcA : jump.after.RIP = 0x403090 := (congrArg ThreadContext.RIP ctxJ).symm.trans (BitVec.eq_of_toNat_eq pcL)
  obtain ⟨_,_,jumpRegs,branch⟩ := Receive.jumpForm_step_exact (.jcc32 3 0x2d79) ij.endpoint.refined.machine aj
    (by rw [pcB]; decide) (by rw [pcB]; decide) (by rw [pcB]; decide +kernel) stepJ
  have cf : (StatusFlags.ofRFLAGS jump.before.RFLAGS).CF = true := by
    change jump.after.RIP = (if !(StatusFlags.ofRFLAGS jump.before.RFLAGS).CF then
        (JumpForm.jcc32 3 0x2d79).target jump.before.RIP else BitVec.add jump.before.RIP 6) at branch
    rw [pcA,pcB] at branch
    cases fl : (StatusFlags.ofRFLAGS jump.before.RFLAGS).CF
    · rw [fl] at branch; contradiction
    · rfl
  have flags : jump.before.RFLAGS = cmp.after.RFLAGS := congrArg ThreadContext.RFLAGS ctxM
  have cmpF := cmpR.flags.1
  change (StatusFlags.ofRFLAGS cmp.after.RFLAGS).CF = decide ((cmp.before.regValue .rax).toNat < 0x363a) at cmpF
  rw [flags,cmpF,decide_eq_true_eq] at cf
  have move : mov.after.regValue .r14 = mov.before.regValue .rax := movR.writes
  have ax : mov.after.regValue .rax = mov.before.regValue .rax := movR.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have sameM : cmp.after.regValue .r14 = cmp.before.regValue .r14 := cmpR.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  have sameL : lea.after.regValue .r14 = lea.before.regValue .r14 := leaR.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  have sameJ : jump.after.regValue .r14 = jump.before.regValue .r14 := congrArg (fun g => g[14]) jumpRegs
  have source : copy.after.regValue .rdx = copy.before.regValue .r14 := copyR.writes
  rw [ctxReg ctxC .rdx, source,ctxReg ctxL .r14,sameL,ctxReg ctxJ .r14,sameJ,ctxReg ctxM .r14,sameM,
    ctxReg ctxV .r14,move,← ax,← ctxReg ctxV .rax]
  exact cf

end ProvableZdr.Gate.Proof.Pid1Prov
