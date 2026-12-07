import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.IterationDraw
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.PublicFlags
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AcceptOrigin

/-! # Exactly one rejected draw precedes the retry decrement -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup Receive Sub.Kept Pid1Entries.Phase
open Sub.AttestIoctl.Key

private def rejectPath : InstructionPath :=
  ⟨fun j => ([0x401db1,0x401db7] : List (BitVec 64)).getD j 0,1⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem rejected_at_test (cov : GateTransferCoverage) (image : ImageCertificate .p256)
    (publicCall : Crypto.AtCall Crypto.publicOp)
    (negative : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x4017dd → Classified false g)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401db1) (zero : r14b s = 0) : Classified false h := by
  have onS : ∃ p ∈ Sub.Pid1Crypto.acceptFlagRow.live, onSpan h (ctxOf s) p :=
    ⟨⟨0x401934,0x401db7,[]⟩,by decide,by change 0x401934 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401db7; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,rest,i,eq,src,dec,on,anch,regs,_,stay,_⟩ :=
    Sub.Pid1Crypto.acceptFlag_holds inv _ (here_of sel) onS
  rcases flag_anchor_cases anch with ip | ip
  · have pos := public_accept_byte cov image publicCall src on ip (anchor_step inv eq dec)
    have same : s.regValue .r14 = e.after.regValue .r14 := regs _ (by decide)
    unfold r14b at zero pos
    rw [same,pos] at zero
    cases zero
  · have quiet := quiet_from_anchor inv eq src on dec
      (selected_outside_no_child src on (by rw [ip]; decide)) (by decide +kernel) stay
    exact eq ▸ (negative src on ip).extend quiet

/-- A nonempty iteration, including the executed head, has one rejected draw
and still has the head's R15 before the decrement. -/
def RejectedIteration (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre mov rest v b, h = pre ++ mov :: rest ∧ Invariant installed pre mov.before v ∧
    Control.selected mov.before ∧ mov.before.RIP = 0x401450 ∧
    (∀ x ∈ mov :: rest, AttestDrawEdge x) ∧ (rxAt installed (mov :: rest)).draws = [b] ∧
    b.size = 32 ∧ Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b = none ∧
    mov.before.regValue .r15 = s.regValue .r15

theorem rejected_at_decrement (handlers : Census.Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn)
    (rets : Pid1RetAlignedOwn) (census : AttestSiteSteps MachineInv) (heads : LastDrawCompletionHead)
    (image : ImageCertificate .p256) (secretCall : Crypto.AtCall Crypto.secretOp)
    (publicCall : Crypto.AtCall Crypto.publicOp) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401db7) :
    RejectedIteration h s := by
  have inc : NoExceptionalIncoming rejectPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  obtain ⟨g,e,tail,v,i,eq,src,_,on,ip,step,idle,carry⟩ := inc.last_step inv ⟨0,by decide⟩
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩ (by decide) (by decide)
  change e.before.RIP = 0x401db1 at ip
  obtain ⟨_,ext,gpr,rip⟩ := jumpForm_step_exact (.jcc32 5 0xf69) src.endpoint.refined.machine on
    (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) step
  have view := carry (by unfold CryptoBridge.KernelTables; rw [ext])
  have dest : e.after.RIP = 0x401db7 := by rw [←pc,view.cpu]
  have zf : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = true := by
    cases flag : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF
    · have tk : e.after.RIP = 0x402d20 := by rw [rip,ip]; simp [condHolds,flag]; decide
      exact absurd (dest.symm.trans tk) (by decide)
    · rfl
  obtain ⟨_,test,_,_,_,_,_,_,⟨flags,same⟩,cap⟩ := SlotLoops.prev_step src on
    (cur := 0x401db1) (by rw [ip]; rfl) (by decide +kernel) test401dae
  rw [SlotLoops.flags_of_cap cap,flags] at zf
  have zero : r14b e.before = 0 := by
    unfold r14b; rw [SlotLoops.reg_of_cap cap,same]; exact beq_iff_eq.mp zf
  obtain ⟨bad,size,⟨p,mid,_,_,split,_,_,_,_,seen⟩,failed⟩ := rejected_at_test cov image publicCall
    (fun iv se addr => scalar_draw_at_arm handlers machine cov visible live rets census
      (LastDrawCompletionHead.to_head heads) image secretCall false iv se addr) src on ip zero
  obtain ⟨b,last⟩ := last_head_at_test cov (fun iv se addr ax =>
    last_head_at_comparison handlers machine cov visible live rets census heads
      (attest_getrandom_from_origin attestReturnOrigin) iv se addr ax) src on ip
  obtain ⟨pre,mov,rest,vm,cut,old,sm,pm,edges,one,budget⟩ := iteration_draw_budget src on ip last
  have draws : (rxAt installed p).draws ++ [bad] = (rxAt installed pre).draws ++ [b] := by
    rw [←seen,←one,←draws_append,←draws_append,←split,←cut]
  have id : bad = b := by simpa using congrArg List.getLast? draws
  subst bad
  have no : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b = none := by
    cases d : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b <;> simp_all
  have quiet := quiet_own_idle inv eq src on (by rw [ip]; decide) idle
  refine ⟨pre,mov,rest ++ e :: tail,vm,b,by simp [eq,cut],old,sm,pm,?_,?_,size,no,?_⟩
  · intro x mem; change x ∈ (mov :: rest) ++ e :: tail at mem
    exact (List.mem_append.mp mem).elim (edges x) (quiet.1 x)
  · change (rxAt installed ((mov :: rest) ++ e :: tail)).draws = [b]
    rw [draws_append,one,quiet.2,List.append_nil]
  · have r : s.regValue .r15 = e.after.regValue .r15 := by rw [view.cpu] <;> rfl
    exact budget.trans ((reg_gpr gpr _).symm.trans r.symm)

end ProvableZdr.Gate.Proof.Pid1Crypto
