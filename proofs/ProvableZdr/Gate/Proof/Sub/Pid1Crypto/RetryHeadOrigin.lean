import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RejectedIteration

/-! # The initial and back edges into the attestation retry head -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup Receive Sub.Kept Pid1Entries.Phase
open Sub.AttestIoctl.Key

private def decPath : InstructionPath :=
  ⟨fun j => ([0x401db7,0x401dba] : List (BitVec 64)).getD j 0,1⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- A back edge carries one rejected scalar and decrements that same iteration's
budget without wrapping. The initial edge carries an empty draw interval. -/
theorem retry_head_origin (handlers : Census.Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn)
    (rets : Pid1RetAlignedOwn) (census : AttestSiteSteps MachineInv) (heads : LastDrawCompletionHead)
    (image : ImageCertificate .p256) (secretCall : Crypto.AtCall Crypto.secretOp)
    (publicCall : Crypto.AtCall Crypto.publicOp) : RetryHeadOrigin := by
  intro h s w inv sel pc
  have onS : ∃ p ∈ Sub.Pid1Crypto.headEntryRow.live, onSpan h (ctxOf s) p :=
    ⟨Span.at 0x401450,by decide,by change 0x401450 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401450; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,rest,i,eq,src,dec,on,anch,regs,_,stay,_⟩ :=
    Sub.Pid1Crypto.headEntry_holds inv _ (here_of sel) onS
  have reg : s.regValue .r15 = e.after.regValue .r15 := regs _ (by decide)
  have step := anchor_step inv eq dec
  rcases Sub.Pid1Crypto.head_anchor_cases anch with init | back
  · have quiet := quiet_from_anchor inv eq src on dec
      (selected_outside_no_child src on (by rw [init]; decide)) (by decide +kernel) stay
    have row := src.extra.pid1Frames.2.2.2.2.1 on (Sub.Pid1Stack.row_of_reached
      (by change ReleasePC.reached e.before.RIP.toNat = true; rw [init]; decide +kernel))
    have first := reg.trans (Census.Prov.firstDrawRegisters src on init row step).2.1
    exact .inl ⟨g,e :: rest,e.before,v,eq,src,on,init,quiet.1,quiet.2,by rw [first]; rfl⟩
  · have quietB := quiet_from_anchor inv eq src on dec
      (selected_outside_no_child src on (by rw [back]; decide)) (by decide +kernel) stay
    obtain ⟨_,_,gpr,_⟩ := jumpForm_step_exact (.jcc32 5 0xfffff690)
      src.endpoint.refined.machine on (by rw [back]; decide) (by rw [back]; decide) (by rw [back]; decide +kernel) step
    have inc : NoExceptionalIncoming decPath := NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
    obtain ⟨f,d,mid,vd,j,cut,prior,_,sd,pd,run,idle,carry⟩ := inc.last_step src ⟨0,by decide⟩
      ⟨_,Control.activeContext on.1 on.2,back⟩ (by decide) (by decide)
    change d.before.RIP = 0x401db7 at pd
    have eff := (Census.F4011a0P03.row401db7.step prior.endpoint.refined.machine sd pd run).1
    have view := carry (kernelTables_of_effect eff)
    have keep : e.before.regValue .r15 = d.after.regValue .r15 := by rw [view.cpu] <;> rfl
    have value := (Sub.Pid1Crypto.dec_effect.step prior sd (by rw [pd]; rfl) run).2.1
    obtain ⟨pre,mov,body,vm,b,split,first,sm,pm,edges,one,size,no,same⟩ :=
      rejected_at_decrement handlers machine cov visible live rets census heads image secretCall publicCall prior sd pd
    have budget := reg.trans ((reg_gpr gpr _).trans (keep.trans value))
    rw [←same] at budget
    have quietD := quiet_own_idle src cut prior sd (by rw [pd]; decide) idle
    let span := (mov :: body) ++ (d :: mid) ++ (e :: rest)
    have bounds := Sub.Pid1Crypto.budget_bounds first sm pm
    have now := Sub.Pid1Crypto.budget_bounds inv sel pc
    refine .inr ⟨pre,span,mov.before,vm,b,by simp [span,eq,cut,split,List.append_assoc],
      List.cons_ne_nil _ _,first,sm,pm,?_,?_,size,no,?_,by omega⟩
    · intro x m
      rcases List.mem_append.mp m with before | later
      · exact (List.mem_append.mp before).elim (edges x) (quietD.1 x)
      · exact quietB.1 x later
    · simp only [span,draws_append,one,quietD.2,quietB.2,List.append_nil]
    · rw [budget]; bv_omega

end ProvableZdr.Gate.Proof.Pid1Crypto
