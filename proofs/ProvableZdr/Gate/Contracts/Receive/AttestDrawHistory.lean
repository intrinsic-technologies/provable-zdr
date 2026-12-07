import ProvableZdr.Gate.Contracts.Receive.AttestDrawGuard
import ProvableZdr.Gate.Contracts.Receive.AttestDrawRet
import ProvableZdr.Gate.Contracts.CallSetup.LastProtected
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup X86 X86Proofs

private def drawGuardPath : InstructionPath :=
  ⟨fun j => ([0x401458,0x40145c,0x401462] : List (BitVec 64)).getD j 0,2⟩

private theorem drawGuardIncoming (coverage : GateTransferCoverage) : NoExceptionalIncoming drawGuardPath :=
  NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage

/-- At the first instruction of the successful getrandom arm, the actual
return comparison occurred on this history with RAX equal to 32. -/
theorem attest_draw_guard_history {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x401462) (coverage : GateTransferCoverage) :
    ∃ pre cmp tail v, h = pre ++ cmp :: tail ∧ Invariant installed pre cmp.before v ∧
      Control.selected cmp.before ∧ parentInstruction cmp = some 0x401458 ∧
      cmp.before.RIP = 0x401458 ∧ cmp.before.regValue .rax = 32 ∧
      cmp.before.regValue .rbp = s.regValue .rbp ∧
      ∀ e ∈ cmp :: tail, ∀ a, Control.gateByte e.after a = Control.gateByte e.before a := by
  have incoming : NoExceptionalIncoming drawGuardPath := drawGuardIncoming coverage
  obtain ⟨beforeJne,jne,idle,_,j,rfl,atJne,_,jlive,jpc,jstep,jIdle,carryJ⟩ :=
    incoming.last_step inv ⟨1,by decide⟩ ⟨_,Control.activeContext active.1 active.2,pc⟩ (by decide) (by decide)
  obtain ⟨fallthrough,jmem,jbp⟩ := attest_draw_jne_frame atJne.endpoint.refined.machine jlive jpc jstep
  have afterJ := carryJ (by unfold KernelTables; rw [jmem])
  have sameIP : s.RIP = jne.after.RIP := by rw [afterJ.cpu] <;> rfl
  have flag := fallthrough.mp (sameIP.symm.trans pc)
  obtain ⟨pre,cmp,mid,v,k,rfl,atCmp,ran,clive,cpc,cstep,cIdle,carryC⟩ :=
    incoming.last_step atJne ⟨0,by decide⟩ ⟨_,Control.activeContext jlive.1 jlive.2,jpc⟩ (by decide) (by decide)
  obtain ⟨zf,mem,_,cbp⟩ := attest_draw_cmp_frame atCmp.endpoint.refined.machine clive cpc cstep
  have afterC := carryC (by unfold KernelTables; rw [mem])
  have flags : jne.before.RFLAGS = cmp.after.RFLAGS := by rw [afterC.cpu] <;> rfl
  rw [flags,zf] at flag
  have record : parentInstruction cmp = some 0x401458 := by
    simp [parentInstruction,ran,clive.1,clive.2,cpc,drawGuardPath]
  have eqJ : s.regValue .rbp = jne.after.regValue .rbp := by rw [afterJ.cpu] <;> rfl
  have eqC : jne.before.regValue .rbp = cmp.after.regValue .rbp := by rw [afterC.cpu] <;> rfl
  have soloC := dispatcher_solo atCmp.endpoint clive (by change ¬ChildWindow cmp.before.RIP.toNat; rw [cpc]; decide)
  have soloJ := dispatcher_solo atJne.endpoint jlive (by change ¬ChildWindow jne.before.RIP.toNat; rw [jpc]; decide)
  have cm := (attest_draw_idle (last_segment (e := cmp) atJne.reached).2
    (soloC.of_tables (by unfold KernelTables; rw [mem])) (fun e he => (cIdle e he).1)).2
  have jm := (attest_draw_idle (last_segment (e := jne) inv.reached).2
    (soloJ.of_tables (by unfold KernelTables; rw [jmem])) (fun e he => (jIdle e he).1)).2
  refine ⟨pre,cmp,mid ++ jne :: idle,v,by simp,atCmp,clive,record,cpc,of_decide_eq_true flag,
    (eqJ.trans (jbp.trans (eqC.trans cbp))).symm,?_⟩
  intro e inside a
  rcases List.mem_cons.mp inside with rfl | after
  · simp only [Control.gateByte,mem]
  rcases List.mem_append.mp after with left | right
  · have view := cm e left
    simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]
  rcases List.mem_cons.mp right with rfl | later
  · simp only [Control.gateByte,jmem]
  have view := jm e later
  simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]

end ProvableZdr.Gate.Proof.Receive
