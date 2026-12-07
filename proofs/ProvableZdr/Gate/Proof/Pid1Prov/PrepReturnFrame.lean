import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet
import ProvableZdr.Gate.Census.Prov.PassiveArrival
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86Proofs X86.UserProcess

/-- The call continuations after the three allocations, input write, and input close. -/
def prepSyscallContinuations : List Nat := [0x402c1b,0x402c33,0x402c44,0x40337e,0x40340e]

/-- Identify the actual top frame and RET which reached a preparation continuation.
The physically adjacent CALL can only enter its wrapper. -/
theorem lastPrepReturn_of_table {target : BitVec 64} {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (mem : target.toNat ∈ prepSyscallContinuations) (here : parentAt s target) :
    ∃ pre r idle v i f older, h = pre ++ r :: idle ∧ Invariant installed pre r.before v ∧
      r.decision = .run i ∧ Control.selected r.before ∧
      Engine.step P r.before (.run i) = .next r.after r.events ∧ parentAt r.after target ∧
      Pid1Phase.RetSuccessor r.before ∧ callStack pre = f :: older ∧ stackPtr r.before = f.slot ∧
      f.continuation = target ∧ ∀ x ∈ idle, idleAt x target := by
  have rows : ∀ n ∈ prepSyscallContinuations, 0x400000 < n ∧ n < 0x407000 ∧ gateDirectSources n = [] ∧
      n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧
      (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n) ∧
      (∀ p ∈ (previousStart n).toList, gateCallLength p = some 5) := by decide +kernel
  obtain ⟨lo,hi,direct,rep,ind,crypto,noSys,adjacent⟩ := rows _ mem
  obtain ⟨front,r,idle,v,cut,before,step,arrived,changed,quiet,_⟩ := last_arrival inv
    (fun eq => by rw [eq] at lo; exact (Nat.lt_irrefl _ lo)) here
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  obtain ⟨i,decision,on⟩ : ∃ i, r.decision = .run i ∧ Control.selected r.before := by
    cases seen : parentInstruction r with
    | none => exact (changed ⟨seen,passiveArrival noSys before mi step seen arrived⟩).elim
    | some pc =>
      obtain ⟨i,decision,on,_⟩ := parentInstruction_source seen
      exact ⟨i,decision,on⟩
  have ran := decision ▸ step
  change Engine.step P r.before (.run i) = .next r.after r.events at ran
  have op : Pid1Phase.RetSuccessor r.before := by
    cases strict_run_census_at before on ran (extra.stack.toSS.switch.bound on) with
    | syscall t entry found phase _ =>
      obtain ⟨ctx,vis,_⟩ := arrived
      simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
    | ordinary row cases_ =>
      have sel : Control.selected r.after := ⟨row.current.trans on.1,row.task ▸ on.2⟩
      have dst := (parentAt_selected_eq sel arrived).symm
      rcases cases_ with live | static | ret
      · rcases live_gate_arrival live ran arrived (Nat.le_of_lt lo) hi with silent | ⟨_,_,_,_,_,call⟩
        · have impossible := silent.1; simp [parentInstruction,on.1,on.2] at impossible
        · exact (crypto _ call.call rfl).elim
      · have noBranch {z : KernelState} (low : 0x400000 ≤ z.RIP.toNat) (high : z.RIP.toNat < 0x407000)
            (actual : relativeBranchAt z.RIP.toNat = some target) : False := by
          have origin := relative_source_listed low high (Nat.le_of_lt lo) hi actual
          rw [direct] at origin; cases origin
        rcases static with adj | ⟨low,high,br⟩ | repeated | indirect
        · have prev : previousStart target.toNat = some r.before.RIP.toNat := dst ▸ adj
          obtain ⟨low,high,br⟩ := direct_call_target before.endpoint.refined.machine on
            (adjacent _ (by rw [prev]; exact List.mem_cons_self)) ran arrived
          exact (noBranch low high br).elim
        · exact (noBranch low high (dst ▸ br)).elim
        · exact (rep (dst ▸ repeated)).elim
        · exact (ind (dst ▸ indirect)).elim
      · exact ret
  obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS before on op.1 op.2.1 op.2.2
  obtain ⟨rip,_,tables⟩ := gate_ret_step before.endpoint.refined.machine on op.1 op.2.1 op.2.2 ran
  have sel : Control.selected r.after := by simpa only [Control.selected,tables] using on
  have eq := (extra.liveFrames f (stack ▸ List.mem_cons_self)).stackTop_eq on top
  exact ⟨front,r,idle,v,i,f,older,cut,before,decision,on,ran,arrived,op,stack,top,
    eq.symm.trans (rip.symm.trans (parentAt_selected_eq sel arrived).symm),quiet⟩

end ProvableZdr.Gate.Proof.Pid1Prov
