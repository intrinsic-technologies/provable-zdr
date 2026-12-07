import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineRestore
import ProvableZdr.Gate.Contracts.CallSetup.LastProtected
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept Plain
set_option maxRecDepth 65536

def splitPath : InstructionPath :=
  ⟨fun i => ([0x403a69,0x403a6c,0x403a70,0x403a74,0x403a77,0x403a7e,0x403a81,0x403a88] : List (BitVec 64)).getD i 0,7⟩

private theorem incoming : NoExceptionalIncoming splitPath := by
  apply seal_trace_incoming Coverage.gateTransferCoverage_local reached_machineInv splitPath
    (fun j => (splitPath.pc j.val).toNat) (by unfold SealTraceRows; decide +kernel)
  intro j h s w i u es inv sel pc run after
  exact BitVec.toNat_inj.mp pc

abbrev AtStage (j : Nat) (F : Nat → KernelState → Prop) :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = splitPath.pc j →
    ∃ due, SampledReply h due ∧ due < 2^63 ∧ F due s

theorem nextStage {j : Fin 7} {F G : Nat → KernelState → Prop} (prior : AtStage j.val F)
    (advance : ∀ {h s w i u es t due}, Invariant installed h s w → Control.selected s →
      s.RIP = splitPath.pc j.val → Engine.step P s (.run i) = .next u es →
      (KernelTables s u → SameProcessView u t) → due < 2^63 → F due s → G due t) :
    AtStage (j.val+1) G := by
  intro h s w inv sel pc
  have away : ∀ n : Fin 7, splitPath.pc (n.val+1) ≠ 0x400000 ∧ ¬ChildWindow (splitPath.pc n.val).toNat := by
    decide +kernel
  obtain ⟨pre,e,tail,v,i,split,ia,dec,active,ip,step,idle,view⟩ :=
    incoming.last_step inv j ⟨_,Control.activeContext sel.1 sel.2,pc⟩ (away j).1 (away j).2
  obtain ⟨due,⟨idx,time,sampled,eq⟩,bound,regs⟩ := prior ia active ip
  refine ⟨due,⟨idx,time,?_,eq⟩,bound,advance ia active ip step view bound regs⟩
  rw [split]
  apply sampled_along sampled
  intro y member c observed pid
  rcases List.mem_cons.mp member with rfl | later
  · exact (no_call_of_run dec observed).elim
  obtain ⟨ctx,shown,_⟩ := (idle y later).2.1
  exact (no_call_of_shown shown observed pid).elim

theorem stageZero (source : ReachedSource) (spill : SlotCalls.OutputSpill) :
    AtStage 0 (fun due s => s.regValue .r12 = BitVec.ofNat 64 due ∧ s.regValue .rbp = highProduct (BitVec.ofNat 64 due)) := by
  intro h s w inv sel pc
  exact deadlineRegisters_at_join source spill inv sel pc

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
