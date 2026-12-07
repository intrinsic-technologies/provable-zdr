import ProvableZdr.Llama2c.Parts.Heap.BodyUser.Limit
import ProvableZdr.Llama2c.Parts.Heap.BodyUser.Paths

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Route one reached limit test to the next prompt, position or teardown. -/
theorem limitSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal) :
    StageSlice l ds H .limit := by
  intro p x stage
  obtain ⟨tokens,site,pos,v,w,m,J,phase,epoch,user,short,rank,_,state,held,run,root⟩ := stage
  have mem : m = x.machine.external := (ScratchDepth.Interior.running_relation root.agrees run).store
  have pers := mem.symm ▸ root.persistent
  have apart : Basic.Space.FilesApart m := mem.symm ▸ root.phys.kernel.filesApart
  obtain ⟨rd,limit⟩ := state.plain.boundWord
  obtain ⟨z,path,last,moved⟩ := Heap.BodyUser.limitWalk site w m apart rd limit
  by_cases hit : Output.Limit.position site w = 512
  · have donePos : pos + 1 = 512 := by
      rw [hit] at rank
      exact rank.symm
    rw [ite_eq_left (beq_iff_eq.mpr hit)] at path
    obtain ⟨keep,df⟩ := last hit
    have atEnd := state.finished keep df
    apply Heap.BodyUser.limitLeg cut pureLocal root (by omega) run path _ mem
    · intro q y k timers active loop
      have mem' := Heap.BodyUser.heldTimes pers held timers
      have state' := Heap.BodyUser.stateTimes atEnd mem' timers
      refine ⟨.finish,tokens,z,k,J,phase,epoch,user,donePos ▸ state'.plain,donePos ▸ mem',active,donePos ▸ loop⟩
    · intro eq
      have label := congrArg Thread.label eq
      cases site <;> first | exact (by decide : 22 ≠ 46) label | exact (by decide : 45 ≠ 46) label
  · have more : pos + 1 < 512 := by
      apply Nat.lt_of_not_ge
      intro stop
      apply hit
      apply BitVec.toNat_inj.mp
      change _ = 512
      omega
    rw [ite_eq_right (fun h => hit (beq_iff_eq.mp h))] at path
    have adv := moved hit
    have head := state.advanced adv
    have bp : (word z 5).setWidth 32 = BitVec.ofNat 32 (pos+1) := by
      rw [adv.position]
      apply BitVec.toNat_inj.mp
      rw [rank,BitVec.toNat_ofNat]
      omega
    cases turn : Output.Limit.wantsUser w with
    | true =>
      rw [ite_eq_left turn] at path
      apply Heap.BodyUser.limitLeg cut pureLocal root (by omega) run path _ mem
      · intro q y k timers active loop
        have mem' := Heap.BodyUser.heldTimes pers held timers
        exact ⟨.again,tokens,pos+1,z,k,J,phase,epoch,user,by omega,more,
          Heap.BodyUser.stateTimes head mem' timers,bp,mem',active,loop⟩
      · intro eq
        have label := congrArg Thread.label eq
        cases site <;> first | exact (by decide : 22 ≠ 25) label | exact (by decide : 45 ≠ 25) label
    | false =>
      rw [ite_eq_right (by simp [turn])] at path
      obtain ⟨model,pick,sel⟩ := Heap.BodyUser.positionWalk head held.toStorage bp more apart
      apply Heap.BodyUser.limitLeg cut pureLocal root (by omega) run (path.trans pick) _ mem
      · intro q y k timers active loop
        have mem' := Heap.BodyUser.heldTimes pers held timers
        refine ⟨.position,tokens,.subsequent,pos+1,false,model,k,J,phase,epoch,user,more,
          Heap.BodyUser.selectTimes sel timers,⟨mem'.toPipeMemoryAt,mem'.facts,mem'.reserve.later (Nat.le_succ _)⟩,?_,active,?_⟩
        · rw [Heap.BodyUser.spentTimes timers]
          exact Nat.le_trans head.spent (Nat.le_add_right _ _)
        · obtain ⟨visits,hv,paid,sorted⟩ := loop.paid
          exact ⟨loop.toChatCheckpoint,visits,by omega,paid,sorted⟩
      · intro eq
        have label := congrArg Thread.label eq
        cases site <;> first | exact (by decide : 22 ≠ 36) label | exact (by decide : 45 ≠ 36) label

end ProvableZdr.Llama2c.Parts.Chat
