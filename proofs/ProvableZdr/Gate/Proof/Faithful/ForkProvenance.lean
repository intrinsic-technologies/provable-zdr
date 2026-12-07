import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof.Frame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The return value of a measured PID-1 fork identifies the new, live
child. A resume cannot have a saved fork entry. -/
theorem observed_fork_live {h w} {e : Edge} {c : Call} {tid : Tid} (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (caller : c.tid = pid1) (number : c.nr = 57)
    (returned : c.result = some (Int.ofNat tid.val)) :
    1 < tid.val ∧ tid.val < pidMaxLimit ∧
      (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid e.after = false := by
  rcases fork_observation_origin call caller number with
    ⟨answers,decision,ref,pending,nr⟩ | ⟨_,task,entry,wait,_,found,blocked,nr⟩
  · obtain ⟨s,d,u,es⟩ := e
    cases decision
    change KernelData.PendingSyscall s.external pid1 at ref
    change s.external.pendingSyscall? pid1 = some ref at pending
    change Engine.step P s (.reply answers) = .next u es at step
    have num : Engine.syscallNumber ref.entry.context = 57 := BitVec.toNat_inj.mp nr
    obtain ⟨v,last,raw,user,rax⟩ := fork_reply_returns_user (s := s) (u := u) inv pending num step
    obtain ⟨parent,found,phase⟩ := Option.map_eq_some_iff.mp user
    simp [Edge.call,ref.selected,pending,found,phase,rax] at call
    cases call
    have signed : v.toInt = Int.ofNat tid.val := Option.some.inj returned
    have bounds := fork_result_bounds _ _ _ raw
    rw [signed] at bounds
    rcases bounds with neg | ⟨lo,hi⟩
    · exact False.elim (Int.not_lt.mpr (Int.ofNat_zero_le _) neg)
    have low : 1 < tid.val := Int.ofNat_lt.mp lo
    have high : tid.val < pidMaxLimit := Int.ofNat_lt.mp hi
    refine ⟨low,high,?_⟩
    obtain ⟨_,_,_,_,_,_,task,ph,group,vm,table,ctx,spec⟩ := fork_success_lookups raw
    obtain ⟨r,_,dispatch,_,_,done⟩ := fork_reply_dispatch inv pending num step
    obtain ⟨rest,ans,fresh⟩ := fork_answer_of_positive ref.selected (by omega) raw
    rw [signed] at ans fresh
    have value : v = BitVec.ofNat 64 tid.val := by simpa using congrArg (BitVec.ofInt 64) signed
    rw [ans] at raw dispatch
    rw [value] at raw
    exact fork_completion_fresh ref.selected task ph group vm table ctx spec tid.val low high
      fresh raw dispatch mi.pid1.noKvm mi.pid1.pid1Quiet done
  · exact (mi.pid1Ctx.blocked_number found blocked nr).elim

end ProvableZdr.Gate.Proof.Frame
