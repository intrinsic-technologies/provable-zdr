import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInitHistory
import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.ChildTrack

/-- At the recorded child birth the new process inherits PID 1's initial limit map. -/
theorem at_birth {pre} {f : Edge} {tid p w b} (birth : Birth pre f tid p)
    (inv : Invariant installed pre f.before w) (mi : MachineInv f.before)
    (origin : Extra.EngineReplay.Origin pre f.before b) (archive : ∀ e ∈ pre, MachineInv e.before)
    (step : Engine.step P f.before f.decision = .next f.after f.events) :
    ∀ child, f.after.external.process? tid.toProcessId = some child → child.limits = b.limits := by
  obtain ⟨_,positive,⟨args,seen⟩,_⟩ := birth
  rcases fork_observation_origin seen rfl rfl with ⟨answers,choice,call,ref,nr⟩ | ⟨_,_,_,_,_,row,wait,num⟩
  · obtain ⟨s,d,u,es⟩ := f
    cases choice
    obtain ⟨value,last,returned,raw,actual,bounds,post⟩ := fork_return_rows inv mi ref (BitVec.toNat_inj.mp nr) step
    have signed : value.toInt = Int.ofNat tid.val :=
      Option.some.inj (congrArg Call.result (Option.some.inj (actual.symm.trans seen)))
    rw [signed] at bounds
    rcases bounds with negative | ⟨_,smaller⟩
    · exact (Int.not_lt.mpr (Int.natCast_nonneg _) negative).elim
    have small : tid.val < pidMaxLimit := Int.ofNat_lt.mp smaller
    obtain ⟨rest,packet,fresh⟩ := fork_answer_of_positive call.selected
      (by rw [signed]; exact Int.ofNat_lt.mpr (Nat.zero_lt_of_lt positive)) raw
    have id : value.toInt.toNat = tid.val := by rw [signed]; rfl
    rw [id] at packet fresh
    obtain ⟨parent,entry,group,sp,files,fs,caller,pending,atGroup,space,table,context,driver⟩ := fork_success_lookups raw
    have copied := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
      ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits.allocated_limits) call.selected caller pending atGroup
      space table context driver packet positive small fresh raw
    have parentRow : s.external.task? pid1 = some call.task := (pendingSyscall_lookup call).2.1
    have selected : s.external.current = some pid1 := call.selected
    change s.external.currentTask? = some parent at caller
    have current : parent = call.task := Option.some.inj (caller.symm.trans (by
      simp only [KernelData.currentTask?,selected,Option.bind_some,parentRow]))
    subst parent
    obtain ⟨root,found,owns,_,_⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (parentRow.symm.trans found)
    have source : s.external.process? .namespaceInit = some group := by
      change s.external.currentProcess? = some group at atGroup
      simpa only [KernelData.currentProcess?,KernelData.currentTask?,selected,Option.bind_some,parentRow,owns] using atGroup
    intro child found
    rw [post] at found
    change last.kernel.process? tid.toProcessId = some child at found
    rw [found,Option.map_some] at copied
    exact (Option.some.inj copied).trans (init_at inv origin archive _ source)
  · exact (mi.pid1Ctx.blocked_number row wait num).elim

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
