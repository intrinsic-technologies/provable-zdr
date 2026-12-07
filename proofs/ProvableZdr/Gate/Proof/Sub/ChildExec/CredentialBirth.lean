import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialWords

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack Sub.ChildExecPath

/-- At the recorded fork reply, the child inherits the bytes of a known parent BSS
word even when the requesting task was suspended between issue and reply. -/
theorem word_at_birth {a value pre f tid p w} (word : ForkWord a value)
    (inside : ∀ i < 8, Pid1BssAddress (a+i)) (inv : Invariant installed pre f.before w)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    Extra.taskBytes f.after tid a (Extra.leBytes 8 value) := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,_,nr,_⟩ := birth.2.2.2.1
  have saved := word_at_pending_fork word inv inv.sourceFacts call nr
  rcases fork_observation_origin seen rfl rfl with ⟨answers,dec,_⟩ | ⟨_,t,en,wait,_,found,blocked,_⟩
  · obtain ⟨s,d,u,es⟩ := f
    change d = .reply answers at dec
    subst d
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Fork ProvableZdr.Gate.Proof.Sub.ChildExecPath.copy_word)
      inv inv.sourceFacts step seen birth.2.1 saved inside
  · obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at blocked
    contradiction

/-- Both eight-byte ID words in the forked child's own address space. -/
theorem ids_at_birth {pre f tid p w} (inv : Invariant installed pre f.before w)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    Extra.taskBytes f.after tid 0x44e020 (Extra.leBytes 8 65534) ∧
    Extra.taskBytes f.after tid 0x44e028 (Extra.leBytes 8 65534) := by
  exact ⟨word_at_birth gid_at_fork (by intro i hi; constructor <;> omega) inv birth step,
    word_at_birth uid_at_fork (by intro i hi; constructor <;> omega) inv birth step⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
