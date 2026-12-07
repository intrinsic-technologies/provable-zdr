import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsDrop
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitStores
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitSites

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser Syscalls Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

/-- In an interval between measured setter calls, the child has no other setter,
exec or exit-group packet. PID 1 and all other syscall numbers are unrestricted. -/
def OrdinaryCredentialCalls (q : Tid) (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.tid = q → c.nr ∉ [117,119,59,231]

def ZeroSetter (tid : Tid) (kind : Setresid.Kind) (e : Edge) : Prop :=
  ∃ answers raw, e.decision = .reply answers ∧ e.call = some ⟨tid,(setresNumber kind).toNat,raw,some 0⟩

def OrderedDrops (tid : Tid) (tail : List Edge) : Prop :=
  ∃ early group middle user late, tail = early ++ group :: (middle ++ user :: late) ∧
    ZeroSetter tid .group group ∧ ZeroSetter tid .user user ∧
    ∀ e ∈ early ++ middle ++ late, ∀ a, e.decision = .reply a → OrdinaryCredentialCalls tid e

namespace CredentialConfig
open LinuxUserProofs KernelFrame Census

theorem setup_gate {s : KernelState} {tid : Tid} {p : AttemptChannels} {j : Fin 4} {r : Extra.Resume}
    (mi : MachineInv s) (other : tid ≠ pid1) (row : SetupRow s tid p j)
    (resume : Extra.taskResume? s tid = some r) : childExecutable s tid ≠ some 4 := by
  intro image
  obtain ⟨_, _, _, _, file, _⟩ := row r resume
  rcases mi.childFds.engine _ 5 _ other image file with «ends» | ⟨_, target, _⟩
  · simp [ChildStdio] at «ends»
  · rcases target with bad | bad <;> cases bad

theorem live_of_resume {s tid r} (found : taskResume? s tid = some r) :
    ∃ t, s.external.task? tid = some t ∧ ∀ work, t.phase ≠ .exiting work := by
  cases row : s.external.task? tid with
  | none => simp [taskResume?,row] at found
  | some t =>
    exact ⟨t,rfl,fun work ph => by simp [taskResume?,row,ph] at found⟩

theorem inside_of_resume {s tid r p j} (mi : MachineInv s) (other : tid ≠ pid1)
    (held : Holds rules tid p (.setup j) s) (found : taskResume? s tid = some r) : ¬ Outside s tid := by
  obtain ⟨t,row,live⟩ := live_of_resume found
  intro outside
  obtain ⟨w,phase⟩ := (outside t row).resolve_left (setup_gate mi other held.2 found)
  exact live w phase

theorem parent_saved {h s w u i es tid} (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1)
    (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    taskResume? u tid = taskResume? s tid := by
  have cur : u.external.current = some pid1 := by
    rcases pid1_run_row_or_syscall inv parent step with row | ⟨_,_,_,_,issued⟩
    · exact row.current.trans parent.1
    · obtain ⟨_,_,eq,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
      exact eq ▸ parent.1
  have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) mi other parent.1 cur step
  cases row : u.external.task? tid with
  | none => simp [taskResume?, ←same, row]
  | some t => cases ph : t.phase <;> simp [taskResume?, ←same, row, ph, cur, parent.1, Ne.symm other]

end CredentialConfig
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
