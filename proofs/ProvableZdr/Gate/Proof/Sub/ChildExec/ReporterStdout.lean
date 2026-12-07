import ProvableZdr.Gate.Proof.Sub.ChildExec.GateChildWrite

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- The reporter inherits a socket at close-on-exec descriptor 1. Once dup2
installs a pipe there, it is the same output description as descriptor 5. -/
theorem stdout_of_setup {s : KernelState} {tid : Tid} {j : Fin 4} {p : AttemptChannels}
    {r : Extra.Resume} {f : OpenFile} {id : PipeId} (mi : MachineInv s) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (setup : SetupRow s tid p j)
    (saved : taskResume? s tid = some r) (fd : descriptorFile? s tid 1 = some f)
    (target : f.target = .pipe id) : id = p.output := by
  obtain ⟨table,_,_,_,output,_⟩ := setup r saved
  obtain ⟨task,tab,_,out,_,_,_,_,found,tabAt,_,_,_,_,_,_,_,_,flags,_,one,_,_,five⟩ := table
  simp only [descriptorFile?,found,tabAt,Option.bind_eq_bind,Option.bind_some] at fd output
  obtain ⟨entry,slot,file⟩ := Option.bind_eq_some_iff.mp fd
  by_cases close : entry.closeOnExec = true
  · have copy := (mi.childFds.gate tid task tab 1 entry f other found gate tabAt slot file).2 close
    simp [ChildCopyTarget,target] at copy
  · have pos := (flags 1 entry slot).mp (by cases val : entry.closeOnExec <;> simp_all)
    cases Option.some.inj (slot.symm.trans (one pos))
    rw [five] at output
    simp only [Option.bind_some] at output
    cases Option.some.inj (file.symm.trans output)
    exact (OpenTarget.pipe.inj target).symm

/-- At every resumable cut of an actual pre-exec walk, stdout cannot name this
attempt's status pipe. This covers early failures before the stdout dup2. -/
theorem stdout_ne_status {pre start tid p tail ph s k f id}
    (birth : Birth pre start tid p) (walk : Walk rules tid p start.after tail ph s)
    (mi : MachineInv s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (saved : taskResume? s tid = some k) (fd : descriptorFile? s tid 1 = some f)
    (target : f.target = .pipe id) : id ≠ p.status := by
  obtain ⟨_,_,_,_,_,_,_,_,ne,_⟩ := birth
  have diff {j} (table : SetupRow s tid p j) : id ≠ p.status := by
    rw [stdout_of_setup mi other gate table saved fd target]
    exact Ne.symm ne
  cases ph with
  | setup j => exact diff walk.last.2
  | reporter j => exact diff walk.last.2.1
  | engine => exact (gate walk.last.2).elim
  | retired =>
    have gone := walk.last.2
    simp [taskResume?,gone] at saved
  | engineExit | loaderDeath | killed | reporterExit =>
    rw [walk.last.2] at saved
    cases saved

end ProvableZdr.Gate.Proof.Sub.ChildExec
