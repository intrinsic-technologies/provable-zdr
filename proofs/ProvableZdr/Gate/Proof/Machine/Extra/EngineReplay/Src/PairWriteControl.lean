import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyOutput

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The measured write uses an occupied stdout or stderr descriptor. Both descriptors
name the sink, whose read end is present in the reached projection. -/
theorem outputDescriptor {h j w i q run joint b req weights loaded past s jt st e}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (number : Engine.syscallNumber e.context = 1 ∨ Engine.syscallNumber e.context = 20) :
    PipeDescriptorAt true ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat j.external := by
  let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
  have args := site.call.args
  have allowed : Llama2c.fdIn (Engine.syscallArguments e.context).arg1 [1,2] = true := by
    rcases number with n | n <;> rw [n] at args
    · exact args
    · exact (Bool.and_eq_true_iff.mp args).1
  have which : (Engine.syscallArguments e.context).arg1 = 1 ∨ (Engine.syscallArguments e.context).arg1 = 2 := by
    simpa [Llama2c.fdIn] using allowed
  have out : fd = 1 ∨ fd = 2 := by rcases which with h | h <;> simp [fd,h]
  have live : jt.exitWork = none := by simp [Task.exitWork,site.joint.phase]
  have image := currentImageFromSource (sourceImageFrameOf execPathSrc) inv src rec cur site.joint.found live
  have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
  obtain ⟨f,seen⟩ := src.extra.engineOccupied run.tid jt other site.joint.found
    (fun w bad => by rw [site.joint.phase] at bad; cases bad) image fd (by rcases out with atFd | atFd <;> simp [atFd])
  have flags : f.status = 1 ∧ ∃ id, f.target = .pipe id := by
    rcases src.machine.childFds.engine run.tid fd f other image seen with
      (⟨zero,_⟩ | ⟨_,status,pipe⟩) | ⟨large,_⟩
    · rcases out with atFd | atFd <;> simp [atFd] at zero
    · exact ⟨status,pipe⟩
    · rcases out with atFd | atFd <;> simp [atFd] at large
  have paired := site.targets fd (by rcases out with atFd | atFd <;> simp [atFd])
  rw [seen,Option.map_some] at paired
  obtain ⟨sf,sl,target⟩ := Option.map_eq_some_iff.mp paired.symm
  have cut := (extend_solo_prefix pre.history.admitted (source.live jt site.joint.found live) []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  have sink : f.target = .pipe run.sink := by
    rcases opened fd sf sl with ⟨zero,_⟩ | ⟨_,pipe⟩ | ⟨file | file,_⟩
    · rcases out with atFd | atFd <;> simp [atFd] at zero
    · rw [← target,pipe]; simp [jointTarget,soloPorts]
    all_goals
      obtain ⟨id,atPipe⟩ := flags.2
      rw [file] at target
      rw [← target] at atPipe
      simp [jointTarget] at atPipe
  obtain ⟨_,_,_,_,_,_,reader,_⟩ := source.output jt site.joint.found live
  simp only [descriptorFile?,site.joint.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at seen
  obtain ⟨table,tab,slot,row,atFile⟩ := seen
  refine ⟨table,⟨fd,slot,f,row,atFile⟩,run.sink,?_,rfl,sink,?_,reader⟩
  · simp [KernelData.currentFileTable?,KernelData.currentTask?,site.joint.current,site.joint.found,tab]
  · simp [OpenFile.Writable,OpenFile.hasFlag,flags.1] <;> decide

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
