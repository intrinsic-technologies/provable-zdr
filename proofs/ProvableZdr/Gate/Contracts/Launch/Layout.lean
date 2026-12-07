import ProvableZdr.Spec.Gate.Projection
import LinuxUserProofs.Process.LaunchBytes
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open Spec Spec.Gate

private theorem built_resources (exe : Executable) (arg : Loader.Input) (launch : Launch)
    (choice : Choice) (tid : Tid) :
    let k := (build P exe arg launch choice tid none).external
    ∃ task proc, k.task? tid = some task ∧ task.space = ⟨0⟩ ∧ task.credentials = launch.credentials ∧
      k.process? task.process = some proc ∧ proc.limits = launch.keptLimits := by
  dsimp only
  simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
    KernelData.setTask, KernelData.task?, KernelData.process?, Process.afterExec]

private theorem reads_of_resolved (space : AddressSpace) (a b : BackingStore)
    (same : ∀ addr m page off, space.resolve addr = some (m,page,off) → a.read page off = b.read page off)
    (access : AddressSpace.Access) (addr : Nat) : space.readByte? a access addr = space.readByte? b access addr := by
  unfold AddressSpace.readByte?
  cases found : space.resolve addr with
  | none => rfl
  | some cell =>
    rcases cell with ⟨m,page,off⟩
    simp only [Option.bind_eq_bind, Option.bind_some, same addr m page off found]

/-- Compare the real exec mapping to the standalone loader at the same ASLR and
aux-vector choices. The joint kernel may have allocated any number of pages
before the exec. -/
theorem exec_layout_view {joint : KernelState} {tid : Tid} {t : Task} {p : Process}
    {exe : Executable} {arg : Loader.Input} {solo : Launch} {choice : Choice} {prior : BackingStore} {file : Option FileId}
    (imageEq : Loader.image exe arg solo choice none = (layout exe arg solo choice).image exe arg choice
      solo.inherited.backing file none)
    (task : joint.external.task? tid = some t) (process : joint.external.process? t.process = some p)
    (creds : t.credentials = solo.credentials) (limits : p.limits = solo.keptLimits)
    (cpu : Machine.ThreadContext.capture joint = VM.buildContext exe arg solo choice none)
    (space : joint.external.space? t.space = some ((layout exe arg solo choice).image exe arg choice prior
      file none).space)
    (backing : let built := (layout exe arg solo choice).image exe arg choice prior file none
      ∀ addr m page off, built.space.resolve addr = some (m,page,off) →
        joint.external.backing.read page off = built.backing.read page off) :
    LaunchView joint (build P exe arg solo choice tid none) tid := by
  obtain ⟨u,q,hu,sid,huCred,hq,hqLimits⟩ := built_resources exe arg solo choice tid
  let lay := layout exe arg solo choice
  have eq := launch_regions lay exe arg choice prior solo.inherited.backing file
  refine ⟨cpu.trans (VM.build_capture exe arg solo choice tid none).symm,t,u,_,_,p,q,task,hu,
    creds.trans huCred.symm,process,hq,limits.trans hqLimits.symm,space,?_,eq.2.1,eq.2.2,eq.1,?_⟩
  · rw [sid]
    rw [VM.build_space, imageEq]
  · intro access addr
    rw [VM.build_backing, imageEq]
    apply Eq.trans (reads_of_resolved _ _ _ backing access addr)
    exact launch_bytes lay exe arg choice prior solo.inherited.backing file access addr

end ProvableZdr.Gate.Proof
