import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedSpace
import LinuxUserProofs.Process.ProfileControls

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUserProofs.Generated

/-- After a user context is installed, normalizing it at the same CPL loses
only the scratch fields already ignored by the generated instruction relation. -/
private theorem normalizedAtExec {joint solo : KernelState} {template : Machine.ThreadContext}
    (controls : HostControls template joint solo)
    (contexts : Machine.ThreadContext.capture joint = Machine.ThreadContext.capture solo)
    (jr : joint.CPL = 3) (sr : solo.CPL = 3) :
    norm (attemptState joint []) = norm (attemptState solo []) := by
  have same := congrArg (fun c : X86.State Unit => norm ((Machine.ThreadContext.capture joint).installUser c)) controls
  change norm (attemptState ((Machine.ThreadContext.capture joint).installUser joint) []) =
    norm (attemptState ((Machine.ThreadContext.capture joint).installUser solo) []) at same
  conv at same => rhs; rw [contexts]
  have restore (s : KernelState) (ring : s.CPL = 3) :
      norm (attemptState ((Machine.ThreadContext.capture s).installUser s) []) = norm (attemptState s []) := by
    simp only [Machine.ThreadContext.installUser,VM.install_capture,← ring]
    rfl
  exact (restore joint jr).symm.trans (same.trans (restore solo sr))

/-- The physical exec's installed context and the standalone load determine
the CPU relation. The task CR2 is a saved kernel field distinct from the
processor scratch CR2 that a user instruction ignores. -/
theorem seedWalkAtEntry {b req weights run loaded joint template}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint)
    (controls : HostControls template joint (Machine.initialState P {}))
    (ring : joint.CPL = 3) (user : (joint.external.task? run.tid).map Task.phase = some .user)
    (fault : (joint.external.task? run.tid).map (·.signalFault.cr2) = some 0)
    (pages : ∃ a b rho, joint.external.currentSpace? = some a ∧ loaded.external.currentSpace? = some b ∧
      ChildSpace rho a b joint.external.backing loaded.external.backing)
    (files : LiveFiles run.tid 7 joint.external loaded.external)
    (sinks : SinkPair run.sink joint loaded) (rows : FilePair run joint loaded) :
    ProjectionPrefix run joint loaded [] [] loaded ∧ NextSource run [] joint loaded := by
  obtain ⟨selected,view⟩ := jointLaunch launch started
  obtain ⟨prog,choice,parsed,_,ran⟩ := launch.2.1.loaded
  have soloControls := hostControls_load ran template
  have eq := VM.load_ok_eq_build ran (Gate.LinuxLemmas.engineElf_static _ parsed)
  have real := normalizedAtExec (Eq.trans controls (Eq.symm soloControls)) view.1 ring
    (by rw [eq]; rfl)
  let deployment := Llama2c.deployment b.limits
    (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
    (promptField req 0).toList (promptField req 512).toList b.nrOpen
  obtain ⟨t,found,phase,_⟩ := VM.build_task prog Llama2c.input deployment choice run.tid none
  have atSolo : (loaded.external.task? run.tid).map Task.phase = some .user := by
    rw [← eq] at found
    rw [found,Option.map_some,phase]
  have address : (loaded.external.task? run.tid).map (·.signalFault.cr2) = some 0 := by
    rw [eq]
    simp [Loader.build,Machine.ThreadContext.installUser,Machine.ThreadContext.install,Machine.initialState,
      KernelData.setTask,KernelData.task?,Llama2c.deployment,Spec.deployLaunch]
  have event := hostControls_no_event controls
  have clear : joint.Concurrent_Exception.valid = false :=
    congrArg (fun cpu : X86.State Unit => cpu.Concurrent_Exception.valid) controls
  have output := runqLaunch_initial_sink launch started
  refine seedWalk launch started ?_ sinks rows
  exact ⟨⟨real,⟨files,selected,by rw [eq]; rfl,user.trans atSolo.symm,fault.trans address.symm,
    output,pages⟩,nofun,nofun,
    fun pending => (Bool.noConfusion (clear.symm.trans pending)),fun _ => ⟨ring,event⟩⟩,user⟩

set_option maxRecDepth 8192 in
/-- No engine segment is mapped without permissions, so each of its pages can be read. -/
private theorem engineSegmentsRead :
    ∀ seg ∈ Llama2c.Deploy.program.loads, seg.permissions.accessible = true := by
  have all : Llama2c.Deploy.program.loads.all (fun seg => seg.permissions.accessible) = true := by
    decide +kernel
  exact fun seg m => List.all_eq_true.mp all seg m

/-- The physical exec image and a compatible standalone image form one page
table up to the names of backing pages. The standalone loader may have made
another placement choice: the launch view gives equal regions and reads. -/
theorem launchPages {b req weights run loaded joint ch prior task proc}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint)
    (image : InstalledEngine joint run.tid (Llama2c.deployment b.limits
      (Llama2c.Deploy.Admitted.root gateElf b.minor (weights.toList.drop Llama2c.hdrLen))
      (promptField req 0).toList (promptField req 512).toList) ch prior task proc) :
    ∃ a b rho, joint.external.currentSpace? = some a ∧ loaded.external.currentSpace? = some b ∧
      ChildSpace rho a b joint.external.backing loaded.external.backing := by
  obtain ⟨selected,view⟩ := jointLaunch launch started
  obtain ⟨prog,choice,parsed,_,ran⟩ := launch.2.1.loaded
  obtain rfl : prog = Llama2c.Deploy.program := Except.ok.inj (parsed.symm.trans Llama2c.Deploy.read_engine)
  obtain rfl := VM.load_ok_eq_build ran (Gate.LinuxLemmas.engineElf_static _ parsed)
  let deployment := Llama2c.deployment b.limits
    (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
    (promptField req 0).toList (promptField req 512).toList b.nrOpen
  obtain ⟨_,t,u,a,z,_,_,ht,hu,_,_,_,_,ha,hz,exe,brk,regions,bytes⟩ := view
  obtain ⟨st,found,_,sid,_⟩ := VM.build_task Llama2c.Deploy.program Llama2c.input deployment choice run.tid none
  cases Option.some.inj (ht.symm.trans image.task)
  cases Option.some.inj (hu.symm.trans found)
  cases Option.some.inj (ha.symm.trans image.space)
  rw [sid,VM.build_space] at hz
  cases Option.some.inj hz
  obtain ⟨rho,space⟩ := childSpace_of_images engineSegmentsRead regions exe brk bytes
  refine ⟨_,_,rho,?_,?_,space⟩
  · simp [KernelData.currentSpace?,KernelData.currentTask?,selected,image.task,image.space]
  · simp [KernelData.currentSpace?,KernelData.currentTask?,VM.build_current,hu,sid,VM.build_space]

/-- Start the replay at the accepted syscall completion. The saved host controls
come from the pre-exec machine. The installed image supplies the physical
task and layout for the file relation at this particular loader choice. -/
theorem seedWalkAtCommit {b req weights run loaded} {e : Edge} {r ch prior task proc template}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some e.after)
    (ceiling : b.nrOpen = linuxNrOpen)
    (commit : CommittedImage r run.tid (Llama2c.deployment b.limits
      (Llama2c.Deploy.Admitted.root gateElf b.minor (weights.toList.drop Llama2c.hdrLen))
      (promptField req 0).toList (promptField req 512).toList) ch prior task proc)
    (returned : Engine.completeSyscall P e.before run.tid r = .next e.after e.events)
    (controls : HostControls template e.before (Machine.initialState P {}))
    (fault : task.signalFault.cr2 = 0)
    (priorPages : ∀ {size ps}, e.after.external.fileSystem.contents.get? 7 = some (.known size ps) →
      ∀ {i p : Nat}, ps[i]? = some p → p < prior.nextPage)
    (cursor : ((Loader.layout Llama2c.Deploy.program Llama2c.input
      (Llama2c.deployment b.limits (Llama2c.Deploy.Admitted.root gateElf b.minor (weights.toList.drop Llama2c.hdrLen))
        (promptField req 0).toList (promptField req 512).toList) ch).image
      Llama2c.Deploy.program Llama2c.input ch prior (some 4) none).backing.nextPage ≤ e.after.external.backing.nextPage)
    (minimum : e.after.external.mmapMinAddrAtLeast = loaded.external.mmapMinAddrAtLeast)
    (gap : e.after.external.stackGuardGap = loaded.external.stackGuardGap)
    (sinks : SinkPair run.sink e.after loaded) (rows : FilePair run e.after loaded) :
    ProjectionPrefix run e.after loaded [] [] loaded ∧ NextSource run [] e.after loaded := by
  have ready := exec_return commit.outcome commit.current (by simp [commit.task,commit.signals])
    (by simp [commit.task,commit.notify]) returned
  have user : task.phase = .user := by
    cases no : task.phase.isUser with
    | true => cases ph : task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at no
    | false =>
      have accepted := returned
      unfold Engine.completeSyscall Rseq.guardTransition at accepted
      split at accepted <;> try contradiction
      simp only [commit.outcome,KernelData.currentTask?,commit.current,Option.bind_some,commit.task] at accepted
      cases before : e.before.external.task? run.tid <;> simp [before,no] at accepted
  obtain ⟨_,image⟩ := installedEngine_of_return commit returned
  have kept : HostControls template e.after e.before := by rw [ready.1]; rfl
  refine seedWalkAtEntry launch started (Eq.trans kept controls) (by rw [ready.1]; rfl)
    (by rw [image.task,Option.map_some,user]) (by rw [image.task,Option.map_some,fault])
    (launchPages launch started image) ?_ sinks rows
  exact launchLiveFiles launch started ceiling image priorPages cursor minimum gap

end ProvableZdr.Gate.Proof.Extra.EngineReplay
