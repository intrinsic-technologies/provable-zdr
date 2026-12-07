import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Network
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkRelease
import ProvableZdr.Gate.Proof.MachineProcsNetwork

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

private theorem readyOfReply {j tid t work sink status}
    (current : j.external.current = some tid) (row : j.external.task? tid = some t)
    (phase : t.phase = .exiting work) (site : ChildTerminal j (.reply []) tid sink status) :
    ExitReady j tid t work sink := by
  cases site with
  | queued idle _ _ _ => rw [current] at idle; contradiction
  | work found ph reply =>
    cases Option.some.inj (row.symm.trans found)
    cases Task.Phase.exiting.inj (phase.symm.trans ph)
    obtain ⟨code,_,ready⟩ := reply [] rfl
    subst status
    exact ready

/-- A schedule already enabled at the old source witnesses its sink and exit
status. The accepted network event preserves the local cleanup inputs, and its
process-table frame supplies the final-thread facts at notification. The old
release reply also determines the private descriptors and surviving reader. -/
theorem networkAtSelectedExit {h j w id event u log tid task work}
    (inv : Invariant installed h j w) (mi : MachineInv j) (stop : KernelStop h j) (held : EngineReplay h j)
    (child : outstandingChild h = some tid)
    (selected : j.external.current = some tid) (row : j.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (step : Engine.step P j (.network id event) = .next u log) :
    EngineReplay (h ++ [⟨j,.network id event,u,log⟩]) u := by
  obtain ⟨_,procs⟩ := mi.procs
  have afterProcs := Procs.network_step step procs
  have tables := (network_child_tables step).1
  have view := network_view step
  obtain ⟨ref,registered,target⟩ := taskAt?_of_task? row
  have probe : Engine.step P j (.schedule tid) = .next j [] := by
    simp [Engine.step,Engine.schedule,selected,registered,target,phase]
  apply networkStepOfSources mi held step (fun record => recordedChild inv record)
  · intro i q run joint past solo t entry _ current _ found saved
    have same := Option.some.inj (current.2.1.symm.trans child)
    rw [same,row] at found
    cases Option.some.inj found
    rw [phase] at saved
    contradiction
  · intro i q run joint past solo t w rec current source found ph last status seen paid workAt e atU _ _
    have same := Option.some.inj (current.2.1.symm.trans child)
    subst tid
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    cases Option.some.inj (row.symm.trans found)
    cases Task.Phase.exiting.inj (phase.symm.trans ph)
    have saved := source.paid last status seen paid workAt ⟨j,.schedule run.tid,j,[]⟩ rfl
      (by simp [ChildSink.selected]) probe
    obtain ⟨code,committed⟩ := saved.work task work row phase
    subst status
    have afterRow : u.external.task? run.tid = some task := by simpa only [KernelData.task?,tables] using row
    have group : u.external.process? task.process = j.external.process? task.process :=
      congrArg (fun v : EngineSocketView => v.machine.external.process? task.process) view
    have afterCode := group.symm ▸ committed
    rw [← atU] at afterRow afterCode afterProcs
    apply pendingAt afterProcs.noNotification afterRow phase rfl afterCode
    · rw [atU]; exact (bytes_of_socket_view view _).trans saved.sink
    · cases stage : work.stage with
      | notify => simpa only [ExitReady,stage] using lastThreadOfProcs afterProcs other afterRow afterCode
      | cleanup =>
        obtain ⟨robust,stores⟩ := stop.exitWork _ _ row
        have store := stores work (by simp [Task.exitWork,phase])
        have privateMM : Syscalls.Exit.mmShared j.external run.tid task = false := by
          apply List.any_eq_false.mpr
          rintro ⟨id,peer⟩ member
          by_cases self : id = run.tid
          · simp [self]
          · have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
            simp [KernelStop.separate_spaces inv mi self found row]
        rw [atU]
        simpa only [ExitReady,stage,Syscalls.Exit.mmShared,tables] using
          (show work.childTidStore = none ∧ task.robustHead = 0 ∧
            Syscalls.Exit.mmShared j.external run.tid task = false from ⟨store,robust,privateMM⟩)
      | release =>
        obtain ⟨v,es,enabled⟩ := releaseProbe mi stop selected row phase stage
        have receipt := source.paid last work.status seen paid workAt ⟨j,.reply [],v,es⟩ rfl
          (by simp [ChildSink.selected,selected]) enabled
        have ready := readyOfReply selected row phase receipt.site
        simp only [ExitReady,stage] at ready
        obtain ⟨table,reader,file,files⟩ := ready
        rw [atU]
        simpa only [ExitReady,stage] using
          (show ∃ table reader file, ChildReleaseFiles (LinuxUserProofs.VM.finishExitStage u.external run.tid work .notify)
            task table reader file run.sink from ⟨table,reader,file,releaseFilesOfNetwork files step⟩)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
