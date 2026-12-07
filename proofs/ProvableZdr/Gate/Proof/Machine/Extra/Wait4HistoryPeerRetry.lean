import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryPeerBody
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.PeerWait
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Census

private theorem foreign_wait {base : KernelData} {tid t e target a u op c mid out}
    (pick : Resume.ChosenBody tid t e (.child target a u) op) (ran : op.run c = .ok (out,mid))
    (h : BodyState base c.kernel) (actor : c.kernel.currentTask? = some {t with phase := .syscall e})
    (other : t.process ≠ .namespaceInit) (parents : Procs.ChildParents c.kernel)
    (init : Procs.InitParent c.kernel) : BodyState base mid.kernel := by
  cases pick with
  | signal pick => cases pick
  | interrupt pick => cases pick; cases ran; exact h
  | retry pick =>
    cases pick
    cases Procs.WaitCall.scan ran with
    | unchanged _ same => exact same ▸ h
    | parked blockRun =>
      exact block _ h blockRun
    | reaped _ caller id grp _ src hit parent _ _ =>
      cases Option.some.inj (src.symm.trans actor)
      have par := parents id grp hit (Procs.WaitCall.nonInit init hit parent)
      have group := h.ready.init
      simp only [KernelData.parentProcess?,par,Option.bind_some,group] at parent
      exact (other (Option.some.inj parent).symm).elim

private theorem trace_phase {g m : KernelData} {tid t e w} (peer : tid ≠ pid1)
    (base : Files.DeliveryReady g) (protocols : OnlyVsockSockets g) (gate : GateWait w)
    (otherG : t.process ≠ .namespaceInit) (parents : Procs.ChildParents g) (init : Procs.InitParent g)
    (trace : Resume.RetryTrace g m tid t e w) :
    (m.task? pid1).map Task.phase = (g.task? pid1).map Task.phase := by
  cases trace with
  | @intro op c mid out committed events pick source ran rec release =>
    let start := Resume.started g tid t e
    have updated := phaseExact_setTask_other ({g with current := some tid} : KernelData) tid
      {t with phase := Task.Phase.syscall e} peer
    let selected := {g with current := some tid}
    have other : selected.current ≠ some pid1 := fun eq => peer (Option.some.inj eq)
    have initial : BodyState selected start :=
      ⟨fun _ => updated.1,id,fun _ => other,⟨base.root,updated.2.1.trans base.init,base.actions⟩,protocols⟩
    have state : BodyState selected c.kernel := source ▸ initial
    have acted : BodyState selected mid.kernel := by
      by_cases child : ∃ target a u, w = .child target a u
      · obtain ⟨target,address,usage,rfl⟩ := child
        apply foreign_wait pick ran state (other := otherG)
        · rw [source]; simp [Resume.started,KernelData.currentTask?,task?_setTask]
        · exact parents.of_processes (source ▸ rfl)
        · exact init.of_processes (source ▸ rfl)
      · exact chosen_nonchild gate (fun tg a u eq => child ⟨tg,a,u,eq⟩) pick state ran
    have recorded : (committed.task? pid1).map Task.phase = (g.task? pid1).map Task.phase := by
      cases rec with
      | blocked | exits => exact acted.phase other
      | returns i task v selected _ =>
        have ne : i ≠ pid1 := fun eq => acted.off other (selected.trans (congrArg some eq))
        exact (phaseExact_setTask_other _ _ _ ne).1.trans (acted.phase other)
    have sock : OnlyVsockSockets committed := by cases rec <;> exact acted.sockets
    let final := {committed with current := Resume.restoredSelection g committed out}
    have quiet := Resume.releaseMany (k := final) (.inl sock) release
    simpa only [KernelData.task?,quiet.tasks,final] using recorded

/-- Retrying any child's wait, including a fatal pipe write, preserves PID 1's exact phase.
In a child wait scan, every eligible parent is PID 1, so the child cannot reap a process. -/
theorem resume_phase {s u : KernelState} {tid a es} (mi : MachineInv s) (peer : tid ≠ pid1)
    (step : Engine.step P s (.resume tid a) = .next u es) :
    (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  change (r.kernel.task? pid1).map Task.phase = _
  rw [kernel]
  unfold Syscalls.resume at body
  let k := s.external
  let saved (g : KernelData) := (g.task? pid1).map Task.phase
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ OnlyVsockSockets g)
    (Q := fun g => saved g = saved k) _ _ ⟨.refl _,mi.sockets⟩ body
  · intro g id start count permissions kind held
    refine ⟨held.1.trans (Quiet.grow ..),?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · intro c last value held ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,acted,tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by simp only [KernelData.task?,held.1.tasks]
    have live := (Handled.of_quiet held.1).ready ready
    obtain ⟨task,e,w,row,blocked,_,_,trace⟩ := Resume.resumeStep_trace live held.2
      (fun t e w hit => facts.waits tid t e w (lookup ▸ hit)) acted
    have found := lookup ▸ row
    have other : task.process ≠ .namespaceInit := by
      rw [facts.leaders _ _ found]; exact fun eq => peer (congrArg ProcessId.leaderTid eq)
    have post := trace_phase peer live held.2 (facts.waits _ _ _ _ found blocked) other
      (facts.parents.of_processes held.1.processes) (facts.initParent.of_processes held.1.processes) trace
    have same : saved mid.kernel = saved k := post.trans (by simp only [KernelData.task?,held.1.tasks,saved])
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,_,sweep,fin⟩ := run_bind_ok tail
      cases fin
      simpa only [saved,KernelData.task?,(Resume.Quiets.driver _ sweep).tasks] using same
    · cases tail; exact same

end ProvableZdr.Gate.Proof.Extra.KernelStop.PeerWait
