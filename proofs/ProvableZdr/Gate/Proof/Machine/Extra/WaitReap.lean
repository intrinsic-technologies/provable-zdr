import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Collect
import ProvableZdr.Gate.Proof.Machine.Extra.WaitScanStep
import ProvableZdr.Gate.Proof.Machine.Extra.WaitRetry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private theorem parked_record {h s u task entry wait d es} (stop : KernelStop h s) (target : MachineInv u)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (only : ∀ id t, u.external.task? id = some t → id = pid1)
    (finished : ReapedWait s.external u.external task entry) : KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨files,pipes,sockets,after,value,row,parked,robust⟩ := finished
  have self {id t} (hit : u.external.task? id = some t) : t = after := by
    have init := only id t hit
    subst id
    exact Option.some.inj (hit.symm.trans row)
  have clearSaved := saved_of_stop stop _ _ found
  rw [blocked] at clearSaved
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · apply debug_of_saved
    · intro id t hit; cases self hit; rw [parked]; exact clearSaved
    · intro id t hit user; cases self hit; rw [parked] at user; cases user
  · intro id t e hit atEntry; cases self hit; rw [parked] at atEntry; cases atEntry
  · simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,files,pipes,sockets] using stop.files
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have hit : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    cases self hit
    simp [Task.heldWait,parked]
  · simpa only [socketErrors,KernelData.socket?,sockets] using stop.sockets.2
  · intro id t w hit held; cases self hit; simp [Task.heldWait,parked] at held
  · intro id t e w hit phase; cases self hit; rw [parked] at phase; cases phase
  · intro id t p hit group info queued
    have init := only id t hit
    subst id
    obtain ⟨_,procs⟩ := target.procs
    rw [procs.leaders _ _ hit] at group
    rcases queued with priv | shared
    · rw [(target.pid1.pid1Quiet.task _ hit).1] at priv; cases priv
    · rw [target.pid1.pid1Quiet.group _ group] at shared; cases shared
  · intro id t hit; cases self hit
    exact ⟨robust.trans (stop.exitWork _ _ found).1,by simp [Task.exitWork,parked]⟩
  · simpa only [SocketOwnership,SocketIdsBelowNext,KernelData.socket?,files,sockets] using stop.ownership

/-- A matching waitable child has no task row. The successful retry parks
the sole surviving task and preserves each pipe, socket and open file. -/
theorem wait_reap_step {h s cursor u task entry child addr usage proc status answers es}
    (inv : Invariant installed h s cursor) (mi : MachineInv s) (target : MachineInv u)
    (stop : KernelStop h s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child (.pid child) addr usage))
    (group : s.external.process? child.toProcessId = some proc)
    (parent : proc.parentThread = some pid1) (dead : proc.exitStatus = some status)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  have args := (stop.blocked _ _ _ _ found blocked (.inl rfl)).1
  obtain ⟨_,_,_,_,rfl,_,wanted,_,small,_,chosen | impossible⟩ := args
  · cases chosen
    apply parked_record stop target found blocked (fun _ _ row => parent_only_after_reap inv mi group parent dead step row)
    obtain ⟨r,raw,state⟩ := Resume.resume_cases step
    obtain ⟨v,last,ran,kernel⟩ := Resume.run_value raw
    rw [state]
    change ReapedWait s.external r.kernel task entry
    rw [kernel]
    apply KernelFrame.stack_retries (Q := fun _ k => ReapedWait s.external k task entry) _ ran
    intro c out value grows body
    have tables := grows.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun k id a n r _ old =>
      old.trans (Contracts.Attempt.sameTables_grow k id a n r.permissions r.kind)
    have objects : c.kernel.pipes = s.external.pipes ∧ c.kernel.sockets = s.external.sockets :=
      grows.induct_state (A := fun k => k.pipes = s.external.pipes ∧ k.sockets = s.external.sockets)
        ⟨rfl,rfl⟩ (by intro k id a n r _ old; unfold StackGrowth.grow; split <;> exact old)
    have row : c.kernel.task? pid1 = some task := by simpa only [KernelData.task?,tables.tasks] using found
    have grp : c.kernel.process? child.toProcessId = some proc := by
      simpa only [KernelData.process?,tables.processes] using group
    obtain ⟨_,procs⟩ := mi.procs
    have off : c.kernel.current ≠ some pid1 := tables.current ▸ Procs.blocked_off_current procs.tasks found blocked
    by_cases packet : c.answers.head? = some .interrupt
    · have bad := quiet_wait4_interrupt row blocked off (mi.pid1.pid1Quiet.not_pending found) packet
      rw [bad] at body; cases body
    · have finished := zombie_retry_result c rfl row blocked off packet
        (Contracts.Attempt.noKvm_of_tables mi.pid1.noKvm tables.openFiles tables.kvm) small grp parent dead
      dsimp only at finished
      rw [body] at finished
      obtain ⟨files,pipes,sockets,rest⟩ := finished
      exact ⟨files.trans tables.openFiles,pipes.trans objects.1,sockets.trans objects.2,rest⟩
  · cases impossible

/-- Every accepted PID-1 wait4 retry preserves KernelStop. A missing or stale
PID returns ECHILD, a live child reblocks, and a zombie is reaped. -/
theorem wait4_step {h s cursor u task entry wanted addr usage answers es}
    (inv : Invariant installed h s cursor) (mi : MachineInv s) (target : MachineInv u)
    (stop : KernelStop h s) (noStart : NoStarting s.external) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child wanted addr usage))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  apply wait_scan_step stop mi noStart found blocked step
  rintro child proc status rfl group parent dead
  exact wait_reap_step inv mi target stop found blocked group parent dead step

end ProvableZdr.Gate.Proof.Extra.KernelStop
