import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildArrival
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.RetryNumbers
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignalsInv
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrentHistory
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryNotify
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ExitBytes
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.PhaseWindows

private theorem retireSockets (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (VM.retireExitTask k tid pid).sockets = k.sockets := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | rfl | split | dsimp only [Id.run]

/-- Publishing the child's exit leaves the parent off the CPU with its saved
context, all of its pages, and every retained open description intact. -/
theorem notify_keeps_parent {h s w u answers r tid task work es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (other : tid ≠ pid1) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .notify)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (finished : Engine.completeSyscall P s tid r = .next u es) : Pid1Kept s u := by
  obtain ⟨_,facts⟩ := mi.procs
  have group : task.process ≠ .namespaceInit := fun eq => other
    (congrArg ProcessId.leaderTid ((facts.leaders tid task found).symm.trans eq))
  obtain ⟨last,raw,kernel⟩ := PrefixExitExec.final_stage_raw (inv.sourceFacts.extra.prefixData mi)
    current found other group (by rw [stage]; decide) ran
  obtain ⟨exits,status,reported,_,ret,finish⟩ := Procs.exit_notify_exact facts other current found stage raw
  have accepted := KernelFrame.completed_exit exits finished
  have lastEq : u.external = last.kernel := accepted.trans kernel
  have nilActions {m : Std.TreeMap Nat Signal.Action compare} (empty : m.isEmpty = true) : m = {} := by
    obtain ⟨⟨tree,wf⟩⟩ := m
    cases tree <;> first | rfl | cases empty
  have rows := Extra.KernelStop.retire_parent_rows ret other facts.parents mi.pid1.pid1Process
    mi.pid1.pid1Quiet (fun p row => nilActions (Sub.MTruncate.InitSig.initActionsEmpty inv p row)) finish
  have atParent : u.external.task? pid1 = s.external.task? pid1 := lastEq ▸ rows.1
  have shapes := ret.finish_choices facts mi.pid1.pid1Process mi.pid1.pid1Quiet mi.defaultActions other finish
  obtain ⟨spaces,backing,_⟩ := KernelFrame.retire_storage s.external tid task.process
  have fs := congrArg (fun view => view.2.2.2.1) ret.rest
  have files := congrArg (fun view => view.2.2.2.2.1) ret.rest
  have sockets := retireSockets s.external tid task.process
  have same : u.external.current = none ∧ u.external.spaces = s.external.spaces ∧
      u.external.backing = s.external.backing ∧ u.external.fileSystem = s.external.fileSystem ∧
      u.external.openFiles = s.external.openFiles ∧ u.external.sockets = s.external.sockets := by
    rw [lastEq]
    rcases shapes with eq | eq <;> rw [eq] <;> exact ⟨ret.idle,spaces,backing,fs,files,sockets⟩
  obtain ⟨off,spaces,backing,fs,files,sockets⟩ := same
  obtain ⟨parent,parentAt,_,_,_⟩ := mi.pid1.pid1Process.task
  have oldOff : s.external.current ≠ some pid1 := fun eq => other (Option.some.inj (current.symm.trans eq))
  have newOff : u.external.current ≠ some pid1 := by rw [off]; decide
  have ctx : Control.scrubContext u = Control.scrubContext s := by
    cases ph : parent.phase <;> simp [Control.scrubContext,atParent,parentAt,ph,oldOff,newOff,guard,failure,Alternative.failure]
  have dep := (KernelFrame.childExitDeparts mi current found phase ran).1
  refine ⟨newOff,ctx,⟨parent,parent,parentAt,atParent.trans parentAt,rfl,rfl,.inl rfl⟩,
    by simp [KernelData.space?,spaces], fun _ _ _ _ => by rw [backing], by rw [backing]; exact Nat.le_refl _,
    fun p member => .inl (fs ▸ member), by rw [fs], fun _ _ _ _ _ _ => by rw [files], ?_, ?_, ?_, ?_⟩
  · apply (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestWire ProvableZdr.Gate.Proof.QuietRest.peer_of_sockets)
    intro target
    cases target <;> simp [KernelData.socketForTarget?,KernelData.socket?,sockets]
  · intro t mem
    rw [accepted] at mem
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_,old,_⟩ := dep.tasks t v hit
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some old)
  · intro p mem
    rw [accepted] at mem
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_,old,_⟩ := dep.groups p v hit
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some old)
  · intro t entry atU ph nr
    rw [atParent] at atU
    rcases ph with pending | ⟨reason,blocked⟩
    · exact oldOff (Sub.KfFields.pid1PendingCurrent inv atU pending)
    · exact Sub.HandlerWalks.close_kill_not_blocked (.inr rfl) (fun src => src.sourceFacts.machine)
        childStepHiddenParentFrame inv atU blocked (BitVec.eq_of_toNat_eq nr)

end ProvableZdr.Gate.Proof.Sub.ChildExec
