import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRows
import ProvableZdr.Gate.Proof.Machine.ProcessKill

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

private abbrev KillState (base k : KernelData) := ParentMemory base k ∧ VM.NoKvm k

private theorem process_edit {base k} (alloc : PageAlloc base) (old : KillState base k)
    (pid : ProcessId) (f : Process → Process) : KillState base (k.modifyProcess pid f) := by
  have next : ParentMemory k (k.modifyProcess pid f) := .of_tables (fun _ t hit => ⟨t,hit,rfl⟩)
  exact ⟨old.1.trans next alloc,⟨old.2.files,old.2.vms⟩⟩

private theorem wake_task {base k} (alloc : PageAlloc base) (old : KillState base k) (tid : Tid) :
    KillState base (k.modifyTask tid fun t => {t with sharedSignalWake := true}) := by
  let f (t : Task) := {t with sharedSignalWake := true}
  have next : ParentMemory k (k.modifyTask tid f) :=
    .of_same (PageStep.modifyTask k tid f (fun _ => rfl)) ⟨rfl,rfl⟩
  exact ⟨old.1.trans next alloc,⟨old.2.files,old.2.vms⟩⟩

private theorem kill_effect {base k u group tid} (alloc : PageAlloc base) (old : KillState base k)
    (changed : Contracts.Sink.ChildKillEffect k group tid u) : KillState base u := by
  have woke : KillState base (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact old
    split
    · exact wake_task alloc old _
    · split <;> try exact old
      exact wake_task alloc (process_edit alloc old _ _) _
  cases changed with
  | unchanged => exact old
  | queued => exact process_edit alloc woke _ _
  | committed => exact process_edit alloc (process_edit alloc woke _ _) _ _

theorem parent_kill_handler {h s w} {answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 62)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  rw [nr] at ran
  suffices post : KillState s.external r.kernel from post.1
  apply Walk.dispatch_noKvm (fun x : KillState s.external _ => x.2) (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv call nr body
  exact kill_effect mi.peerPages.2 ⟨.refl _,mi.pid1.noKvm⟩ effect

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
