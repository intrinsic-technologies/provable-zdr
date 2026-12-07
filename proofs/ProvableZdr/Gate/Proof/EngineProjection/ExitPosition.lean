import ProvableZdr.Gate.Proof.EngineProjection.ReleasePosition
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextNotify
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextExit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk

theorem ReleaseState.ofTables {k u : KernelData} (h : ReleaseState k)
    (files : u.openFiles = k.openFiles) (vms : u.drivers.kvm = k.drivers.kvm) (sockets : u.sockets = k.sockets) :
    ReleaseState u := by
  refine ⟨fun {_ _ _} row tag => h.bounded (files ▸ row) tag,⟨?_,?_⟩,
    fun id sock row => h.sockets id sock (by simpa only [KernelData.socket?,sockets] using row)⟩
  · rw [files]; exact h.free.files
  · change u.drivers.kvm.vms.toList = []; rw [vms]; exact h.free.vms

/-- Apply the resource walk common to signal death, exit stages and exec completion. -/
theorem exitEdit {k u} (edits : Pid1Entries.FsContextExit.Edit k u) (old : ReleaseState k) :
    ReleaseState u := by
  induction edits with
  | tables eq =>
    exact old.ofTables (congrArg (fun p => p.1.2.2.2.2.2.1) eq)
      (congrArg (fun p => p.1.2.2.2.2.2.2) eq) (congrArg (fun p => p.2.2) eq)
  | stores frame =>
    cases Procs.MemoryFrame.of_stores frame
    exact old.ofTables rfl rfl rfl
  | release ran => exact departed old ran
  | install _ _ _ _ _ _ _ _ _ files vms _ _ sockets => exact old.ofTables files vms sockets
  | trans _ _ first last => exact last (first old)

theorem ReleaseState.grows {k u} (old : ReleaseState k) (grow : Grows k u) : ReleaseState u := by
  apply grow.induct_state old
  intro base id a n r bound h
  unfold StackGrowth.grow
  split <;> exact h.ofTables rfl rfl rfl

theorem exitGroup {k raw answers cpu r} (old : ReleaseState k)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) : ReleaseState r.kernel := by
  refine Walk.dispatch_noKvm ReleaseState.free
    (handler := fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) rfl ?_ ran
  intro last out wrapped
  apply stack_retries (Q := fun _ k => ReleaseState k) _ wrapped
  intro c last out grows actual
  exact exitEdit (Pid1Entries.FsContextExit.group c.kernel _ (ctx := c) (.tables rfl) actual) (old.grows grows)

theorem exitAdvance {k work answers cpu r} (old : ReleaseState k)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : ReleaseState r.kernel := by
  obtain ⟨last,body,final⟩ := Walk.runOutcome_ok ran
  rw [final]
  unfold Syscalls.advanceExit at body
  apply stack_retries (Q := fun _ k => ReleaseState k) _ body
  intro c last out grows actual
  exact exitEdit (Pid1Entries.FsContextExit.advance c.kernel work none (ctx := c) (.tables rfl) actual) (old.grows grows)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
