import ProvableZdr.Gate.Proof.Machine.ProcessDescriptors
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import LinuxUserProofs.VM.OpenFresh
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Installing a fresh description keeps the pipe descriptions used by blocked tasks. -/
theorem HandlerState.installFacts {k : KernelData} {child} (h : HandlerState child k)
    (table : FileTableId) (fd : DescriptorNumber) (file : OpenFile) (cloexec : Bool) :
    Facts (k.installOpenFile table fd file cloexec) child := by
  have mid := h.modifyFileTable table (·.insert fd ⟨k.freshOpenFile, cloexec⟩)
  apply mid.facts.openFiles
  intro id _ pipe
  change (k.openFiles.openFiles.get? id).any _ = true at pipe
  change ((k.openFiles.openFiles.insert k.freshOpenFile file)[id]?).any _ = true
  rw [Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    obtain rfl : k.freshOpenFile = id := Std.LawfulEqCmp.eq_of_compare eq
    rw [VM.freshOpenFile_get?] at pipe
    contradiction
  · exact pipe

theorem HandlerState.install {k : KernelData} {child} (h : HandlerState child k)
    (table : FileTableId) (fd : DescriptorNumber) (file : OpenFile) (cloexec : Bool)
    (safe : ∀ obj, file.target ≠ .driver (.kvm obj)) :
    HandlerState child (k.installOpenFile table fd file cloexec) := by
  refine ⟨h.installFacts table fd file cloexec, ⟨?_, h.noKvm.vms⟩,
    ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩
  intro id opened lookup
  change (k.openFiles.openFiles.insert k.freshOpenFile file)[id]? = some opened at lookup
  rw [Std.TreeMap.getElem?_insert] at lookup
  split at lookup
  · cases lookup; exact safe
  · exact h.noKvm.files _ _ lookup

theorem socket_completed {s u : KernelState} {child tid raw answers r es}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 41 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  apply Handles.returningAt (body := fun raw => Socket.Create.execute (.decode raw)) rfl _ ran
  intro v last body
  apply Installs.socket_preserves (HandlerState child) _ _ _ (HandlerState.of_machine mi old) body
  · intro k table fd h
    exact h.modifyFileTable table (·.retainCapacity fd)
  · intro k table fd sockets id status flag h
    exact (h.withIO (sockets := sockets)).install table fd _ flag (fun _ eq => nomatch eq)


open Files.WriteActions.KernelKeeps in
theorem pipe_body_preserves {S : KernelData → Prop} {owns : FileTableId → Prop} (addr : BitVec 64) (flags : BitVec 32)
    (owner : ∀ {k : KernelData} {t}, S k → k.currentTask? = some t → owns t.fileTable)
    (write : ∀ ptr bytes full, Files.WriteActions.KernelKeeps S (writeUserBytes ptr bytes full))
    (install : ∀ table, owns table → ∀ fd id status flag, Files.WriteActions.KernelKeeps S (modifyKernel fun k =>
      k.installOpenFile table fd {target := .pipe id, offset := 0, status} flag))
    (newPipe : ∀ id : PipeId, Files.WriteActions.KernelKeeps S (modifyKernel fun k => {k with pipes := k.pipes.insert id {}})) :
    Files.WriteActions.KernelKeeps S (Pipe.create addr flags) := by
  have actor {α : Type} (f : Task → SysM α) (rest : ∀ t, owns t.fileTable → Files.WriteActions.KernelKeeps S (f t)) :
      Files.WriteActions.KernelKeeps S (getCurrentTask >>= f) := by
    intro ctx last v held ran
    obtain ⟨t, m, got, tail⟩ := run_bind_ok (a := getCurrentTask) ran
    obtain ⟨rfl, found⟩ := run_getCurrentTask got
    exact rest t (owner held found) held tail
  unfold Pipe.create
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  repeat' (try dsimp only) <;> first
    | with_reducible exact install _ (by assumption) ..
    | with_reducible exact newPipe _
    | with_reducible exact write ..
    | with_reducible exact action_read Walk.Reads.allocation
    | with_reducible exact action_read Walk.Reads.table
    | with_reducible exact action_read (Walk.Reads.limit _)
    | with_reducible exact action_read (Walk.Reads.reservation ..)
    | with_reducible exact getState
    | with_reducible exact answer
    | with_reducible refine actor _ (fun _ auth => ?_)
    | with_reducible apply ret
    | with_reducible apply stop
    | with_reducible apply branch
    | with_reducible refine seq ?_ (fun _ => ?_)
    | split

private theorem pipeBody (child : Option Tid) (addr : BitVec 64) (flags : BitVec 32) :
    StateAction child (Pipe.create addr flags) := by
  refine pipe_body_preserves (S := HandlerState child) (owns := fun _ => True) addr flags (fun _ _ => trivial) ?_ ?_ ?_
  · intro ptr bytes full ctx last v h ran; exact h.memory (MemoryFrame.write ran)
  · rintro table _ fd id status flag _ _ _ h ⟨⟩
    exact h.install _ _ _ _ (fun _ eq => nomatch eq)
  · rintro id _ _ _ h ⟨⟩
    exact h.withIO (pipes := _)

theorem pipe_completed {s u : KernelState} {child tid raw answers r es}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 293 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  apply Handles.returningAt (body := fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl _ ran
  exact fun ran => StateAction.growing (pipeBody child _ _) (HandlerState.of_machine mi old) ran

end ProvableZdr.Gate.Proof.Procs
