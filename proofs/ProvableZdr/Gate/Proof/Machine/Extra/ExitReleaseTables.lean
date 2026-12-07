import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseResources
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM KernelFrame

/-- The release loop preserves every reference held by a surviving task; a
socket that survives the loop has its original state and pending error. -/
structure DepartedFiles (base k : KernelData) : Prop where
  tables : ReleaseTables k
  tasks : k.tasks = base.tasks
  files : ∀ tid task wait file, base.task? tid = some task → task.heldWait = some wait →
    file ∈ wait.references → k.openFiles.openFiles.get? file = base.openFiles.openFiles.get? file
  sockets : Files.SocketSurvivors base k

private theorem DepartedFiles.checked {base k u : KernelData} {fd events} (state : DepartedFiles base k)
    (ran : k.releaseOpenFileCheckedE fd = .ok (u,events)) : DepartedFiles base u := by
  obtain ⟨mid,more,ok,tables,kept,held⟩ := release_open_tables state.tables fd
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (ok.symm.trans ran))
  refine ⟨tables,kept.tasks.trans state.tasks,?_,state.sockets.trans (Files.release_open_survivors state.tables.protocols ran)⟩
  intro tid task wait file row waitRow ref
  have here : k.task? tid = some task := by simpa only [KernelData.task?,state.tasks] using row
  exact (held _ (held_by_wait here waitRow ref)).trans (state.files _ _ _ _ row waitRow ref)

private theorem DepartedFiles.frame {base k u : KernelData} (h : DepartedFiles base k)
    (rows : u.tasks = k.tasks) (fds : u.openFiles = k.openFiles) (pipes : u.pipes = k.pipes)
    (sockets : u.sockets = k.sockets) (kvm : u.drivers.kvm = k.drivers.kvm) : DepartedFiles base u := by
  refine ⟨h.tables.frame fds pipes sockets kvm,rows.trans h.tasks,?_,?_⟩
  · rw [fds]; exact h.files
  · simpa only [Files.SocketSurvivors,KernelData.socket?,sockets] using h.sockets

/-- Run the kernel's release walk with file ownership and saved-wait
references. This includes releasing all descriptors in the departed table. -/
theorem release_departed_files {k u : KernelData} {task events} (initial : ReleaseTables k)
    (ran : k.releaseDepartedE [task] = .ok (u,events)) : DepartedFiles k u := by
  obtain ⟨ran,-⟩ := KernelData.releaseDepartedE_ok ran
  refine KernelData.releaseDeparted_one_rec (DepartedFiles k) ⟨initial,rfl,fun _ _ _ _ _ _ _ => rfl,.refl _⟩
    ?_ ?_ ?_ ?_ ran
  · intro g sp ft fs h _ _ _; exact h.frame rfl rfl rfl rfl rfl
  · intro g fd h
    obtain ⟨mid,more,ok,-,-,-⟩ := release_open_tables h.tables fd
    obtain ⟨-,rfl,-⟩ := KernelData.releaseOpenFileCheckedE_ok ok
    exact h.checked ok
  · intro g t h; exact h.frame rfl rfl rfl rfl rfl
  · intro g pages h; exact h.frame rfl rfl rfl rfl rfl

/-- A wait resolves the same socket after release: its description survives
and the new table contains that endpoint. -/
theorem DepartedFiles.waitSocket {k u : KernelData} (release : DepartedFiles k u) (initial : ReleaseTables k)
    {tid task wait fd} (found : k.task? tid = some task) (held : task.heldWait = some wait)
    (member : fd ∈ wait.references) :
    u.sockets.waitSocket? u.openFiles fd = k.sockets.waitSocket? k.openFiles fd := by
  have same := release.files tid task wait fd found held member
  unfold SocketTable.waitSocket?
  rw [same]
  cases file : k.openFiles.openFiles.get? fd with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    by_cases path : (!f.hasFlag Syscalls.Files.OpenFlags.O_PATH) = true
    · simp only [path,guard,ite_true,pure,Option.bind_some]
      cases tgt : f.target <;> try rfl
      rename_i sid
      have target := release.tables.files fd f (same.trans file)
      rw [tgt] at target
      obtain ⟨sock,hit⟩ := Option.isSome_iff_exists.mp target
      have prior := release.sockets sid sock hit
      change u.socket? sid = k.socket? sid
      exact hit.trans prior.symm
    · simp [guard,path,failure,Alternative.failure]

/-- Socket wait validation on VSOCK uses its retained endpoint, so either
open-file table validates it. -/
theorem vsock_valid_of_endpoints {k u : KernelData} (v : VsockWait)
    (same : ∀ fd ∈ (Wait.socket (.vsock v)).references,
      u.sockets.waitSocket? u.openFiles fd = k.sockets.waitSocket? k.openFiles fd)
    (valid : k.sockets.socketWaitValid k.openFiles k.nextPidIdentity (.vsock v) = true) :
    u.sockets.socketWaitValid u.openFiles u.nextPidIdentity (.vsock v) = true := by
  cases v with
  | connect fd =>
    have waiter := same fd (show fd ∈ (Wait.socket (.vsock (.connect fd))).references by simp [Wait.references,SocketWait.references])
    simpa only [SocketTable.socketWaitValid,waiter] using valid
  | send iter | receive iter =>
    have waiter := same iter.file (by
      simp [Wait.references,SocketWait.references])
    simpa only [SocketTable.socketWaitValid,waiter] using valid

theorem DepartedFiles.vsock_valid {k u : KernelData} (release : DepartedFiles k u) (initial : ReleaseTables k)
    {tid task} (found : k.task? tid = some task) (v : VsockWait)
    (held : task.heldWait = some (.socket (.vsock v)))
    (valid : k.sockets.socketWaitValid k.openFiles k.nextPidIdentity (.vsock v) = true) :
    u.sockets.socketWaitValid u.openFiles u.nextPidIdentity (.vsock v) = true := by
  exact vsock_valid_of_endpoints v (fun _ member => release.waitSocket initial found held member) valid

end ProvableZdr.Gate.Proof.Extra.KernelStop
