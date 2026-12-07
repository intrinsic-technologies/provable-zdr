import ProvableZdr.Gate.Proof.Machine.Quiet.EpollWait

namespace ProvableZdr.Gate.Proof.Quiet.Retry.Polling
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Files.WriteActions Counter
open scoped Counter

private theorem loop {base : KernelData} {α β : Type} (xs : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x b, Keeps base (f x b)) :
    Keeps base (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact KernelKeeps.ret (base := Table base) _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine KernelKeeps.seq (base := Table base) (each x init) ?_
    rintro (b | b)
    · exact KernelKeeps.ret (base := Table base) _
    · exact ih _

private theorem rangeLoop {base : KernelData} {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ x b, Keeps base (f x b)) :
    Keeps base (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ init f each

private theorem mapList {base : KernelData} {α β : Type} (xs : List α)
    (f : α → SysM β) (each : ∀ x, Keeps base (f x)) : Keeps base (xs.mapM f) := by
  suffices go : ∀ ys acc, Keeps base (List.mapM.loop f ys acc) from fun {_ _ _} h ran => go xs [] h ran
  intro ys
  induction ys with
  | nil => intro acc; unfold List.mapM.loop; exact KernelKeeps.ret (base := Table base) _
  | cons x xs ih =>
    intro acc
    unfold List.mapM.loop
    exact KernelKeeps.seq (base := Table base) (each x) fun b => ih (b :: acc)

private theorem mapped {base : KernelData} {α β : Type} (f : α → β) {op : SysM α} (h : Keeps base op) :
    Keeps base (f <$> op) := by
  rw [map_eq_pure_bind]
  exact KernelKeeps.seq (base := Table base) h fun _ => KernelKeeps.ret (base := Table base) _

private theorem inspect {base : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, Table base c.kernel → Keeps base (f c)) : Keeps base (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem query (base : KernelData) (entries : List Poll.Entry) :
    Keeps base ((privconst% LinuxUser.Syscalls.Files.Poll LinuxUser.Syscalls.Files.Poll.query) entries) := by
  have file (k t fd) : Keeps base (Syscalls.Files.descriptorContext? k t fd) := by
    unfold Syscalls.Files.descriptorContext?
    repeat' counter_step
  have ready (k t e) : Keeps base (Syscalls.Files.Poll.readiness k t e) := by
    unfold Syscalls.Files.Poll.readiness Syscalls.Files.FileOperations.pollReadiness
      Syscalls.Files.gapOnDeviceNodeOrDevtmpfsFile Syscalls.Files.deviceNodeGap
    repeat' first | with_reducible apply file | counter_step
  have rev (filter) : Keeps base (Syscalls.Files.Poll.ReventsChoice.read filter) := by
    unfold Syscalls.Files.Poll.ReventsChoice.read
    repeat' counter_step
  have table : Keeps base getFileTable := fun h ran => (Walk.Reads.table ran) ▸ h
  expandWait LinuxUser.Syscalls.Files.Poll query
  repeat' first
    | with_reducible exact table
    | (with_reducible apply mapList; intro x
       repeat' first | with_reducible apply ready | with_reducible apply mapped | with_reducible apply rev | counter_step)
    | counter_step

private theorem finish (base : KernelData) (addr : Nat) (values : List (BitVec 16)) (err : Option Errno) :
    Keeps base ((privconst% LinuxUser.Syscalls.Files.Poll LinuxUser.Syscalls.Files.Poll.finish) addr values err) := by
  have short (n m) : Keeps base (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' counter_step
  have count : Keeps base readCount := by unfold readCount; repeat' counter_step
  have fault (a n) : Keeps base (failStore a n) := by
    rintro c _ _ held ⟨⟩
    exact (memory_ttys (Procs.MemoryFrame.failedStore c.kernel _ _)).trans held
  expandWait LinuxUser.Syscalls.Files.Poll finish
  repeat' first
    | (with_reducible apply rangeLoop; intro i acc; repeat' first | with_reducible apply KernelKeeps.access | counter_step)
    | with_reducible apply fault
    | with_reducible apply short
    | with_reducible exact count
    | counter_step
  -- The copy-out loop (lean-x86): each store is `copyToUser` then `setKernel`.
  all_goals
    apply loop
    rintro ⟨value, index⟩ acc
    try dsimp only
    apply inspect; intro c held
    repeat' first
      | (rintro _ _ _ _ ⟨⟩; exact (memory_ttys (Procs.MemoryFrame.copy (by assumption))).trans held)
      | counter_step

theorem pollFrames (tid t e w) : WaitFrames TtyKept tid t e (.poll w) := by
  have resumeChoice (base : KernelData) : Keeps base Syscalls.Files.Poll.ResumeChoice.read := by
    unfold Syscalls.Files.Poll.ResumeChoice.read; repeat' counter_step
  refine ⟨?_, ?_, ?_⟩
  · apply Counter.act
    intro base
    unfold Syscalls.Files.Poll.resume
    repeat' first
      | with_reducible apply KernelKeeps.access
      | with_reducible apply resumeChoice
      | with_reducible apply query
      | with_reducible apply finish
      | with_reducible apply expiry
      | counter_step
  · intro op h; cases h
    apply Counter.act
    intro base
    unfold Syscalls.Files.Poll.interrupt
    repeat' first
      | with_reducible apply KernelKeeps.access
      | with_reducible apply query
      | with_reducible apply finish
      | counter_step
  · rintro out _ _ _ ⟨⟩; exact .refl _

end ProvableZdr.Gate.Proof.Quiet.Retry.Polling
