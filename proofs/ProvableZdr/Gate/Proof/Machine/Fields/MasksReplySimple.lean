import ProvableZdr.Gate.Proof.Machine.Fields.MasksWait
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.ProcessArch

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

theorem Masked.dispatch {k nr raw answers cpu r handler} (old : Rows k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) → Rows last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows r.kernel :=
  (dispatch_rel (R := Rows) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.tables q.tasks q.processes) ran).1

theorem Masked.returning {k nr raw answers cpu r} (old : Rows k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) → Rows last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows r.kernel := by
  apply Masked.dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

theorem Masked.growing {α : Type} {op : SysM α} (body : Masked op) : Masked (growingStacks op) :=
  fun m run => Contracts.Sink.growing_stacks_preserves op Rows Rows (fun _ _ _ old r => body old r)
    (fun _ a b c d e old => old.grow a b c d e) m run

theorem Masked.currentTask (f : Task → Task) (same : ∀ t, TaskStep t (f t)) : Masked (modifyCurrentTask f) := by
  intro c last out m ran
  obtain ⟨tid,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact m.set row _ (same t)

private theorem clearTid (a : BitVec 64) : Masked (SetTidAddress.execute a) := by
  have current : Masked getCurrent := by
    intro c l v m r
    obtain ⟨rfl,_⟩ := run_getCurrent r
    exact m
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact current
    | with_reducible exact Masked.currentTask _ (fun _ => ⟨id, id, fun _ _ mem _ => mem⟩)
    | mask_walk

private theorem waitCall (raw : RawArguments) : Masked (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | with_reducible exact Masked.wait .. | mask_walk

/-- Table and signal-view frames for the scalar handlers, wait4 and the descriptor allocators. -/
theorem simple_rows {k nr raw answers cpu r} (m : Rows k) (sockets : OnlyVsockSockets k)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨tasks,_,_,groups,_⟩ := Files.open_dispatch_process_tables ran
    exact m.tables tasks groups
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq h] at ran
    have eq := (ProcOpen.close_dispatch_frames sockets ran).1
    exact m.tables (congrArg Prod.snd eq) (congrArg (fun x => x.1.1) eq)
  · rw [show nr = 8 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.Seek.dispatch_all ran).1
  · rw [show nr = 9 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.MmapCall.dispatch ran).1
  · rw [show nr = 10 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VirtualMemory.dispatch (.inl rfl) ran).1
  · rw [show nr = 11 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VirtualMemory.dispatch (.inr (.inl rfl)) ran).1
  · rw [show nr = 12 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VirtualMemory.dispatch (.inr (.inr rfl)) ran).1
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq h] at ran
    apply m.setter (dup2_dispatch_from_placement ?_ sockets ran).1
    intro c last v accepted
    rcases Installs.dup2_run _ accepted with same | ⟨table, caller, descriptor, _, _, _, how⟩
    · exact .inl same
    · exact .inr ⟨_,_,_,how⟩
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq h] at ran
    exact Masked.dispatch m (handler := fun _ => Pause.execute) rfl (fun r => Masked.block _ m r) ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VsockCall.dispatch sockets ran)
  · rw [show nr = 61 from BitVec.eq_of_toNat_eq h] at ran
    exact Masked.dispatch m (handler := fun a => growingStacks (Wait4.execute a)) rfl
      (fun r => Masked.growing (waitCall _) m r) ran
  · rw [show nr = 117 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inl rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩
  · rw [show nr = 119 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inr rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran
    exact Masked.returning m (fun a => SetTidAddress.execute a.arg1) rfl (fun r => clearTid _ m r) ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.SleepCall.dispatch ran)
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.PipeCreate.dispatch ran).1
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.prlimit ran).1
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.Random.dispatch ran).1

end ProvableZdr.Gate.Proof.MaskSteps
