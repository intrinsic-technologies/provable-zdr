import ProvableZdr.Gate.Proof.Machine.Fields.MasksWait
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.MaskSteps.Regular
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files.WriteActions

private theorem stripped {k : KernelData} (m : Rows k) (file cred) : Rows (k.removeFilePrivileges file cred) :=
  let q := Quiet.removePrivileges k file cred
  m.tables q.tasks q.processes

theorem signal : Masked SendSignal.sendFileSizeSignal := by
  intro c last out m ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨tid, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare tid t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) tid t Signal.SI_USER _ _ _ prep
  have prior : Rows next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ m
  cases del with
  | dropped => cases r3; exact prior
  | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    apply prior.modify tid
    intro t _
    refine ⟨id,id,?_⟩
    intro _ i hit nr
    rcases List.mem_append.mp hit with mem | one
    · exact mem
    · obtain rfl := List.mem_singleton.mp one
      exact (show Signal.SIGXFSZ ≠ Signal.SIGKILL by decide) ((prepare_queued_number prep).symm.trans nr) |>.elim

theorem write {k : KernelData} {table : FileTable} (m : Rows k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64) :
    Masked (Write.executeFile d space buf count) := by
  intro c l out h ran
  obtain ⟨_,_,post⟩ := file_kernel_result (base := Rows) (post := fun _ => Rows) d space buf count signal
    (fun _ _ h => h) (fun _ _ cred => stripped m _ cred)
    (fun _ _ _ choice => m.setter (SetterFrame.RegularWrite.write_effect _ choice)) h ran
  exact post

theorem iovecs (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) : Masked (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | mask_walk

theorem mapped {α β} (f : α → β) {a : SysM α} (h : Masked a) : Masked (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

macro "regular_walk" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with signal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply iovecs
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.getState
  | with_reducible apply Masked.read (Reads.importIovecs ..)
  | with_reducible apply mapped
  | mask_walk)

private theorem refusal {k : KernelData} (m : Rows k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Masked (check i)) :
    Masked (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact stripped m _ _)
    | with_reducible exact reads _
    | regular_walk

private theorem writevChoice {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    Masked (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Masked (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' regular_walk

theorem writev {k : KernelData} {table : FileTable} (m : Rows k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    Masked (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible exact KernelKeeps.effect (m.setter (SetterFrame.RegularWrite.writev_effect ..))
    | (with_reducible apply refusal m; intro n; exact iovecs ..)
    | with_reducible apply writevChoice
    | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.direct
    | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.immutable
    | regular_walk

private theorem readChoice (call pos k ctx regular) : Masked (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' regular_walk

private theorem offset {k : KernelData} (m : Rows k) (id file pos) : Rows (k.setOpenFileOffset id file pos) :=
  m.tables rfl rfl

private theorem readEffect {k : KernelData} {table : FileTable} (m : Rows k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) : Masked (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact offset (m.setter (SetterFrame.userCopy (by assumption))) _ _ _)
    | (apply KernelKeeps.effect; exact m.setter (SetterFrame.userCopy (by assumption)))
    | regular_walk

theorem read {k : KernelData} {table : FileTable} (m : Rows k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : Masked (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply readEffect m
    | with_reducible apply readChoice
    | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.direct
    | regular_walk

private theorem readvChoice {k : KernelData} {table : FileTable} (c : Readv.Context k table) (reg) :
    Masked (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' regular_walk

private theorem readvEffect {k : KernelData} {table : FileTable} (m : Rows k) (c : Readv.Context k table)
    (ch : Readv.Choice k c) : Masked (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect; exact offset (m.setter (SetterFrame.RegularRead.copy_iovecs (by assumption))) _ _ _)
    | (apply KernelKeeps.effect; exact m.setter (SetterFrame.RegularRead.copy_iovecs (by assumption)))
    | regular_walk

theorem readv {k : KernelData} {table : FileTable} (m : Rows k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : Masked (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect m
    | with_reducible apply readvChoice
    | with_reducible apply ProvableZdr.Gate.Proof.Files.WriteActions.direct
    | regular_walk

end ProvableZdr.Gate.Proof.MaskSteps.Regular
