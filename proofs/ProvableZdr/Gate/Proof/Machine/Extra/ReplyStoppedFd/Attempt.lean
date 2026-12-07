import ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Packet

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- Classify the failed attempt of a syscall that writes into PID 1's
anonymous memory. The success case is handled by the syscall's effect proof. -/
def FailedAttempt {α : Type} (k : KernelData) (op : SysM α) : Prop :=
  ∀ c, sameExceptBacking k c.kernel → c.failedGrowths ≠ none →
    ∀ why, op.run c = .error why → ReadStop k c why

namespace FailedAttempt
variable {k : KernelData} {α β : Type}

theorem before {op : SysM α} {f : α → SysM β} (first : WriteStep k op)
    (rest : ∀ x, FailedAttempt k (f x)) : FailedAttempt k (op >>= f) := by
  intro c frame active why refused
  have safe := first c frame active
  rw [StateT.run_bind] at refused
  cases got : op.run c with
  | error no =>
    rw [got] at refused safe
    cases refused
    exact safe
  | ok p =>
    obtain ⟨v,mid⟩ := p
    rw [got] at refused safe
    have stopped := rest v mid safe.tables safe.growth why refused
    refine ⟨stopped.toCopyStop, ?_⟩
    intro sid start count left h
    exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le
      (List.length_pos_iff.mpr (stopped.packet _ _ _ _ h)) safe.length)

theorem ret (v : α) : FailedAttempt k (Pure.pure v) := by
  intro _ _ _ _ refused
  cases refused

theorem branch {test : Prop} [Decidable test] {yes no : SysM α}
    (ok : FailedAttempt k yes) (other : FailedAttempt k no) :
    FailedAttempt k (if test then yes else no) := by split <;> assumption

end FailedAttempt

namespace AttemptRead
variable {k : KernelData} {α : Type}

theorem liftStep {op : SysM α} (read : ∀ g, sameExceptBacking k g → ReadStep g op) : WriteStep k op :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.from_read) read

theorem state : WriteStep k (get : SysM Context) :=
  fun _ frame active => ⟨frame,active,Nat.le_refl _⟩

theorem answer : WriteStep k readAnswer := liftStep fun g _ =>
  (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) g

private theorem reservationRead (g : KernelData) (tab lim ceil start) :
    ReadStep g (Syscalls.Files.DescriptorReservationChoice.read tab lim ceil start) := by
  unfold Syscalls.Files.DescriptorReservationChoice.read
  apply ReadStep.of_bind ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy
    ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) g)
  intro a
  cases a <;> try dsimp only
  all_goals repeat' first | apply ReadStep.of_invalid | apply ReadStep.of_pure | split

theorem reservation (tab lim ceil start) :
    WriteStep k (Syscalls.Files.DescriptorReservationChoice.read tab lim ceil start) :=
  liftStep fun g _ => reservationRead g tab lim ceil start

theorem table {tab : FileTable} (found : k.currentFileTable? = some tab) : WriteStep k getFileTable := by
  intro c frame active
  have atC : c.kernel.currentFileTable? = some tab := by rw [show c.kernel = _ from frame]; exact found
  have got : getFileTable.run c = .ok (tab,c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind,atC]; rfl
  rw [got]
  exact ⟨frame,active,Nat.le_refl _⟩

theorem task {t : Task} (found : k.currentTask? = some t) : WriteStep k getCurrentTask := by
  intro c frame active
  have atC : c.kernel.currentTask? = some t := by rw [show c.kernel = _ from frame]; exact found
  have got : getCurrentTask.run c = .ok (t,c) := by
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,atC]; rfl
  rw [got]
  exact ⟨frame,active,Nat.le_refl _⟩

theorem limit {p : Process} {lim : ResourceLimit} (found : k.currentProcess? = some p)
    (known : p.limits.limit RLIMIT_NOFILE = .known lim) : WriteStep k (Syscalls.Files.resourceLimit RLIMIT_NOFILE) := by
  intro c frame active
  have atC : c.kernel.currentProcess? = some p := by rw [show c.kernel = _ from frame]; exact found
  have got : getProcess.run c = .ok (p,c) := by
    simp only [getProcess,StateT.run_bind,StateT.run_get,pure_bind,atC]; rfl
  have read : (Syscalls.Files.resourceLimit RLIMIT_NOFILE).run c = .ok (lim,c) := by
    unfold Syscalls.Files.resourceLimit
    rw [StateT.run_bind,got]
    dsimp only [Bind.bind,Except.bind]
    rw [known]
    rfl
  rw [read]
  exact ⟨frame,active,Nat.le_refl _⟩

theorem bytes {t : Task} {sp : AddressSpace} (pages : WriterPages k) (row : k.currentTask? = some t)
    (sid : t.space = ⟨0⟩) (live : k.currentSpace? = some sp) (addr bytes full) :
    WriteStep k (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.of_bind) answer
  intro a
  cases a <;> first
    | exact WriteStep.counted pages row sid live _ _ _ _
    | exact liftStep (fun g _ => ReadStep.of_invalid g)

end AttemptRead
end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
