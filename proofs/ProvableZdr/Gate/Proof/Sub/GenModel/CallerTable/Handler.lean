import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Descriptors
import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Execve
import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.TransferCalls
import ProvableZdr.Gate.Proof.Machine.ChildCensus

/-! # PID 1's descriptor table and resources across a child's call

A call of the lone gate child leaves PID 1's row, PID 1's descriptor table and PID 1's liveness
as they were: `Kept T .namespaceInit` holds across each of the child's 21 calls, from the kernel the
machine invariant describes, where `T` is PID 1's table.

* `child_handler_callerTable`: `CallerTableExact s.external r.kernel`.
* `child_handler_pid1Resources`: PID 1 keeps its resources. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

/-- The machine invariant at a child's call: PID 1's row, in namespace init's group with no exit
work, its table present, and the child outside both. -/
theorem apart_of_inv {s : KernelState} {tid : Tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1) :
    ∃ init, s.external.task? pid1 = some init ∧ Apart init.fileTable .namespaceInit s.external := by
  obtain ⟨cur, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨group, only, init, initFound, holds, differs, _⟩ := ChildCases.childApart mi found child
  obtain ⟨init0, initFound0, initGroup, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain rfl : init0 = init := Option.some.inj (initFound0.symm.trans initFound)
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨_, _, ⟨ft, tabled⟩, _⟩ := KernelFrame.task_resources facts.tasks initFound holds
  refine ⟨init0, initFound, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [cur]; exact fun h => child (Option.some.inj h)
  · intro t got
    obtain rfl := Option.some.inj (initFound.symm.trans got)
    exact ⟨rfl, initGroup, initAlive⟩
  · intro other t ne got
    rcases only other t got with same | isInit
    · subst same
      obtain rfl := Option.some.inj (found.symm.trans got)
      exact ⟨Ne.symm differs, group⟩
    · exact (ne isInit).elim
  · rw [tabled]; rfl

private def childNumbers : List Nat :=
  [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 19, 20, 33, 34, 59, 117, 119, 158, 218, 231, 302]

private theorem child_census :
    ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∈ childNumbers := by
  decide

/-- `Kept T .namespaceInit` across a child's call, from an `Apart` kernel. -/
theorem child_handler_kept {s : KernelState} {tid : Tid} {answers r} {T : FileTableId}
    (mi : MachineInv s) (ap : Apart T .namespaceInit s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept T .namespaceInit s.external r.kernel := by
  have mem := child_census _ (mi.childCalls.pending_number child call)
  have targets := ChildCases.callerTargets mi call
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) h] at ran
    exact kept_read ap targets mi.sockets ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) h] at ran
    exact kept_write ap targets mi.sockets ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 2#64) h] at ran
    exact kept_open ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) h] at ran
    exact kept_close ap ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) h] at ran
    exact kept_lseek ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) h] at ran
    exact kept_mmap ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) h] at ran
    exact kept_mprotect ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) h] at ran
    exact kept_munmap ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) h] at ran
    exact kept_brk ran
  rcases List.mem_cons.mp mem with h | mem
  · have h16 : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq h
    have site := ChildCases.ioctlSite mi call h16
    rw [h16] at ran
    exact kept_ioctl site ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 19#64) h] at ran
    exact kept_readv ap targets mi.sockets ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 20#64) h] at ran
    exact kept_writev ap targets mi.sockets ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 33#64) h] at ran
    exact kept_dup2 ap ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 34#64) h] at ran
    exact kept_pause ap call child ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 59#64) h] at ran
    exact kept_execve mi ap call child ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 117#64) h] at ran
    exact kept_setresuid ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 119#64) h] at ran
    exact kept_setresgid ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 158#64) h] at ran
    exact kept_archPrctl ap ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) h] at ran
    exact kept_setTidAddress ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 231#64) h] at ran
    exact kept_exitGroup ap ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) h] at ran
    exact kept_prlimit ran
  cases mem

/-- PID 1's row and table across a child's call (`CallerTableExact`). -/
theorem child_handler_callerTable {s : KernelState} {tid : Tid} {answers r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ∀ {init},
      s.external.task? pid1 = some init →
      ∃ init', r.kernel.task? pid1 = some init' ∧ init'.fileTable = init.fileTable ∧
        ∀ {tbl}, s.external.fileTable? init.fileTable = some tbl →
          ∃ tbl', r.kernel.fileTable? init.fileTable = some tbl' ∧
            tbl'.descriptors = tbl.descriptors ∧ tbl'.reserved = tbl.reserved := by
  intro init found
  obtain ⟨init0, found0, ap⟩ := apart_of_inv mi call child
  obtain rfl : init0 = init := Option.some.inj (found0.symm.trans found)
  have frame := child_handler_kept mi ap call child ran ap
  obtain ⟨init', found'⟩ := Option.isSome_iff_exists.mp (frame.init (by rw [found0]; rfl))
  refine ⟨init', found', (frame.apart.init init' found').1, fun {tbl} tabled => ?_⟩
  exact ⟨tbl, frame.table.trans tabled, rfl, rfl⟩

/-- PID 1 keeps its resources across a child's call. -/
theorem child_handler_pid1Resources {s : KernelState} {tid : Tid} {answers r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ∀ {init init'}, s.external.task? pid1 = some init → r.kernel.task? pid1 = some init' →
      init.holdsResources = true → init'.holdsResources = true := by
  intro init init' _ found' _
  obtain ⟨_, _, ap⟩ := apart_of_inv mi call child
  have frame := child_handler_kept mi ap call child ran ap
  simp [Task.holdsResources, (frame.apart.init init' found').2.2]

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
