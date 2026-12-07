import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerIoctl

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.ForkHistory

/-! The successful PID-1 fork allocates a fresh child table.  The source table and all
open descriptions are carried verbatim, so it is an exact `Pid1FdsEq` edge. -/

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem pid1Fds_fork_made {k u : KernelData} {task child : Task}
    {proc group : Process} {parent : AddressSpace} {files : FileTable} {n : Nat}
    (made : Forks.Made k u task proc parent files n child group)
    (found : k.task? pid1 = some task)
    (tableOf : k.fileTable? task.fileTable = some files) :
    Pid1FdsEq k u := by
  have tid_ne : (⟨n⟩ : Tid) ≠ pid1 := by
    intro eq
    have same := congrArg Tid.val eq
    change n = 1 at same
    have fresh := made.fresh
    omega
  -- PID 1's row is kept up to the `PF_NPROC_EXCEEDED` flag the fork clears.
  obtain ⟨init', initTask, settled⟩ := forkSettled_found made.task?_pid1.symm found
  have apart : child.fileTable ≠ task.fileTable := by
    intro eq
    have below := Forks.table_below k task.fileTable files tableOf
    have above := made.table
    rw [eq] at above
    omega
  have initTable : u.fileTable? task.fileTable = some files := by
    simp only [KernelData.fileTable?, made.tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
    rw [ite_eq_right (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))]
    exact tableOf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init initFound
    have eq : init = task := Option.some.inj (initFound.symm.trans found)
    subst init
    exact ⟨init', initTask, (congrArg Task.fileTable settled).symm,
      fun h => (congrArg Task.holdsResources settled).symm.trans h⟩
  · intro init tbl initFound tblFound
    have initEq : init = task := Option.some.inj (initFound.symm.trans found)
    subst init
    have tableEq : tbl = files := Option.some.inj (tblFound.symm.trans tableOf)
    subst tbl
    exact ⟨files, initTable, rfl, rfl⟩
  · intro init tbl fd entry file initFound tblFound slot opened
    rw [← made.files] at opened
    exact ⟨file, opened, rfl, .refl _⟩
  · intro init tbl fd entry file initFound tblFound slot opened
    rw [made.files] at opened
    exact ⟨file, opened, rfl, .refl _⟩

theorem pid1Fds_fork_result {s : KernelState} {tid answers r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsEq s.external r.kernel := by
  obtain ⟨_, outcome⟩ := fork_image_result mi call number ran
  cases outcome with
  | refused same _ => rw [same]; exact .refl _
  | made found space table built _ _ _ =>
      exact pid1Fds_fork_made built found table

/-! The four descriptor audit points used by the step frame have named suppliers here.

* Child ioctl 16 is `peer_ioctl_kernel`, whose successful body leaves the kernel unchanged.
* 72 is absent from `childReplyNumbers`, so no accepted child reply can dispatch fcntl.
* PID-1 connect 42 reaches `ProcessConnect.ConnectCall.setState`, which edits only the socket
  state.  It does not edit tasks, file tables, or open files.
* Child close 3 reaches `KernelFrame.EntriesKept.releaseChecked`; its checked release keeps a
  description held by PID 1, with the concrete close walk supplied by `Handlers.close`.
-/

end ProvableZdr.Gate.Proof.KernelFrame
