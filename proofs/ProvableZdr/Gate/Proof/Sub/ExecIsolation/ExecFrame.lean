import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecLookup

/-!
# `ExecFrame`: a committed exec of a child lands at the engine image

Part (3) of the image frame decomposition (`Sub/ChildExec/ImageParts.lean`). The committing run of
call 59 installs the file its lookup found (`exec_read`), and a lookup of `/engine` on the
source's file system finds inode 4 (`open_engine`). What is not carried anywhere yet is that the
path the child passes is `/engine`: `ExecPath` states it in the terms of the walk, and
`execFrame` proves `ExecFrame` from it.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs

/-- Fact (a) for one pending `execve`, through a property `S` of the kernel: `S` holds at the
source, the stack-growth retries of this call keep it, and under `S` the path the handler copies
from the caller's address space is `/engine`. -/
def ExecPathStable (s : KernelState) {tid : Tid} (call : KernelData.PendingSyscall s.external tid)
    (S : KernelData → Prop) : Prop :=
  S s.external ∧
  (∀ {c : Context} {id start count rem stack}, S c.kernel →
    (Execve.execute (Engine.syscallArguments call.entry.context)).run c =
      .error (.input (.grewStack id start count rem)) →
    c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
    S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind)) ∧
  ∀ k, S k → ∀ space allocation path, k.currentSpace? = some space →
    Files.copyPath space k.backing (Engine.syscallArguments call.entry.context).arg1.toNat
      allocation = .copied path → path = enginePath

/-- Premise, fact (a): the pending `execve` of a task other than PID 1 names
`/engine`. RDI is the configuration word at `0x44e018`, whose boot value `0x407105` is the address
of `"/engine\0"` in the measured image (`Gate.child_exec_vectors`). -/
def ExecPath : Prop :=
  ∀ {h s w} {tid : Tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 59 →
    ∃ S, ExecPathStable s call S

/-- The core of `ExecFrame`: with the path of the pending call known, the committed exec leaves
`tid` in the address space of inode 4. -/
theorem exec_outside_core {h s w u es answers} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s, .reply answers, u, es⟩ tid = true)
    (path : ∀ call : KernelData.PendingSyscall s.external tid,
      s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 59 →
      ∃ S, ExecPathStable s call S) :
    ∀ task, u.external.task? tid = some task → childExecutable u tid = some 4 := by
  intro task after
  obtain ⟨old, found⟩ := Sub.ChildExec.ImageParts.executed_present hit
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
    KernelFrame.executed_handler mi step hit found
  obtain ⟨S, start, grow, literal⟩ := path call pending nr
  obtain ⟨v, ⟨hS, tree⟩, _, holds⟩ := exec_read mi call nr run out
    (S := fun k => S k ∧ k.fileSystem = s.external.fileSystem) ⟨start, rfl⟩
    (fun held failed boundary => ⟨grow held.1 failed boundary, by
      unfold StackGrowth.grow; split <;> exact held.2⟩)
  have isEngine : v.path = enginePath :=
    literal v.kernel hS v.space v.allocation v.path holds.space holds.copied
  have opened := holds.opened
  rw [isEngine] at opened
  have file4 : v.file.file = 4 :=
    open_engine inv (holds.openingFiles.trans tree) opened
  obtain ⟨t, row, exe⟩ := holds.executable_file
  have handled := KernelFrame.childExecveFilesFilters mi call nr run
  have completed := KernelFrame.completion handled.1.1.ready handled.2 done_
  obtain ⟨prior, was, keeps⟩ := completed.child.tasks tid task after
  cases Option.some.inj (row.symm.trans was)
  change ((u.external.task? tid).bind (fun t => u.external.space? t.space)).bind (·.executable) =
    some 4
  rw [after, Option.bind_some, keeps.1, completed.child.exe, exe, file4]

/-- `ExecFrame` from fact (a). -/
theorem execFrame (path : ExecPath) : Sub.ChildExec.ImageParts.ExecFrame := by
  intro h s w u es answers tid inv mi other step hit task after
  exact .inl (exec_outside_core inv mi step hit
    (fun call pending nr => path call inv mi other pending nr) task after)

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
