import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawExit
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk

/-- A child handles its own I/O. Fatal delivery can leave the kernel idle. -/
private structure OffParent (origin k : KernelData) : Prop where
  back : WaitBack origin k
  other : k.current ≠ some pid1

private theorem OffParent.tables {origin k u : KernelData} (h : OffParent origin k)
    (tasks : u.tasks = k.tasks) (current : u.current = k.current) : OffParent origin u :=
  ⟨h.back.trans (.phase (.of_tasks tasks)), current ▸ h.other⟩

private instance (origin : KernelData) : RetryWalk.BodyProperty (OffParent origin) where
  tables h tasks _ _ _ _ _ _ current := h.tables tasks current
  task {k i t a} h row live space proc cur := by
    have other : i ≠ pid1 := fun eq => h.other (eq ▸ cur)
    exact ⟨h.back.trans (.phase (PhaseEq.other a other)),h.other⟩
  stores h st := by cases Procs.MemoryFrame.of_stores st; exact h.tables rfl rfl
  queue id info h := ⟨h.back.trans (.kept (.modifyTask _ id _ (fun _ _ _ ph => ph))),h.other⟩
  fatal pid proc status members h :=
    ⟨h.back.trans (.kept (ScheduleRows.group_exit _ pid proc status members).waits),fun eq => by cases eq⟩
  reap {k} pid parent total h :=
    ⟨h.back.trans ⟨fun {e w} found => (RetryRows.reap k ⟨0⟩ pid).waits pid1 e w (by decide) found⟩,h.other⟩
  grow {k id a n m} _ h := by unfold StackGrowth.grow; split <;> exact h.tables rfl rfl

private instance (origin : KernelData) : FileIO.RegularEdits (OffParent origin) where
  tables h tasks _ cur _ := h.tables tasks cur
  sync {k} file h := (h.tables (Handlers.syncFile k file).tasks (Handlers.syncFile k file).current)

theorem io {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    WaitBack s.external r.kernel := by
  have cur := (pendingSyscall_lookup call).1
  have start : OffParent s.external s.external :=
    ⟨.refl _,fun eq => child (Option.some.inj (cur.symm.trans eq))⟩
  exact (FileIO.dispatch mi start call member ran).back

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
