import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOrdinary
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage
import ProvableZdr.Gate.Proof.Machine.ProcessArch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem fork {s : KernelState} {tid answers r} (prior : Holds s.external) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  cases (fork_image_result mi call nr ran).2 with
  | refused same _ => exact same ▸ prior
  | @made n t proc sp tab child group found _ table made _ _ _ =>
    have peer : (⟨n⟩ : Tid) ≠ pid1 := by
      intro h
      have e := congrArg Tid.val h
      have fresh := made.fresh
      change n = 1 at e
      omega
    have apart : child.fileTable ≠ t.fileTable := by
      intro h
      have lt := Forks.table_below _ _ _ table
      have gt := made.table
      rw [h] at gt
      omega
    -- PID 1 called: its row is settled (`forkSettled` keeps its descriptor table).
    have cur : s.external.current = some pid1 := (fork_image_result mi call nr ran).1 ▸ call.selected
    have now : r.kernel.task? pid1 = some (forkSettled t) := by
      simp [made.task?_eq cur,peer,found]
    have tb : r.kernel.fileTable? t.fileTable = some tab := by
      simpa only [KernelData.fileTable?,made.tables,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
        ite_eq_right (fun h => apart (Std.LawfulEqCmp.eq_of_compare h))] using table
    apply of_slots prior (fun _ f _ hit tag => ⟨f,made.files ▸ hit,tag⟩)
    intro fd id old
    simpa only [slot,found,now,forkSettled,table,tb,Option.bind_eq_bind,Option.bind_some] using old

theorem arch {s : KernelState} {tid answers r} (prior : Holds s.external) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  obtain ⟨off,rfl | rfl⟩ := Procs.arch_result mi call nr ran
  · exact prior
  · intro id file sid hit tag
    obtain ⟨fd,h⟩ := prior id file sid hit tag
    refine ⟨fd,?_⟩
    change slot (s.external.setTask tid _) fd = some id
    unfold slot
    rw [task?_setTask,ite_eq_right off]
    exact h

theorem dup {s : KernelState} {tid answers r} (prior : Holds s.external) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 33)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed
    exact absurd listed (by decide)
  rw [nr] at ran
  obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl ran
  apply quiet (k := last.kernel) _ (eq ▸ Resume.Quiets.driver space sweep)
  rcases Installs.dup2_run (.decode raw) body with same | ⟨table,caller,d,_,actor,_,action⟩
  · exact same ▸ prior
  have atCaller : s.external.task? tid = some caller := by
    simpa only [KernelData.currentTask?,cur,Option.bind_some] using actor
  let changed := s.external.modifyFileTable caller.fileTable
    (·.insert (raw.arg2.setWidth 32).toNat ⟨d.entry.openFileId,false⟩)
  have changedHolds : Holds changed :=
    of_slots prior (fun _ f _ was tag => ⟨f,was,tag⟩)
      (slot_forth (ForkHistory.Pid1FdsEq.modifyFileTable_other
        (fun t init => (mi.childFds.own tid caller t child atCaller init).symm) _))
  rcases action with same | ⟨f,es,release⟩
  · exact same ▸ changedHolds
  · have free : VM.NoKvm changed := ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    have net : OnlyVsockSockets changed := mi.sockets
    exact of_slots changedHolds (socketBack_of_files (Quiet.releaseChecked net release).files)
      (slot_forth (ForkHistory.Pid1FdsEq.releaseOpenFileChecked free net release).1)

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
