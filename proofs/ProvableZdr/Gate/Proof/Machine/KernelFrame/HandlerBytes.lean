import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessSeek

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private structure View (k u : KernelData) : Prop where
  task : (u.task? pid1).map Task.space = (k.task? pid1).map Task.space
  spaces : u.spaces = k.spaces
  backing : u.backing = k.backing
  free : VM.NoKvm u

private theorem View.setTask {k v id t} (h : View k v) (found : v.task? id = some t)
    (next : Task) (sid : next.space = t.space) : View k (v.setTask id next) := by
  refine ⟨?_, h.spaces, h.backing, ⟨h.free.files, h.free.vms⟩⟩
  rw [← h.task, task?_setTask]
  split
  · rename_i eq
    subst id
    simp only [found, Option.map_some, sid]
  · rfl

private theorem View.changingTask {k} (f : Task → Task) (sid : ∀ t, (f t).space = t.space) :
    Files.WriteActions.KernelKeeps (View k) (modifyCurrentTask f) := by
  intro c last val old ran
  obtain ⟨tid, t, _, found, kernel⟩ := run_modifyCurrentTask ran
  rw [kernel]
  exact old.setTask found (f t) (sid t)

private theorem task_handler_tables {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [8,34,117,119,158,218])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : View s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have old : View s.external s.external := ⟨rfl, rfl, rfl, mi.pid1.noKvm⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.returning_noKvm old (fun v => v.free) (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl _ ran
    apply Procs.Seek.body_preserves
    intro v id file h found offset
    exact ⟨h.task, h.spaces, h.backing, VM.noKvm_setOpenFileOffset h.free id file offset (h.free.files id file found)⟩
  · have num : Engine.syscallNumber call.entry.context = 34 := BitVec.eq_of_toNat_eq n
    rw [(pause_kernel call (num ▸ ran)).1]
    exact old.setTask (pendingSyscall_lookup call).2.1 _ rfl
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun v => v.free) (f := Setresid.execute .user) rfl
      (Procs.setresid_preserves .user raw (fun f => View.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun v => v.free) (f := Setresid.execute .group) rfl
      (Procs.setresid_preserves .group raw (fun f => View.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · exact old
    · exact old.setTask (pendingSyscall_lookup call).2.1 _ rfl
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun v => v.free) (f := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves raw.arg1 (View.changingTask (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran

/-- The selected task's lseek, pause, identity setters, FS register setup and
clear-child-TID setter preserve all PID-1 reads throughout the actual syscall handler. -/
theorem task_handler_gateByte {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [8,34,117,119,158,218])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (a : Nat) :
    Control.gateByte {s with external := r.kernel} a = Control.gateByte s a := by
  let frame := task_handler_tables mi call member ran
  exact gateByte_of_view frame.task frame.spaces frame.backing a

private theorem descriptor_handler_tables {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : View s.external r.kernel := by
  have old : View s.external s.external := ⟨rfl,rfl,rfl,mi.pid1.noKvm⟩
  have release {k u : KernelData} {f es} (release : k.releaseOpenFileCheckedE f = .ok (u,es))
      (source : View s.external k) (sockets : OnlyVsockSockets k) : View s.external u := by
    have v := release_checked_storage source.free sockets release
    exact ⟨(by simpa only [KernelData.task?, v.tasks] using source.task), v.spaces.trans source.spaces,
      v.backing.trans source.backing, v.free⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : View s.external _ => v.free)
      (handler := Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    rcases Files.close_run_selected _ inner with eq | ⟨caller, f, es, _, closed⟩
    · exact eq ▸ old
    · exact release closed ⟨rfl,rfl,rfl,⟨old.free.files, old.free.vms⟩⟩ mi.sockets
  · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : View s.external _ => v.free)
      (handler := Handler.returning fun raw => Syscalls.Files.Dup2.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    rcases Installs.dup2_run _ inner with eq | ⟨_, caller, d, _, _, _, placed | ⟨f, es, closed⟩⟩
    · exact eq ▸ old
    · rw [placed]
      exact ⟨rfl,rfl,rfl,⟨old.free.files,old.free.vms⟩⟩
    · exact release closed ⟨rfl,rfl,rfl,⟨old.free.files,old.free.vms⟩⟩ mi.sockets

/-- A close or dup2 can release the previous descriptor target. The release and
driver sweep preserve the underlying bytes at every PID-1 virtual address. -/
theorem descriptor_handler_gateByte {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (a : Nat) :
    Control.gateByte {s with external := r.kernel} a = Control.gateByte s a := by
  let frame := descriptor_handler_tables mi call member ran
  exact gateByte_of_view frame.task frame.spaces frame.backing a

/-- File descriptor, offset and task setters preserve both storage tables. -/
theorem admin_handler_storage {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,33,34,117,119,158,218])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.spaces = s.external.spaces ∧ r.kernel.backing = s.external.backing := by
  by_cases fd : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33]
  · let frame := descriptor_handler_tables mi call fd ran
    exact ⟨frame.spaces, frame.backing⟩
  · have rows := (show ∀ n ∈ [3,8,33,34,117,119,158,218], n ∉ [3,33] → n ∈ [8,34,117,119,158,218] by decide) _ member fd
    let frame := task_handler_tables mi call rows ran
    exact ⟨frame.spaces, frame.backing⟩

end ProvableZdr.Gate.Proof.KernelFrame
