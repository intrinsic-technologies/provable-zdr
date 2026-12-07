import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySignals
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerIoctl
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame

/-- A native handler preserves init's disposition. When another task called it,
the handler preserves init's exact phase as well. -/
structure Rows (base k : KernelData) : Prop where
  phase : base.current ≠ some pid1 → (k.task? pid1).map Task.phase = (base.task? pid1).map Task.phase
  disposition : DefaultChildSignal base → DefaultChildSignal k

theorem Rows.refl (k : KernelData) : Rows k k := ⟨fun _ => rfl,id⟩
theorem Rows.tables {b k u : KernelData} (old : Rows b k) (tasks : u.tasks = k.tasks := by rfl)
    (groups : u.processes = k.processes := by rfl) : Rows b u :=
  ⟨fun off => by simpa only [KernelData.task?,tasks] using old.phase off,
    fun src => (old.disposition src).of_processes groups⟩

theorem Rows.set_caller {k : KernelData} {tid} (cur : k.current = some tid) (t : Task) :
    Rows k (k.setTask tid t) := by
  refine ⟨fun off => ?_,id⟩
  rw [task?_setTask,ite_eq_right (fun same => off (cur.trans (congrArg some same)))]

theorem Rows.modify_phase {base : KernelData} (f : Task → Task) (kept : ∀ t, (f t).phase = t.phase) :
    Files.WriteActions.KernelKeeps (Rows base) (modifyCurrentTask f) := by
  intro c last val h ran
  obtain ⟨tid, t, _, found, kernel⟩ := run_modifyCurrentTask ran
  rw [kernel]; refine ⟨fun off => ?_,h.disposition⟩
  rw [← h.phase off, task?_setTask]
  split
  · rename_i eq; subst tid; simp only [found,Option.map_some,kept]
  · rfl

theorem Rows.memory {b k u} (h : Rows b k) (m : Procs.MemoryFrame k u) : Rows b u := by
  cases m; exact h.tables

theorem Rows.grow {b k} (h : Rows b k) (id a n p kind) :
    Rows b (StackGrowth.grow k id a n p kind) := by
  unfold StackGrowth.grow; split <;> exact h.tables

theorem Rows.growing {b : KernelData} {α : Type} {op : SysM α}
    (act : Files.WriteActions.KernelKeeps (Rows b) op) :
    Files.WriteActions.KernelKeeps (Rows b) (growingStacks op) := by
  intro c last value old ran
  apply KernelFrame.stack_retries (Q := fun _ k => Rows b k) _ ran
  intro start last value grows step
  exact act (grows.induct_state old (by intro k id a n reg _ h; exact h.grow ..)) step

theorem Rows.dispatch {k : KernelData} {nr raw a cpu r handler}
    (entry : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers := a,cpu := cpu} = .ok (out,last) →
      Rows k last.kernel) (ran : Syscalls.execute k nr raw a cpu = .ok r) : Rows k r.kernel :=
  (Walk.dispatch_rel (post := fun _ => True) entry (fun run => ⟨body run,trivial⟩)
    (fun old quiet => old.tables quiet.tasks quiet.processes) ran).1

theorem Rows.returning {k : KernelData} {nr raw a cpu r} {f : RawArguments → SysM (BitVec 64)}
    (entry : catalog.lookup nr = some (Handler.returning f))
    (body : Files.WriteActions.KernelKeeps (Rows k) (f raw))
    (ran : Syscalls.execute k nr raw a cpu = .ok r) : Rows k r.kernel := by
  apply Rows.dispatch entry _ ran
  intro last out act
  obtain ⟨_,exec,_⟩ := Walk.returning_run act
  exact body (.refl _) exec

theorem admin {s : KernelState} {tid a r} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,8,34,117,119,158,218])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n
  · have eq := Files.open_dispatch_process_tables ((show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n) ▸ ran)
    exact (Rows.refl _).tables eq.1 eq.2.2.2.1
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    apply Rows.returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl _ ran
    apply Procs.Seek.body_preserves
    intro k id f old got offset; exact old.tables
  · rw [(pause_kernel call ((show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n) ▸ ran)).1]
    exact Rows.set_caller call.selected _
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := Setresid.execute .user) rfl
      (Procs.setresid_preserves .user raw (fun f => Rows.modify_phase (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := Setresid.execute .group) rfl
      (Procs.setresid_preserves .group raw (fun f => Rows.modify_phase (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · obtain ⟨_,rfl | rfl⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · exact .refl _
    · exact Rows.set_caller call.selected _
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves raw.arg1 (Rows.modify_phase (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler
