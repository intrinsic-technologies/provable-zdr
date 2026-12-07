import ProvableZdr.Gate.Proof.Sub.KfFields.LimitParentCalls
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitPeerExec
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitPeerCall
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitExitGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Contracts.Launch.ExecHistory

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- Limit effects of a child's ordinary handlers. Only its prlimit and installing exec can change
a surviving group's limits, and both act on the child's group. -/
theorem child_raw {s : KernelState} {tid answers r} (pid : ProcessId) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (different : Engine.syscallNumber call.entry.context = 302 → pid ≠ tid.toProcessId)
    (execSafe : Engine.syscallNumber call.entry.context = 59 → ∀ ip sp, r.outcome = .executes ip sp → pid ≠ tid.toProcessId) :
    Back pid s.external r.kernel := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,8,9,10,11,12,16,33,34,41,117,119,158,218,293,318] ∨
      n ∈ [0,1,19,20] ∨ n = 228 ∨ n = 302 ∨ n = 59 ∨ n = 231 := by decide
  rcases census _ (mi.childCalls.pending_number off call) with other | io | clock_ | limit | exec | stop
  · exact .tables (ordinary_groups mi call other ran)
  · exact transfer pid mi call io ran
  · exact clock pid ((BitVec.eq_of_toNat_eq (y := 228#64) clock_) ▸ ran)
  · exact peer_prlimit pid mi call (different (BitVec.eq_of_toNat_eq limit)) (BitVec.eq_of_toNat_eq limit) ran
  · exact peer_execve pid mi call off (execSafe (BitVec.eq_of_toNat_eq exec)) (BitVec.eq_of_toNat_eq exec) ran
  · exact exit_group pid mi call (BitVec.eq_of_toNat_eq stop) ran

theorem exit_reply {s u : KernelState} {answers es tid t work r} (pid : ProcessId)
    (mi : MachineInv s) (current : s.external.current = some tid) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Back pid s.external u.external := by
  obtain ⟨child,facts⟩ := mi.procs
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨out,mid,next,⟨v,growth,stores⟩,_,eq⟩ := CleanupStores.cleanup_result facts.waits current found stage ran
    rw [completed_exit out done_,eq]
    have later : mid.processes = v.processes := by cases Procs.MemoryFrame.of_stores stores; rfl
    exact .tables (later.trans growth.quiet.processes)
  | release =>
    obtain ⟨out,v,base,events,growth,rfl,_,fields,_⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
    rw [completed_exit out done_]
    exact .tables (fields.groups.trans growth.quiet.processes)
  | notify =>
    obtain ⟨out,v,status,reported,growth,_,shape⟩ := exit_notify_result mi current found phase stage ran
    let retired := VM.retireExitTask v tid t.process
    let marked := retired.modifyProcess tid.toProcessId fun p =>
      {p with groupExit := some status, leaderExitStatus := some reported}
    have keep : Back pid s.external marked := ((Back.tables growth.quiet.processes).trans
      (Back.retired v tid t.process)).trans (.stored (.modifyGroup retired tid.toProcessId _ (fun _ => rfl)))
    rw [completed_exit out done_]
    rcases shape with eq | eq <;> rw [eq]
    · exact keep
    · exact keep.trans (.reaped _ _)

theorem init_reply {h s w u answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Back .namespaceInit s.external u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    apply Back.trans _ (.stored stored)
    by_cases root : tid = pid1
    · subst tid; exact parent_init inv mi call ran
    · have diff : ProcessId.namespaceInit ≠ tid.toProcessId := fun eq => root (congrArg ProcessId.leaderTid eq.symm)
      exact child_raw .namespaceInit mi call root ran (fun _ => diff) (fun _ _ _ _ => diff)
  | @start _ _ _ _ _ _ _ _ _ _ _ _ _ _ groups stored _ _ =>
    exact (Back.tables groups).trans (.stored stored)
  | @exit _ _ _ _ cur row phase ran done_ _ _ _ _ _ _ _ =>
    exact exit_reply _ mi cur row phase ran done_

/-- PID 1 keeps the inherited boot limit map throughout the archived execution. -/
theorem init_at {h s w b} (inv : Invariant installed h s w) (origin : Extra.EngineReplay.Origin h s b)
    (archive : ∀ e ∈ h, MachineInv e.before) :
    ∀ p, s.external.process? .namespaceInit = some p → p.limits = b.limits := by
  apply init_limits inv.reached origin archive
  intro e mem a tag
  obtain ⟨n,atN⟩ := List.getElem?_of_mem mem
  obtain ⟨_,prior⟩ := inv.prefix n e atN
  exact init_reply prior (archive e mem) (tag ▸ reached_edge_step inv.reached mem)

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
