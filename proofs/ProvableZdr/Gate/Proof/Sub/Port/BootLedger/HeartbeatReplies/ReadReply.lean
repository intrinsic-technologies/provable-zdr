import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadFrame
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteReply
import ProvableZdr.Gate.Contracts.Wire.ReadReturnMemory

/-! # Boot ledger: the reply to PID 1's pending heartbeat `read`

`read_reply`: on a connected socket descriptor the reply either returns `v` (with `v` bytes
readable at the buffer when `v > 0`) or blocks PID 1; it emits nothing and keeps PID 1's
descriptors, the socket peers, the NSM log and every other task. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Wire

/-- The two ways the reply to PID 1's heartbeat read ends. -/
inductive ReadReplied (s u : KernelState) (es : List Event) (entry : SyscallEntry) (task : Task)
    (buf len : Nat) : Prop where
  | returned (v : BitVec 64) (bound : v.toInt.toNat ≤ len) (events : es = [])
      (found : u.external.task? pid1 = some {task with phase := .user})
      (current : u.external.current = some pid1)
      (context : Machine.ThreadContext.capture u = entry.complete v) (kept : Kept s u)
      (bytes : 0 < v.toInt → ∃ bs, memory u pid1 buf v.toInt.toNat = some bs ∧ bs.size = v.toInt.toNat)
  | blocked (t' : Task) (w : Wait) (events : es = []) (found : u.external.task? pid1 = some t')
      (phase : t'.phase = .blocked entry w) (kept : Kept s u)

theorem read_reply {s u es answers} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 0)
    (conn : ConnectedReadFd s.external
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ReadReplied s u es call.entry call.task (Engine.syscallArguments call.entry.context).arg2.toNat
      (Engine.syscallArguments call.entry.context).arg3.toNat := by
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨r, ran, done⟩ := K2c.reply_run mi call cur pend step
  rw [nr] at ran
  have noKvm : LinuxUserProofs.VM.NoKvm s.external := ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
  obtain ⟨silent, bnd, effect, back⟩ := read_dispatch_checked conn ran
  have fr := read_frame conn noKvm ran
  have fdsOf (t' : Task) (found' : u.external.task? pid1 = some t')
      (fileTable : t'.fileTable = call.task.fileTable)
      (ft : u.external.fileTables = r.kernel.fileTables) (ofs : u.external.openFiles = r.kernel.openFiles) :
      ∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n := by
    intro n
    unfold descriptorFile?
    rw [found', row]
    simp only [Option.bind_eq_bind, Option.bind_some, fileTable]
    rw [show u.external.fileTable? = s.external.fileTable? by
      funext x; simp [KernelData.fileTable?, ft, fr.tables]]
    rw [show u.external.openFiles = s.external.openFiles by rw [ofs, fr.files]]
  cases how : r.outcome with
  | returns v =>
    rw [how] at effect
    obtain ⟨tasks⟩ := effect
    have rowR : r.kernel.task? pid1 = some call.task := by
      simpa only [KernelData.task?, tasks] using row
    have quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false := fun t got =>
      mi.pid1.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using got)
    have bytes : 0 < v.toInt → ∃ bs, memory u pid1 (Engine.syscallArguments call.entry.context).arg2.toNat
        v.toInt.toNat = some bs ∧ bs.size = v.toInt.toNat := by
      intro positive
      obtain ⟨_, range, pages⟩ := back noKvm v how positive
      have source : s.external.currentTask? = some call.task := by
        rw [KernelData.currentTask?, cur, Option.bind_some, row]
      change (Engine.syscallArguments call.entry.context).arg2.toNat +
        (Engine.syscallArguments call.entry.context).arg3.toNat ≤ _ at range
      obtain ⟨v', hv', within⟩ := (read_dispatch_checked conn ran).2.1.resolve_left (by rw [how]; nofun)
      rw [how] at hv'
      cases hv'
      exact completed_read_memory how rowR (quiet _ rowR) done positive (by omega) (pages call.task source)
    obtain ⟨parent, saved, rfl, events⟩ := K2c.quiet_return how quiet
      (fun t got => (mi.pid1.settled t (by simpa only [KernelData.task?, tasks] using got)).notify)
      done
    obtain ⟨_, prow, pphase⟩ := pendingSyscall_lookup parent
    have ptask : parent.task = call.task := Option.some.inj (prow.symm.trans rowR)
    have pentry : parent.entry = call.entry := by
      have e : Task.Phase.syscall parent.entry = .syscall call.entry :=
        pphase.symm.trans ((congrArg Task.phase ptask).trans phase)
      injection e
    have foundU : (Engine.resumeSyscall {s with external := r.kernel} parent
        (parent.entry.complete v)).external.task? pid1 = some {call.task with phase := .user} := by
      simp [Engine.resumeSyscall, task?_setTask, ptask]
    have bound : v.toInt.toNat ≤ (Engine.syscallArguments call.entry.context).arg3.toNat := by
      obtain ⟨v', hv', within⟩ := bnd.resolve_left (by rw [how]; nofun)
      rw [how] at hv'
      cases hv'
      exact within
    refine .returned v bound (events.trans silent) foundU ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ bytes
    · show r.kernel.current = _
      rw [fr.current]; exact cur
    · rw [pentry]; exact K2c.capture_installUser (call.entry.complete v) {s with external := r.kernel}
    · intro t ne
      change (r.kernel.setTask pid1 _).task? t = _
      rw [task?_setTask, if_neg (Ne.symm ne)]
      simp only [KernelData.task?, tasks]
    · exact fr.nsm
    · exact fdsOf _ foundU rfl rfl rfl
    · exact fr.peers
  | blocked =>
    rw [how] at effect
    cases effect with
    | @blocked tid t en wait selected found tphase allowed tasks =>
      have same := Option.some.inj (selected.symm.trans cur)
      subst tid
      cases Option.some.inj (found.symm.trans row)
      cases Task.Phase.syscall.inj (tphase.symm.trans phase)
      obtain ⟨events, eq⟩ := blocked_complete how done
      have rowB : r.kernel.task? pid1 = some {call.task with phase := .blocked call.entry wait} := by
        simp only [KernelData.task?, tasks, KernelData.setTask, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert_self]
      have otherR : ∀ t, t ≠ pid1 → r.kernel.task? t = s.external.task? t := by
        intro t ne
        simp only [KernelData.task?, tasks]
        change (s.external.setTask pid1 _).task? t = _
        rw [task?_setTask, if_neg (Ne.symm ne)]
        rfl
      rcases eq with eq | eq
      · have rowU : u.external.task? pid1 = some {call.task with phase := .blocked call.entry wait} := by
          rw [eq]; exact rowB
        refine .blocked _ wait (events.trans silent) rowU rfl ⟨fun t ne => ?_, ?_, ?_, ?_⟩
        · rw [eq]; exact otherR t ne
        · rw [eq]; exact fr.nsm
        · exact fdsOf _ rowU rfl (by rw [eq]) (by rw [eq])
        · rw [eq]; exact fr.peers
      · have rowU : u.external.task? pid1 =
            some (Rseq.scheduleRefresh {call.task with phase := .blocked call.entry wait}) := by
          rw [eq]
          change (Rseq.scheduleRefreshFor r.kernel pid1).task? pid1 = _
          rw [Rseq.scheduleRefreshFor, task?_modifyTask, if_pos rfl, rowB]; rfl
        refine .blocked _ wait (events.trans silent) rowU rfl ⟨fun t ne => ?_, ?_, ?_, ?_⟩
        · rw [eq]
          change (Rseq.scheduleRefreshFor r.kernel pid1).task? t = _
          rw [Rseq.scheduleRefreshFor, task?_modifyTask, if_neg (Ne.symm ne)]
          exact otherR t ne
        · rw [eq]; exact fr.nsm
        · exact fdsOf _ rowU rfl (by rw [eq]; rfl) (by rw [eq]; rfl)
        · rw [eq]; exact fr.peers
  | _ => rw [how] at effect; cases effect

end ProvableZdr.Gate.Proof.Boot.K2d
