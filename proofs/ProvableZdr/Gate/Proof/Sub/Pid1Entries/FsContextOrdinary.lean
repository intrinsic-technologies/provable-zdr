import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRows
import ProvableZdr.Gate.Proof.Files.DupDispatch
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Files.NanosleepReturn

/-! The ordinary pending syscall rows keep the filesystem-context table. The
wait may reap a process, and the measured kill may wake its child and commit
a group exit. These edits affect task and process rows. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs
open Files.WriteActions (KernelKeeps)

private def Same (base k : KernelData) : Prop := k.fsContexts = base.fsContexts

/-- The driver sweep on a returning catalog handler keeps filesystem contexts. -/
theorem dispatch_table {k : KernelData} {nr raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      last.kernel.fsContexts = k.fsContexts)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    result.kernel.fsContexts = k.fsContexts := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, actual, rest⟩ := run_bind_ok whole
  have keep := body actual
  dsimp only at rest
  split at rest
  · obtain ⟨_, c, got, tail⟩ := run_bind_ok rest
    obtain ⟨rfl, _⟩ := run_getCurrentTask got
    obtain ⟨_, _, sweep, finish⟩ := run_bind_ok tail
    obtain ⟨_, same⟩ := Prod.mk.inj (Except.ok.inj finish)
    subst last
    exact (Files.driver_fs_contexts sweep).trans keep
  · obtain ⟨_, same⟩ := Prod.mk.inj (Except.ok.inj rest)
    subst last
    exact keep

private theorem returning {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps (Same k) (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Same k r.kernel := by
  obtain ⟨_, _, _, _, inner, _, sweep, eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact (Files.driver_fs_contexts sweep).trans (body (show Same k k from rfl) inner)

private theorem memory {k a b} (old : Same k a) (frame : MemoryFrame a b) : Same k b := by
  cases frame
  exact old

private theorem growing {k} {α : Type} {op : SysM α} (body : KernelKeeps (Same k) op) :
    KernelKeeps (Same k) (growingStacks op) := by
  intro ctx last value held ran
  refine Installs.retry_fields (P := Same k) (Q := Same k) ?_ body held ran
  intro a id start count perms kind old
  unfold StackGrowth.grow
  split <;> exact old

private theorem task {k} (f : Task → Task) : KernelKeeps (Same k) (modifyCurrentTask f) := by
  intro c last v old ran
  obtain ⟨_, _, _, _, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact old

private theorem block_table {k} (reason) : KernelKeeps (Same k) (Syscalls.block reason) := by
  intro c last v old ran
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact old

private theorem wait {k} (raw : RawArguments) : KernelKeeps (Same k) (Wait4.execute raw) := by
  have scan (target status usage nohang) : KernelKeeps (Same k)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
    intro ctx last out old ran
    cases WaitCall.scan ran with
    | unchanged _ eq => exact eq ▸ old
    | parked parked => exact block_table _ old parked
    | reaped _ _ _ _ _ _ _ _ _ copy =>
      apply memory _ copy
      exact old
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact scan ..
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.stop
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem kill {k u group tid} (changed : Contracts.Sink.ChildKillEffect k group tid u) :
    Same k u := by
  have wake : Same k (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    repeat first | rfl | split
  cases changed <;> first | exact wake | rfl

/-- The actual handler and its driver sweep preserve every allocated filesystem context. -/
theorem ordinary_table {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ otherRows)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.fsContexts = s.external.fsContexts := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [otherRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · exact (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).2.2.1
  · exact (Files.close_dispatch_tables src.machine.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.2.1
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := Same s.external) (fun old _ _ => old) _) ran
  · exact (Files.dup2_dispatch src.machine.sockets ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)).1.contexts
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    rfl
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact returning (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at (Same s.external) (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ _ h _ => h) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatch_table (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
      (fun body => growing (wait _) (show Same s.external s.external from rfl) body) ran
  · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq n
    have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro other
      have allowed := src.machine.childCalls.pending_number other call
      rw [nr] at allowed
      exact absurd allowed (by decide)
    subst tid
    apply dispatch_table (handler := Kill.execute) rfl _ (nr ▸ ran)
    intro last out body
    obtain ⟨_, _, effect⟩ := KillCall.handlerEffect inv call nr body
    exact kill effect
  · rw [BitVec.eq_of_toNat_eq (y := 117#64) n] at ran
    exact returning (f := Setresid.execute .user) rfl
      (setresid_preserves _ _ (fun f => task (fun t => {t with credentials := f t}))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 119#64) n] at ran
    exact returning (f := Setresid.execute .group) rfl
      (setresid_preserves _ _ (fun f => task (fun t => {t with credentials := f t}))) ran
  · obtain ⟨_, rfl | rfl⟩ := arch_result src.machine call (BitVec.eq_of_toNat_eq n) ran <;> rfl
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (task (fun t => {t with clearChildTid := raw.arg1}))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact returning (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock_body_preserves _ memory (fun _ _ old _ _ => old) (fun _ => task _))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact dispatch_table (handler := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl
      (fun body => growing (Files.NanosleepReturn.body_preserves _ block_table (task _) (fun old _ => old))
        (show Same s.external s.external from rfl) body) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact returning (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (growing (pipe_body_preserves (S := Same s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => memory h (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h)
        (fun _ _ _ _ h body => by cases body; exact h))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran

theorem ordinary_rawRows (q : FsContext → Prop) : RawRows q otherRows := by
  intro h s w tid answers r call inv src _ member ran old
  exact of_table_eq (ordinary_table call inv src member ran) old

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
