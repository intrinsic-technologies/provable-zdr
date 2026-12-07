import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedPages
import ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParkedOpen
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParkedExec
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParkedTransfers

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.ParkedPid1 KernelFrame

/-- The candidate change isolated by the parked-reply split: a non-yielding
exit-group call followed by a change to the parent's space. -/
def ReplyMemoryChange (k u : KernelData) (answers : List Syscalls.Answer) : Prop :=
  u.space? ⟨0⟩ ≠ k.space? ⟨0⟩ ∧ ∃ (tid : Tid) (call : KernelData.PendingSyscall k tid) (r : Syscalls.Result),
    tid ≠ pid1 ∧ k.pendingSyscall? tid = some call ∧
    Syscalls.execute k (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r ∧
    Engine.syscallNumber call.entry.context = 231 ∧ answers ≠ [.yield]

/-- The pending syscall determines the accepted reply. A peer exit-group
handler and its completion both retain space zero. -/
theorem no_reply_memory_change {s u : KernelState} {ans es} (mi : MachineInv s) (pk : PrefixData s.external)
    (step : Engine.step P s (.reply ans) = .next u es) : ¬ ReplyMemoryChange s.external u.external ans := by
  rintro ⟨changed, tid, call, r, off, pending, ran, number, _⟩
  obtain ⟨cur, row, phase⟩ := pendingSyscall_lookup call
  cases reply mi step with
  | @syscall actual other result selected executed done_ =>
    have same := (pendingSyscall_lookup other).1
    cases Option.some.inj (same.symm.trans cur)
    cases Option.some.inj (selected.symm.trans pending)
    cases Except.ok.inj (executed.symm.trans ran)
    have completed := handler_storage_all mi call pending ran done_
    exact changed ((ParentGuardMemory.of_tables completed.spaces completed.backing).space.trans
      (Sub.PhaseWindows.ChildExitRead.exitGroup_parent mi pk call off number ran).2)
  | exit _ selected found exiting =>
    cases Option.some.inj (selected.symm.trans cur)
    cases Option.some.inj (found.symm.trans row)
    cases phase.symm.trans exiting
  | start selected found starting =>
    cases Option.some.inj (selected.symm.trans cur)
    cases Option.some.inj (found.symm.trans row)
    cases phase.symm.trans starting

private theorem pages_of_reads {h s u} (src : SourceFacts h s)
    (space : u.space? ⟨0⟩ = s.external.space? ⟨0⟩)
    (reads : ParentReads s.external u) : ParentGuardMemory s.external u := by
  refine ⟨space, ?_⟩
  intro sp vm a m pb mapped back
  have pk := src.extra.prefixData src.machine
  have kind := ParentBssValid.mapping_noFile (pk.bssValid.noFileRegions sp vm) mapped
  have atParent : (s.external.space? ⟨0⟩).bind (·.mappingAt? a) = some m := by rw [vm]; exact mapped
  exact (reads.page src.machine.peerPages.2 a m pb atParent kind back
    (src.extra.parentIsolation sp vm a m pb mapped back)).2.2 _ (Nat.mod_lt _ (by decide))

/-- Every accepted reply while the parent is parked keeps its address space
and the physical bytes backing every parent mapping. -/
private theorem reply_memory_of_peer {h s w u es ans} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (peer : ∀ tid, KernelData.PendingSyscall s.external tid → tid ≠ pid1)
    (step : Engine.step P s (.reply ans) = .next u es)
    : ParentGuardMemory s.external u.external := by
  classical
  have mi := src.machine
  have pk := src.extra.prefixData mi
  cases reply mi step with
  | @syscall tid call r pending ran finished =>
    have child := peer tid call
    let n := (Engine.syscallNumber call.entry.context).toNat
    have tail := handler_storage_all mi call pending ran finished
    have complete := ParentGuardMemory.of_tables tail.spaces tail.backing
    by_cases withReads : n ∈ [0,1,19,20,59,231]
    · have same : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
        apply complete.space.trans
        by_cases io : n ∈ [0,1,19,20]
        · exact parked_transfer_space inv src call child io ran
        by_cases exec : n = 59
        · exact parked_exec_space inv src call child pending (BitVec.eq_of_toNat_eq exec) ran
        have exit : n = 231 := (show ∀ a ∈ [0,1,19,20,59,231], a ∉ [0,1,19,20] → a ≠ 59 → a = 231 by decide) n withReads io exec
        exact (Sub.PhaseWindows.ChildExitRead.exitGroup_parent mi pk call child (BitVec.eq_of_toNat_eq exit) ran).2
      apply ParentGuardMemory.trans (pages_of_reads src (complete.space.symm.trans same) ?_) complete
      by_cases io : n ∈ [0,1,19,20]
      · exact Sub.PhaseWindows.ChildReadsIO.io_reads mi pk call child io ran
      by_cases exec : n = 59
      · exact ((privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
          ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead.dispatch) mi pk call child (BitVec.eq_of_toNat_eq exec) ran).reads
      have exit : n = 231 := (show ∀ a ∈ [0,1,19,20,59,231], a ∉ [0,1,19,20] → a ≠ 59 → a = 231 by decide) n withReads io exec
      exact (Sub.PhaseWindows.ChildExitRead.exitGroup_kept mi pk call child (BitVec.eq_of_toNat_eq exit) ran).reads
    apply ParentGuardMemory.trans _ complete
    by_cases admin : n ∈ [3,8,33,34,117,119,158,218]
    · obtain ⟨spaces, backing⟩ := admin_handler_storage mi call admin ran
      exact .of_tables spaces backing
    have allocated {k : KernelData} (space : k.space? ⟨0⟩ = s.external.space? ⟨0⟩)
        (bytes : ∀ p, p < s.external.backing.nextPage → ∀ off < BackingStore.pageSize,
          k.backing.read p off = s.external.backing.read p off) : ParentGuardMemory s.external k :=
      ⟨space, fun _ vm _ _ _ mapped back =>
        bytes _ (parent_page_below_cursor inv vm mapped back) _ (Nat.mod_lt _ (by decide))⟩
    by_cases mapping : n ∈ [10,11,12]
    · obtain ⟨space, bytes⟩ := peer_mapping_storage mi call child mapping ran
      exact allocated space bytes
    have covered := (show ∀ a ∈ childGateNumbers ++ Llama2c.allowedNumbers, a ∉ [0,1,19,20,59,231] →
      a ∉ [3,8,33,34,117,119,158,218] → a ∉ [10,11,12] → a ∈ [2,9,16,302] by decide) n
      (mi.childCalls.pending_number child call) withReads admin mapping
    simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
    rcases covered with opening | mmap | ioctl | limit
    · have frame := parked_open_storage mi call child (BitVec.eq_of_toNat_eq opening) ran
      exact allocated frame.parent frame.bytes
    · have frame := Sub.PhaseWindows.ChildMmapRead.MapCall.keep mi pk call child (BitVec.eq_of_toNat_eq mmap) ran
      exact allocated frame.parent frame.bytes
    · rw [peer_ioctl_kernel mi call child (BitVec.eq_of_toNat_eq ioctl) ran]
      exact .of_tables rfl rfl
    · obtain ⟨spaces, backing⟩ := parked_limit_storage inv src call child (BitVec.eq_of_toNat_eq limit) ran
      exact .of_tables spaces backing
  | @exit tid task work r current found phase ran finished =>
    by_cases cleanup : work.stage = .cleanup
    · obtain ⟨_, _, _, _, body⟩ := Extra.KernelStop.cleanup_outcome (answers := ans)
        inv src.extra.stop mi current found phase cleanup
      simp only [Syscalls.runOutcome, body] at ran
      cases ans <;> cases ran
      rw [completed_exit rfl finished]
      exact .of_tables rfl rfl
    · obtain ⟨_, space, bytes⟩ := exit_final_storage inv mi pk current found phase cleanup ran finished
      exact ⟨space, fun _ vm a _ pb mapped back => bytes pb (ReferencedPage.of_mapping (space.trans vm) mapped back)
        (a % BackingStore.pageSize) (Nat.mod_lt _ (by decide))⟩
  | start _ found phase => exact (pk.noStarting _ _ _ _ found phase).elim

/-- A reply with PID 1 off the CPU preserves all of its mapped memory. -/
theorem peer_reply_memory {h s w u es ans} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.reply ans) = .next u es) :
    ParentGuardMemory s.external u.external :=
  reply_memory_of_peer inv src (fun _ call eq => off (eq ▸ (pendingSyscall_lookup call).1)) step

theorem parked_reply_memory {h s w u es ans ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (shown : Control.scrubContext s = some ctx)
    (step : Engine.step P s (.reply ans) = .next u es)
    : ParentGuardMemory s.external u.external := by
  apply reply_memory_of_peer inv src _ step
  rintro tid call rfl
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  simp [Control.scrubContext, row, phase] at shown

end ProvableZdr.Gate.Proof.QuietRest
