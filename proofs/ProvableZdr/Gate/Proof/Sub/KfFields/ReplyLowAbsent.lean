import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyFiles
import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyIoctl
import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyExit
import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyExec
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls CallSetup Cut Cut.LowResume

namespace LowReply

/-- Every measured syscall body preserves the low-page domain, including an
accepted growth retry. Parent-only arguments are recovered at the pending row. -/
private theorem handler {Q : Nat → Prop} {s : KernelState} {tid answers cpu r}
    (mi : MachineInv s) (pk : PrefixData s.external) (floor : Floor0 s.external)
    (device : NoKvmDevice s.external) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (writes : ∀ c : KernelData.PendingSyscall s.external pid1,
      s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some c →
      AvoidRel.SyscallWriteDisjoint Q s.external (Engine.syscallNumber c.entry.context)
        (Engine.syscallArguments c.entry.context))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers cpu = .ok r) : BodyResult r.kernel := by
  obtain ⟨cur, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨child, facts⟩ := mi.procs
  have ready := ready_of_mi mi
  have targets := callerTargets_of_mi mi
  have allowed := KernelFrame.pending_census mi call
  have disj : s.external.current ≠ some pid1 ∨ AvoidRel.SyscallWriteDisjoint Q s.external
      (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context) := by
    by_cases parent : tid = pid1
    · subst tid; exact .inr (writes call cur pending)
    · exact .inl (fun eq => parent (Option.some.inj (cur.symm.trans eq)))
  generalize number : Engine.syscallNumber call.entry.context = nr at allowed ran disj
  have value (n : Nat) (eq : nr.toNat = n) : nr = BitVec.ofNat 64 n := by
    apply BitVec.toNat_inj.mp
    rw [eq]
    simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  simp only [childReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (have eq := value _ h; subst eq)
  · exact read pk floor ready targets disj ran
  · exact write pk floor ready targets ran
  · exact openFile pk floor device ran
  · exact close pk floor ran
  · exact lseek pk floor ran
  · exact mmap pk floor disj ran
  · exact mprotect pk floor (disj.resolve_right id) ran
  · exact munmap pk floor (disj.resolve_right id) ran
  · exact brk pk floor (disj.resolve_right id) ran
  · exact ioctl pk floor (ioctlSite_of_mi mi call number) disj ran
  · exact readv pk floor ready targets (disj.resolve_right id) ran
  · exact writev pk floor ready targets ran
  · exact dup2 pk floor ran
  · exact pause pk floor ran
  · exact socket pk floor (vsock_of_mi mi call number) ran
  · exact connect pk floor ran
  · exact fork pk floor ran
  · have off : tid ≠ pid1 := fun eq => (disj.resolve_right id) (cur.trans (congrArg some eq))
    exact Exec.syscall pk floor (Procs.HandlerState.of_machine mi facts) mi.sockets cur row phase off ran
  · exact wait4 pk floor ran
  · exact kill pk floor ready ran
  · exact setresuid pk floor ran
  · exact setresgid pk floor ran
  · exact archPrctl pk floor (disj.resolve_right id) ran
  · exact setTidAddress pk floor ran
  · exact clockGettime pk floor ran
  · exact clockNanosleep pk floor ran
  · have off : tid ≠ pid1 := fun eq => (disj.resolve_right id) (cur.trans (congrArg some eq))
    exact exitGroup pk floor ready cur row off (peerGroup_of_mi mi _ _ off row)
      (Procs.ExitGroupCall.members facts.leaders row) ran
  · exact pipe2 pk floor ran
  · exact prlimit64 pk floor (disj.resolve_right id) ran
  · exact getrandom pk floor ran

private theorem complete {k u : KernelData} (old : BodyResult k) (post : PrefixData u)
    (ready : Files.DeliveryReady k) (saved : KernelFrame.Stored k u) : LowAbsent u := by
  intro t sp found vm p lo hi
  obtain ⟨init, was, _⟩ := Option.map_eq_some_iff.mp ready.init
  have same : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by simp only [KernelData.space?, saved.spaces]
  rw [post.bssValid.pid1Space t found, same] at vm
  exact old.1 init sp was (by rw [old.2.bssValid.pid1Space init was]; exact vm) p lo hi

/-- A reply runs a measured syscall or advances a child exit. The stored
completion preserves the page table selected by PID 1. -/
theorem of_source {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) : LowStep s.external u.external := by
  intro low
  have pk := src.extra.prefixData src.machine
  have ready := ready_of_mi src.machine
  have floor := floor0_of pk ready ⟨low, imageFloor_of_layout inv.endpoint.refined.machine.images⟩
  obtain ⟨kept, _⟩ := avoidRel_nonPid1Run (Q := Extra.ProtByte h) pk src.extra.noKvmDevice
    src.machine (fun _ eq => by cases eq) (fun _ c _ => src.extra.pid1Writes.reply c)
    (fun _ _ _ _ eq => by cases eq) step
  have post := kept.prefixData pk
  cases KernelFrame.reply src.machine step with
  | @syscall tid call r pending ran done_ _ _ rawReady _ _ _ _ _ _ _ _ _ stored _ _ _ after =>
    apply complete _ post rawReady stored
    exact handler src.machine pk floor src.extra.noKvmDevice call pending src.extra.pid1Writes.reply ran
  | @exit tid task work r cur row phase ran done_ stage _ _ stored _ _ after =>
    have off : tid ≠ pid1 := by
      rintro rfl
      have settled := (pk.pid1Settled task row).phase
      rw [phase] at settled
      exact settled
    exact complete (advanceExit pk floor cur row off (peerGroup_of_mi src.machine _ _ off row) ran)
      post (stage.ready ready) stored
  | @start tid task ctx addr r cur row phase => exact (pk.noStarting tid task ctx addr row phase).elim

end LowReply

/-- The exact source-invariant interface for `Cut.ReplyLowAbsent`. -/
theorem replyLowAbsent {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Cut.LowStep s.external u.external :=
  LowReply.of_source inv {inv.sourceFacts with machine := mi} step

end ProvableZdr.Gate.Proof.Sub.KfFields
