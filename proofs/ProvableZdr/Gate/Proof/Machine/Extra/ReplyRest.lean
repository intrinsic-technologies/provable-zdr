import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Execve
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Group
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Io
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Mmap
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryReply
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectReply
import ProvableZdr.Gate.Proof.Machine.Extra.StartupStep
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials
import ProvableZdr.Gate.Proof.Machine.Extra.GroupExitStep

/-! The last branch of the syscall reply of `InvariantExtra.stop_step`: the rows no earlier
branch of the dispatch takes. `ReplyRest.of_guards` classifies them from the negated guards and
the call census; each row is one lemma. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The reply rows left to the last branch of `stop_step`. -/
inductive ReplyRest (tid : Tid) (entry : SyscallEntry) (answers : List Answer) (r : Syscalls.Result) : Prop
  /-- The gate child's `execve`. -/
  | execve : tid ≠ pid1 → Engine.syscallNumber entry.context = 59 → ReplyRest tid entry answers r
  /-- A child's `exit_group` whose packet is not the single yield. -/
  | exitGroup : tid ≠ pid1 → Engine.syscallNumber entry.context = 231 → answers ≠ [.yield] →
      ReplyRest tid entry answers r
  /-- A read, write, open, readv or writev that neither returns nor blocks. -/
  | ioOther : (Engine.syscallNumber entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) →
      (∀ v, r.outcome ≠ .returns v) → r.outcome ≠ .blocked → ReplyRest tid entry answers r
  /-- The engine's `mmap`. -/
  | childMmap : tid ≠ pid1 → Engine.syscallNumber entry.context = 9 → ReplyRest tid entry answers r
  /-- PID 1's `wait4` that neither returns nor blocks. -/
  | waitOther : tid = pid1 → Engine.syscallNumber entry.context = 61 →
      (∀ v, r.outcome ≠ .returns v) → r.outcome ≠ .blocked → ReplyRest tid entry answers r

/-- The negated guards of the reply dispatch and the call census leave the rows of `ReplyRest`. -/
theorem ReplyRest.of_guards {s : KernelState} {tid answers} {r : Syscalls.Result} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (waitBlocked : ¬(tid = pid1 ∧ Engine.syscallNumber call.entry.context = 61 ∧ r.outcome = .blocked))
    (reap : ¬(tid = pid1 ∧ Engine.syscallNumber call.entry.context = 61 ∧ ∃ v, r.outcome = .returns v))
    (dup : ¬Engine.syscallNumber call.entry.context = 33)
    (close : ¬Engine.syscallNumber call.entry.context = 3)
    (socket : ¬Engine.syscallNumber call.entry.context = 41)
    (seek : ¬Engine.syscallNumber call.entry.context = 8)
    (mapping : ¬(Engine.syscallNumber call.entry.context = 10 ∨
      Engine.syscallNumber call.entry.context = 11 ∨ Engine.syscallNumber call.entry.context = 12))
    (probe : ¬(tid = pid1 ∧ Engine.syscallNumber call.entry.context = 9))
    (kill : ¬Engine.syscallNumber call.entry.context = 62)
    (fork : ¬Engine.syscallNumber call.entry.context = 57)
    (ioctl : ¬Engine.syscallNumber call.entry.context = 16)
    (random : ¬Engine.syscallNumber call.entry.context = 318)
    (clock : ¬Engine.syscallNumber call.entry.context = 228)
    (limit : ¬Engine.syscallNumber call.entry.context = 302)
    (arch : ¬Engine.syscallNumber call.entry.context = 158)
    (pipe : ¬Engine.syscallNumber call.entry.context = 293)
    (exitYield : ¬(Engine.syscallNumber call.entry.context = 231 ∧ answers = [.yield]))
    (sleep : ¬Engine.syscallNumber call.entry.context = 230)
    (pause : ¬Engine.syscallNumber call.entry.context = 34)
    (startup : ¬StartupControl call.entry)
    (credentials : ¬∃ kind, Engine.syscallNumber call.entry.context = ChildTrack.setresNumber kind)
    (io : ¬((Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) ∧
      ∃ v, r.outcome = .returns v))
    (ioBlocked : ¬((Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) ∧
      r.outcome = .blocked))
    (connect : ¬Engine.syscallNumber call.entry.context = 42) :
    ReplyRest tid call.entry answers r := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  have transfer {n : Nat} (eq : (Engine.syscallNumber call.entry.context).toNat = n)
      (mem : n ∈ ([0, 1, 2, 19, 20] : List Nat)) : ReplyRest tid call.entry answers r :=
    .ioOther (eq ▸ mem) (fun v out => io ⟨eq ▸ mem, v, out⟩) (fun out => ioBlocked ⟨eq ▸ mem, out⟩)
  by_cases init : tid = pid1
  · subst init
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
    have allowed := regs.1.allowed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
    all_goals first
      | exact transfer n (by decide)
      | exact (close (BitVec.eq_of_toNat_eq n)).elim
      | exact (probe ⟨rfl, BitVec.eq_of_toNat_eq n⟩).elim
      | exact (ioctl (BitVec.eq_of_toNat_eq n)).elim
      | exact (pause (BitVec.eq_of_toNat_eq n)).elim
      | exact (socket (BitVec.eq_of_toNat_eq n)).elim
      | exact (connect (BitVec.eq_of_toNat_eq n)).elim
      | exact (fork (BitVec.eq_of_toNat_eq n)).elim
      | exact (kill (BitVec.eq_of_toNat_eq n)).elim
      | exact (clock (BitVec.eq_of_toNat_eq n)).elim
      | exact (sleep (BitVec.eq_of_toNat_eq n)).elim
      | exact (pipe (BitVec.eq_of_toNat_eq n)).elim
      | exact (random (BitVec.eq_of_toNat_eq n)).elim
      | exact .waitOther rfl (BitVec.eq_of_toNat_eq n)
          (fun v out => reap ⟨rfl, BitVec.eq_of_toNat_eq n, v, out⟩)
          (fun out => waitBlocked ⟨rfl, BitVec.eq_of_toNat_eq n, out⟩)
  · have listed := mi.childCalls.pending_number init call
    have numbers : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
        n ∈ ([1, 33, 34, 59, 117, 119, 231, 302, 0, 2, 3, 8, 9, 10, 11, 12, 16, 19, 20, 158, 218] : List Nat) := by
      decide
    have allowed := numbers _ listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
    all_goals first
      | exact transfer n (by decide)
      | exact (dup (BitVec.eq_of_toNat_eq n)).elim
      | exact (pause (BitVec.eq_of_toNat_eq n)).elim
      | exact .execve init (BitVec.eq_of_toNat_eq n)
      | exact (credentials ⟨.user, BitVec.eq_of_toNat_eq n⟩).elim
      | exact (credentials ⟨.group, BitVec.eq_of_toNat_eq n⟩).elim
      | exact (limit (BitVec.eq_of_toNat_eq n)).elim
      | exact (close (BitVec.eq_of_toNat_eq n)).elim
      | exact (seek (BitVec.eq_of_toNat_eq n)).elim
      | exact .childMmap init (BitVec.eq_of_toNat_eq n)
      | exact (mapping (.inl (BitVec.eq_of_toNat_eq n))).elim
      | exact (mapping (.inr (.inl (BitVec.eq_of_toNat_eq n)))).elim
      | exact (mapping (.inr (.inr (BitVec.eq_of_toNat_eq n)))).elim
      | exact (ioctl (BitVec.eq_of_toNat_eq n)).elim
      | exact (arch (BitVec.eq_of_toNat_eq n)).elim
      | exact (startup (.inl (BitVec.eq_of_toNat_eq n))).elim
      | exact .exitGroup init (BitVec.eq_of_toNat_eq n)
          (fun packet => exitYield ⟨BitVec.eq_of_toNat_eq n, packet⟩)

/-- A child's execve can return an error, install a new image, or stage a fatal loader exit. -/
theorem execve_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (target : MachineInv u) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (child : tid ≠ pid1) (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  exact StopReplies.Exec.step stop mi noStart call child number ran done_

/-- A child's `exit_group` with a packet other than the single yield: the staged group exit
continues through the caller's cleanup, release and notification inside the same reply. -/
theorem exit_group_rest_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (target : MachineInv u) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (child : tid ≠ pid1) (number : Engine.syscallNumber call.entry.context = 231)
    (packet : answers ≠ [.yield])
    (ran : Syscalls.execute s.external 231 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  exact StopReplies.exitGroup stop mi noStart call child ran done_

/-- A read, write, open, readv or writev that neither returns nor blocks: a child's write to a
pipe without a reader takes the fatal SIGPIPE and leaves its caller exiting. -/
theorem io_exits_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (target : MachineInv u) (noStart : NoStarting s.external)
    (sites : IoSites h s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (noReturn : ∀ v, r.outcome ≠ .returns v) (noBlock : r.outcome ≠ .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  exact IoExit.step stop mi noStart call listed ran noReturn noBlock done_

/-- The engine's `mmap`: the reply changes only the caller's address space. -/
theorem child_mmap_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (target : MachineInv u) (noStart : NoStarting s.external)
    (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (child : tid ≠ pid1) (number : Engine.syscallNumber call.entry.context = 9)
    (ran : Syscalls.execute s.external 9 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  exact MmapReply.step stop mi pk call child ran done_

/-- PID 1's `wait4` returns or blocks. -/
theorem wait4_reply_outcome {s : KernelState} {answers} {r : Syscalls.Result} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r) :
    (∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked := by
  have shape := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryReply
    ProvableZdr.Gate.Proof.Extra.KernelStop.wait_dispatch_reply) mi call ran
  generalize eq : r.outcome = out at shape ⊢
  cases shape with
  | returns v _ _ => exact .inl ⟨v, rfl⟩
  | blocked => exact .inr rfl

/-- The last branch of the syscall reply of `stop_step`. -/
theorem reply_rest_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (target : MachineInv u) (noStart : NoStarting s.external)
    (pk : PrefixData s.external) (sites : IoSites h s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (rest : ReplyRest tid call.entry answers r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  cases rest with
  | execve child number =>
    exact execve_reply_step inv stop mi target noStart call pending child number (number ▸ ran) done_
  | exitGroup child number packet =>
    exact exit_group_rest_step inv stop mi target noStart call pending child number packet (number ▸ ran) done_
  | ioOther listed noReturn noBlock =>
    exact io_exits_reply_step inv stop mi target noStart sites call pending listed ran noReturn noBlock done_
  | childMmap child number =>
    exact child_mmap_reply_step inv stop mi target noStart pk call pending child number (number ▸ ran) done_
  | waitOther init number noReturn noBlock =>
    subst init
    rcases wait4_reply_outcome mi call (number ▸ ran) with ⟨v, returned⟩ | blocked
    · exact (noReturn v returned).elim
    · exact (noBlock blocked).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop
