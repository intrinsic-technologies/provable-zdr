import ProvableZdr.Gate.Proof.Machine.Extra.PagingReplies

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The two saved-entry tables cover every non-engine reply. The numbers in
this type are the rows left after the direct packets, mmap and pause. -/
inductive Remaining : BitVec 64 → Prop where
  | read : Remaining 0
  | write : Remaining 1
  | openFile : Remaining 2
  | ioctl : Remaining 16
  | dup2 : Remaining 33
  | socket : Remaining 41
  | connect : Remaining 42
  | execve : Remaining 59
  | wait4 : Remaining 61
  | setresuid : Remaining 117
  | setresgid : Remaining 119
  | nanosleep : Remaining 230
  | exitGroup : Remaining 231
  | pipe2 : Remaining 293
  | prlimit64 : Remaining 302

theorem classify {h s tid answers} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (direct : Engine.syscallNumber call.entry.context ∉ ([3,57,62,228,318] : List (BitVec 64)))
    (paging : Engine.syscallNumber call.entry.context ≠ 9) (pause : Engine.syscallNumber call.entry.context ≠ 34) :
    Remaining (Engine.syscallNumber call.entry.context) := by
  have row {n : Nat} (nr : (Engine.syscallNumber call.entry.context).toNat = n) :
      Engine.syscallNumber call.entry.context = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by rw [← nr]; simp)
  by_cases parent : tid = pid1
  · subst tid
    obtain ⟨_, t, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, _, regs, _⟩ := src.machine.pid1Ctx.pending t phase
    have mem := regs.allowed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
    all_goals first
      | (rw [row n]; constructor)
      | exact (paging (row n)).elim
      | exact (pause (row n)).elim
      | exact (direct (by rw [row n]; decide)).elim
  · have gate : childExecutable s tid ≠ some 4 := by
      intro image
      unfold childExecutable at image
      simp [engineTurn, actor, call.selected, parent, image] at turn
    have mem := (src.machine.childCalls.gate.pending tid parent call gate).allowed
    simp only [childGateNumbers,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with n | n | n | n | n | n | n | n
    all_goals first | (rw [row n]; constructor) | exact (pause (row n)).elim

/-- A raw refusal of this syscall at its saved non-engine entry. -/
def Stopped (nr : BitVec 64) : Prop :=
  ∀ {h s w tid answers stop}, Invariant installed h s w → SourceFacts h s →
    ∀ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call →
    engineTurn s (.reply answers) = false → Engine.syscallNumber call.entry.context = nr →
    execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .error stop →
    Boot.QuietStop stop

/-- A successful raw packet of this syscall which still requires the engine
completion checks. -/
def Completed (nr : BitVec 64) : Prop :=
  ∀ {h s w tid answers r}, Invariant installed h s w → SourceFacts h s →
    ∀ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call →
    engineTurn s (.reply answers) = false → Engine.syscallNumber call.entry.context = nr →
    execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Files.DeliveryReady r.kernel → (∀ ctx fp, r.outcome ≠ .restores ctx fp) → ¬ replySafe.Direct tid r →
    Quiet.SafeResult (Engine.completeSyscall P s tid r)

structure StopCases : Prop where
  read : Stopped 0
  write : Stopped 1
  openFile : Stopped 2
  ioctl : Stopped 16
  dup2 : Stopped 33
  socket : Stopped 41
  connect : Stopped 42
  execve : Stopped 59
  wait4 : Stopped 61
  setresuid : Stopped 117
  setresgid : Stopped 119
  nanosleep : Stopped 230
  exitGroup : Stopped 231
  pipe2 : Stopped 293
  prlimit64 : Stopped 302

structure CompletionCases : Prop where
  read : Completed 0
  write : Completed 1
  openFile : Completed 2
  ioctl : Completed 16
  dup2 : Completed 33
  socket : Completed 41
  connect : Completed 42
  execve : Completed 59
  wait4 : Completed 61
  exitGroup : Completed 231
  pipe2 : Completed 293
  prlimit64 : Completed 302

theorem stopped (handlers : StopCases) {n : BitVec 64} (row : Remaining n) : Stopped n := by
  cases row with
  | read => exact handlers.read
  | write => exact handlers.write
  | openFile => exact handlers.openFile
  | ioctl => exact handlers.ioctl
  | dup2 => exact handlers.dup2
  | socket => exact handlers.socket
  | connect => exact handlers.connect
  | execve => exact handlers.execve
  | wait4 => exact handlers.wait4
  | setresuid => exact handlers.setresuid
  | setresgid => exact handlers.setresgid
  | nanosleep => exact handlers.nanosleep
  | exitGroup => exact handlers.exitGroup
  | pipe2 => exact handlers.pipe2
  | prlimit64 => exact handlers.prlimit64

theorem completed (handlers : CompletionCases) {n : BitVec 64} (row : Remaining n)
    (sleep : n ≠ 230) (credentials : ¬ (n = 117 ∨ n = 119)) : Completed n := by
  cases row with
  | read => exact handlers.read
  | write => exact handlers.write
  | openFile => exact handlers.openFile
  | ioctl => exact handlers.ioctl
  | dup2 => exact handlers.dup2
  | socket => exact handlers.socket
  | connect => exact handlers.connect
  | execve => exact handlers.execve
  | wait4 => exact handlers.wait4
  | setresuid => exact (credentials (.inl rfl)).elim
  | setresgid => exact (credentials (.inr rfl)).elim
  | nanosleep => exact (sleep rfl).elim
  | exitGroup => exact handlers.exitGroup
  | pipe2 => exact handlers.pipe2
  | prlimit64 => exact handlers.prlimit64

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
