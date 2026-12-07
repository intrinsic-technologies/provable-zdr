import ProvableZdr.Gate.Proof.Machine.ChildArch

/-! # The reply census

Every syscall number a reached task can have pending, grouped by handler-leaf category. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-! ## The census -/

/-- Every number a reached task can have pending: PID 1's sixteen, the forked gate copy's eight
and the engine's fifteen. -/
def childReplyNumbers : List Nat :=
  [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 19, 20, 33, 34, 41, 42, 57, 59, 61, 62, 117, 119, 158, 218,
    228, 230, 231, 293, 302, 318]

/-- The numbers whose handler leaf is proved (`Handlers.closed`). -/
def closedReplyNumbers : List Nat :=
  [0, 1, 3, 8, 9, 10, 11, 12, 16, 19, 20, 34, 42, 61, 62, 117, 119, 218, 228, 230, 302, 318]

/-- The numbers whose handler leaf is proved on the fields directly (`Fields`), each under the
facts of its caller. -/
def fieldReplyNumbers : List Nat := [33, 41, 158, 293]

/-- The numbers whose handler leaf is open. -/
def openReplyNumbers : List Nat :=
  [2, 57, 59, 231]

theorem child_reply_census_split : ∀ n ∈ childReplyNumbers,
    n ∈ closedReplyNumbers ∨ n ∈ fieldReplyNumbers ∨ n ∈ openReplyNumbers := by
  decide

theorem pid1_reply_census :
    ∀ n ∈ [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318], n ∈ childReplyNumbers := by
  decide

theorem child_reply_census :
    ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∈ childReplyNumbers := by
  decide

/-- The proved handler leaves, by number. -/
theorem Handlers.closed {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ioctls : nr = 16 → Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (member : nr.toNat ∈ closedReplyNumbers)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Handled k r.kernel ∧ Walk.NoRestore r.outcome := by
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 0 := BitVec.eq_of_toNat_eq h
    exact Handlers.read ready sockets targets ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 1 := BitVec.eq_of_toNat_eq h
    exact Handlers.write ready sockets targets ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 3 := BitVec.eq_of_toNat_eq h
    exact Handlers.close sockets ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 8 := BitVec.eq_of_toNat_eq h
    exact Handlers.lseek ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 9 := BitVec.eq_of_toNat_eq h
    exact Handlers.mmap ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 10 := BitVec.eq_of_toNat_eq h
    exact Handlers.mprotect ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 11 := BitVec.eq_of_toNat_eq h
    exact Handlers.munmap ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 12 := BitVec.eq_of_toNat_eq h
    exact Handlers.brk ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 16 := BitVec.eq_of_toNat_eq h
    exact Handlers.ioctl (ioctls rfl) ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 19 := BitVec.eq_of_toNat_eq h
    exact Handlers.readv ready sockets targets ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 20 := BitVec.eq_of_toNat_eq h
    exact Handlers.writev ready sockets targets ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 34 := BitVec.eq_of_toNat_eq h
    exact Handlers.pause ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 42 := BitVec.eq_of_toNat_eq h
    exact Handlers.connect sockets ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 61 := BitVec.eq_of_toNat_eq h
    exact Handlers.wait4 ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 62 := BitVec.eq_of_toNat_eq h
    exact Handlers.kill ready ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 117 := BitVec.eq_of_toNat_eq h
    exact Handlers.setresuid ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 119 := BitVec.eq_of_toNat_eq h
    exact Handlers.setresgid ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 218 := BitVec.eq_of_toNat_eq h
    exact Handlers.set_tid_address ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 228 := BitVec.eq_of_toNat_eq h
    exact Handlers.clock_gettime ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 230 := BitVec.eq_of_toNat_eq h
    exact Handlers.clock_nanosleep ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 302 := BitVec.eq_of_toNat_eq h
    exact Handlers.prlimit64 ran
  rcases List.mem_cons.mp member with h | member
  · obtain rfl : nr = 318 := BitVec.eq_of_toNat_eq h
    exact Handlers.getrandom ran
  cases member

end ProvableZdr.Gate.Proof
