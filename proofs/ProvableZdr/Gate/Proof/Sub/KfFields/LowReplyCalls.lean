import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Cut.LowResume
open KCur LinuxUser.Syscalls.Socket

/-- The prefix walk tracks optional protected BSS bytes. The layout projection
needs no protected bytes. -/
abbrev NoBytes (_ : Nat) : Prop := False

private theorem returning {k nr raw answers cpu r} {f : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning f))
    (body : Action NoBytes k.current (f raw)) (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : BodyResult r.kernel :=
  dispatch which (fun accepted => yields (Yields.returning raw body) pk rfl floor accepted) ran

private theorem returning_growing {k nr raw answers cpu r} {f : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning fun a => growingStacks (f a)))
    (body : Action NoBytes k.current (f raw)) (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch which _ ran
  intro out last accepted
  obtain ⟨_, inner, _⟩ := Walk.returning_run accepted
  exact growing_yields (Yields.of_action body) pk rfl floor inner

theorem setresuid {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 117 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => Setresid.execute .user raw) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.setresid_cur) NoBytes k.current .user raw

theorem setresgid {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 119 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => Setresid.execute .group raw) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.setresid_cur) NoBytes k.current .group raw

theorem setTidAddress {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 218 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => SetTidAddress.execute raw.arg1) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.setTidAddress_cur) NoBytes k.current raw.arg1

theorem mprotect {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (peer : k.current ≠ some pid1) (ran : Syscalls.execute k 10 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode raw)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.protectBody_cur) NoBytes k.current peer _

theorem munmap {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (peer : k.current ≠ some pid1) (ran : Syscalls.execute k 11 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => Memory.Munmap.execute (Memory.Munmap.Arguments.decode raw)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.unmapBody_cur) NoBytes k.current peer _

theorem brk {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (peer : k.current ≠ some pid1) (ran : Syscalls.execute k 12 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => Memory.Brk.execute (Memory.Brk.Arguments.decode raw)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.brkBody_cur) NoBytes k.current peer _

theorem lseek {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 8 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning (f := fun raw => Files.Lseek.execute (Files.Lseek.Arguments.decode raw)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.seekBody_cur) NoBytes k.current _

theorem getrandom {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 318 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning_growing (f := fun raw => Getrandom.execute (Getrandom.Arguments.decode raw)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.getrandomBody_cur) NoBytes k.current _ (.inr (fun _ _ => id))

theorem clockGettime {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning_growing (f := fun raw => Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.clockBody_cur) NoBytes k.current _ (.inr (fun _ _ => id))

theorem prlimit64 {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (peer : k.current ≠ some pid1) (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning_growing (f := fun raw => Prlimit64.execute (Prlimit64.Arguments.decode raw)) rfl _ pk floor ran
  exact PrefixSyscalls.limitBody_cur NoBytes k.current peer _

theorem pipe2 {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning_growing (f := fun raw => Pipe.create raw.arg1 (raw.arg2.setWidth 32)) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.pipeBody_cur) NoBytes k.current _ _ (.inr (fun _ _ => id))

theorem archPrctl {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (peer : k.current ≠ some pid1) (ran : Syscalls.execute k 158 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply returning_growing (f := fun raw => ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2) rfl _ pk floor ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.archBody_peer) NoBytes k.current peer _ _

theorem pause {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := fun _ => Pause.execute) rfl _ ran
  exact fun body => yields (Yields.blocking NoBytes k.current .pause trivial) pk rfl floor body

theorem clockNanosleep {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 230 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := fun a => growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode a))) rfl _ ran
  exact fun body => growing_yields ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.sleepBody_cur) NoBytes k.current _) pk rfl floor body

theorem connect {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := fun a => growingStacks (Connect.execute (Connect.Arguments.decode a))) rfl _ ran
  exact fun body => growing_ends (fun origin =>
    (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.connectBody_cur) NoBytes k.current origin _) pk rfl floor body

theorem kill {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k) (ready : Files.DeliveryReady k)
    (ran : Syscalls.execute k 62 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Kill.execute) rfl _ ran
  exact fun body => «ends» ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.killBody_cur) (P := NoBytes) ready raw) pk rfl floor body

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
