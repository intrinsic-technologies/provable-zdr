import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvBase
import ProvableZdr.Gate.Contracts.Reply.OpenEvents
import ProvableZdr.Gate.Contracts.Reply.MmapEvents
import ProvableZdr.Gate.Contracts.Reply.WaitEvents
import ProvableZdr.Gate.Contracts.Reply.SleepEvents
import ProvableZdr.Gate.Contracts.Reply.DescriptorEvents
import ProvableZdr.Gate.Contracts.Reply.ScalarEvents
import ProvableZdr.Gate.Contracts.Reply.ForkEvents

/-! # Handlers with a main-proof `KeepsEvents` body

`open` (2), `mmap` (9), `wait4` (61), `clock_nanosleep` (230), `pipe2` (293), `getrandom` (318),
`clock_gettime` (228) and `fork` (57): their bodies keep the events (the main proof's per-handler
`keep*` lemmas in `Contracts/Reply/*Events.lean`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

theorem open_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw =>
      growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) rfl
    (EvSafe.returning _ _ (EvSafe.growing (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.OpenEvents ProvableZdr.Gate.Contracts.Reply.keepOpen) _)))) ran

theorem mmap_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 9 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw =>
      Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw)) rfl
    (EvSafe.returning _ _ (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.MmapEvents ProvableZdr.Gate.Contracts.Reply.keepMmap) _))) ran

theorem wait_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 61 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
    (EvSafe.growing (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.WaitEvents ProvableZdr.Gate.Contracts.Reply.keepWait) _))) ran

theorem sleep_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 230 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := fun raw =>
      growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))) rfl
    (EvSafe.growing (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.SleepEvents ProvableZdr.Gate.Contracts.Reply.keepSleep) _))) ran

theorem pipe_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 293 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl
    (EvSafe.returning _ _ (EvSafe.growing (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.DescriptorEvents ProvableZdr.Gate.Contracts.Reply.keepPipeCreate) _ _)))) ran

theorem random_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 318 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw =>
      growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) rfl
    (EvSafe.returning _ _ (EvSafe.growing (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.ScalarEvents ProvableZdr.Gate.Contracts.Reply.keepRandom) _)))) ran

theorem clock_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 228 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw =>
      growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))) rfl
    (EvSafe.returning _ _ (EvSafe.growing (EvSafe.keeps
      ((privconst% ProvableZdr.Gate.Contracts.Reply.ScalarEvents ProvableZdr.Gate.Contracts.Reply.keepClock) _)))) ran

theorem fork_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 57 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun _ => Fork.execute) rfl
    (EvSafe.returning _ _ (EvSafe.keeps (op := Fork.execute) (fun {_ _ _} ran =>
      (privconst% ProvableZdr.Gate.Contracts.Reply.ForkEvents ProvableZdr.Gate.Contracts.Reply.keepFork) ran))) ran

end ProvableZdr.Gate.Proof.KfSigkill
