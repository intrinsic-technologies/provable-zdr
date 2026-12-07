import ProvableZdr.Gate.Contracts.Cleanup.ScrubFetch
import LinuxUserProofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Gate.Proof.SyscallSites
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

/-- Arguments are listed in RDI, RSI, RDX, R10, R8, R9 order. An incoming
value comes from the named GPR at prelude block entry. For the terminal pause
this is the block at 0x4000a9, after gate_stop has wiped its memory. -/
inductive Source where
  | incoming (gpr : Fin 16)
  | constant (word : BitVec 64)
  deriving DecidableEq, Repr

structure Row where
  start : Nat
  syscall : Nat
  number : Nat
  arguments : Vector Source 6
  deriving DecidableEq, Repr

inductive Site where
  | stopPause | read | nsmIoctl | pipe2 | prlimit64 | getrandom | write | dup2 | pause | socket | connect | fork | close | execve | wait4 | kill | setresuid | setresgid | mmap | clockGettime | clockNanosleep | exitGroup | openMarker | openNsm | createModel | truncateModel
  deriving DecidableEq, Repr

def Site.row : Site → Row
  | .stopPause => ⟨0x4000a9,0x4000ae,34,#v[.incoming 7, .incoming 6, .incoming 2, .incoming 10, .incoming 8, .incoming 9]⟩
  | .read => ⟨0x4000c0,0x4000ce,0,#v[.incoming 7, .incoming 6, .incoming 2, .constant 0, .constant 0, .constant 0]⟩
  | .nsmIoctl => ⟨0x4000e0,0x4000f6,16,#v[.incoming 7, .constant 0xc0200a00, .incoming 6, .constant 0, .constant 0, .constant 0]⟩
  | .pipe2 => ⟨0x400100,0x400115,293,#v[.incoming 7, .constant 0x80000, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .prlimit64 => ⟨0x400120,0x400136,302,#v[.constant 0, .incoming 7, .incoming 6, .constant 0, .constant 0, .constant 0]⟩
  | .getrandom => ⟨0x400140,0x400155,318,#v[.incoming 7, .constant 0x20, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .write => ⟨0x400160,0x40016e,1,#v[.incoming 7, .incoming 6, .incoming 2, .constant 0, .constant 0, .constant 0]⟩
  | .dup2 => ⟨0x400180,0x400190,33,#v[.incoming 7, .incoming 6, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .pause => ⟨0x4001a0,0x4001b4,34,#v[.constant 0, .constant 0, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .socket => ⟨0x4001c0,0x4001da,41,#v[.constant 0x28, .constant 0x80001, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .connect => ⟨0x4001e0,0x4001f3,42,#v[.incoming 7, .incoming 6, .constant 0x10, .constant 0, .constant 0, .constant 0]⟩
  | .fork => ⟨0x400200,0x400214,57,#v[.constant 0, .constant 0, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .close => ⟨0x400220,0x400232,3,#v[.incoming 7, .constant 0, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .execve => ⟨0x400240,0x400255,59,#v[.incoming 7, .incoming 6, .constant 0x4070d8, .constant 0, .constant 0, .constant 0]⟩
  | .wait4 => ⟨0x400260,0x400270,61,#v[.incoming 7, .incoming 6, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .kill => ⟨0x400280,0x400295,62,#v[.incoming 7, .constant 0x9, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .setresuid => ⟨0x4002a0,0x4002ae,117,#v[.incoming 7, .incoming 6, .incoming 2, .constant 0, .constant 0, .constant 0]⟩
  | .setresgid => ⟨0x4002c0,0x4002ce,119,#v[.incoming 7, .incoming 6, .incoming 2, .constant 0, .constant 0, .constant 0]⟩
  | .mmap => ⟨0x4002e0,0x400306,9,#v[.constant 0x800000000000, .constant 0x1000, .constant 0, .constant 0x100022, .constant 0xffffffffffffffff, .constant 0]⟩
  | .clockGettime => ⟨0x400310,0x400328,228,#v[.constant 0x1, .incoming 7, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .clockNanosleep => ⟨0x400330,0x400349,230,#v[.constant 0x1, .incoming 7, .incoming 6, .incoming 2, .constant 0, .constant 0]⟩
  | .exitGroup => ⟨0x400350,0x400367,231,#v[.constant 0x7f, .constant 0, .constant 0, .constant 0, .constant 0, .constant 0]⟩
  | .openMarker => ⟨0x400370,0x400386,2,#v[.constant 0x4070f2, .constant 0x80000, .constant 0x0, .incoming 10, .incoming 8, .incoming 9]⟩
  | .openNsm => ⟨0x400390,0x4003a6,2,#v[.constant 0x4070fc, .constant 0x80002, .constant 0x0, .incoming 10, .incoming 8, .incoming 9]⟩
  | .createModel => ⟨0x4003b0,0x4003c6,2,#v[.constant 0x4070ef, .constant 0x800c1, .constant 0x124, .incoming 10, .incoming 8, .incoming 9]⟩
  | .truncateModel => ⟨0x4003d0,0x4003e6,2,#v[.constant 0x4070ef, .constant 0x80201, .constant 0x0, .incoming 10, .incoming 8, .incoming 9]⟩

/-- The register table covers every SYSCALL byte pair in the measured gate text. -/
def all : List Site := [
  .stopPause, .read, .nsmIoctl, .pipe2, .prlimit64, .getrandom, .write, .dup2, .pause, .socket, .connect, .fork, .close, .execve, .wait4, .kill, .setresuid, .setresgid, .mmap, .clockGettime, .clockNanosleep, .exitGroup, .openMarker, .openNsm, .createModel, .truncateModel]

attribute [local cfg_eval] movR64Imm32Effect_components movR32Imm32Effect_components
  movR64R64Effect_components movR64Imm64Effect_components xorR32R32Effect_components

local syntax "evaluate_setup " ident ", " term ", " term : command
local macro_rules
  | `(evaluate_setup $lemma:ident, $block:term, $place:term) =>
    `(private theorem_by $lemma (cm : CodeMap) (mem : LinuxUser.KernelData) (v : Values Value Reg.count) :
        ($block $place).eval (dialect cm) v mem = _ := by
      cfg_eval
      lift_evaluated
      cfg_name_stores
      rfl)

end ProvableZdr.Gate.Proof.SyscallSites
