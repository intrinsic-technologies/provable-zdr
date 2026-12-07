import ProvableZdr.Llama2c.Musl.Fn.Exit
import ProvableZdr.Llama2c.Musl.Fn.ExitGeometry
import ProvableZdr.Llama2c.Musl.Stdio.ExitClean
import ProvableZdr.Llama2c.Musl.Stdio.ExitPending
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows
import ProvableZdr.Llama2c.Musl.Stdio.OutputHeadroom
import ProvableZdr.Llama2c.Musl.Stdio.WriterHeadroom

/-!
# The callee contract for `exit` (shared by workstreams B and C)

`exit(status)` never returns. B's setup contracts (`read_checkpoint`, `build_tokenizer`,
`malloc_run_state`, `encode`) reach it on checked errors and take
`SatisfiesCalls Img.image "exit" exitSpec` as a hypothesis. C proves it from `Exit.exit_game`
with the three shutdown hooks (`__funcs_on_exit`, `__libc_exit_fini`, and B's `__stdio_exit`).

**Precondition.** The stdio invariant at the call, with every represented FILE (the three static
streams and the heap FILEs) drained (`wpos = wbase`) and consumed (`rpos = rend`): this is the
shape of B's drained `__stdio_exit` contract (`Stdio.Exit.cleanSpec`), so the flush writes no
bytes and seeks nothing. The status in EDI is 0 or 1 (`argsOk` for `exit_group`). The musl
`exit` entry facts (`Exit.Entry`: the two pushes, the thread pointer and TID, the unlocked exit
lock) together with the shutdown geometry of the same call (`Exit.History.Geometry`: the seven
hook-site slots, the fini-array callback and weak GOT word, the completion flag, their separation
from the exit writes and the FILEs, and kernel exit readiness), a 1 KiB stack window apart from
every FILE and stdio global, and no armed timer.

**Exit outcome.** The run stops at `exit_group` with status `EDI & 0xff`, and the tty output
written since launch is within `outMax` at that store.

The precondition covers the setup functions' exits, where no output is pending.

**Pending stdout (`exitPendingSpec`).** Normal shutdown (`EDI = 0`) with stdout possibly holding
bytes in its write window (either installed writer, possibly after an earlier FILE error, as
`StdioInv` allows): every represented FILE is consumed, every one but stdout drained, and
`OutputRoom s m 0`. At `exit_group` the tty output written is at least the entry's and at most the
entry's `outputUsed` (written plus pending), even after a partial write or a write error.
-/

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Musl.Stdio

/-- Bytes below RSP that `exit` and its hooks may write. -/
abbrev exitStackBytes : Nat := 1024

def exitStack (c : Call) : Range := (c.rsp - BitVec.ofNat 64 exitStackBytes, exitStackBytes)

structure ExitCtx where
  caller : Call
  session : Session
  heap : Mallocng.HeapState
  files : List OpenFileSlot
  phase : InputPhase

/-- The status `exit_group` reports. -/
def ExitCtx.status (a : ExitCtx) : Nat := (((word a.caller.args 7).setWidth 32).setWidth 8).toNat

/-- `exit`'s runtime entry for the call itself: musl's entry facts and the shutdown geometry. -/
def ExitEntryAt (a : ExitCtx) : Prop :=
  ∃ c : Musl.ExitCall, c.args = a.caller.args ∧ c.mem = a.caller.mem ∧ Exit.Entry c ∧
    Exit.History.Geometry a.files c

/-- The drained precondition (setup errors, status 0 or 1). -/
structure ExitReady (a : ExitCtx) : Prop where
  invariant : StdioInv a.session (FileHeap.owns a.heap) a.files a.phase a.caller.mem
  windows : ∀ p, Musl.Stdio.Exit.Represented a.files p → FileAccess a.caller.mem p ∧
    ExitFile.drained a.caller.mem p ∧ ExitFile.consumed a.caller.mem p
  status : (word a.caller.args 7).setWidth 32 = 0 ∨ (word a.caller.args 7).setWidth 32 = 1
  entry : ExitEntryAt a
  stackRead : Readable a.caller.mem (exitStack a.caller).1 exitStackBytes
  stackWrite : Writable Img.image.code a.caller.mem (exitStack a.caller).1 exitStackBytes
  stackApart : StackApart a.caller.mem a.files [exitStack a.caller]
  unarmed : NoArmedTimer a.caller.mem

def exitSpec : CallsSpec true where
  Ctx := ExitCtx
  pre a v m := a.caller.Holds v m ∧ ExitReady a
  post _ _ _ := False
  exit a tid t _ := ExitThread Img.image tid
    (fun k st => st = a.status ∧ written a.session k ≤ Spec.Llama2c.outMax) t

theorem exitSpec_post_false {a o rs} : ¬ exitSpec.post a o rs := id

/-- The pending-stdout precondition (normal shutdown, `EDI = 0`). -/
structure ExitPendingReady (a : ExitCtx) : Prop where
  invariant : StdioInv a.session (FileHeap.owns a.heap) a.files a.phase a.caller.mem
  room : Musl.Stdio.OutputRoom a.session a.caller.mem 0
  windows : ∀ p, Musl.Stdio.Exit.Represented a.files p → FileAccess a.caller.mem p ∧
    ExitFile.consumed a.caller.mem p ∧ (p ≠ stdout → ExitFile.drained a.caller.mem p)
  status : (word a.caller.args 7).setWidth 32 = 0
  entry : ExitEntryAt a
  stackRead : Readable a.caller.mem (exitStack a.caller).1 exitStackBytes
  stackWrite : Writable Img.image.code a.caller.mem (exitStack a.caller).1 exitStackBytes
  stackApart : StackApart a.caller.mem a.files [exitStack a.caller]
  unarmed : NoArmedTimer a.caller.mem

/-- **`exit(0)` with pending stdout.** The bytes delivered at shutdown lie between none and all of
the entry's pending stdout. -/
def exitPendingSpec : CallsSpec true where
  Ctx := ExitCtx
  pre a v m := a.caller.Holds v m ∧ ExitPendingReady a
  post _ _ _ := False
  exit a tid t _ := ExitThread Img.image tid
    (fun k st => st = a.status ∧ written a.session a.caller.mem ≤ written a.session k ∧
      written a.session k ≤ outputUsed a.session a.caller.mem) t

theorem exitPendingSpec_post_false {a o rs} : ¬ exitPendingSpec.post a o rs := id

/-- A drained `exit(0)` meets the pending precondition. -/
theorem ExitReady.pending {a : ExitCtx} (h : ExitReady a) (zero : (word a.caller.args 7).setWidth 32 = 0)
    (room : Musl.Stdio.OutputRoom a.session a.caller.mem 0) : ExitPendingReady a :=
  ⟨h.invariant, room, fun p rep => ⟨(h.windows p rep).1, (h.windows p rep).2.2, fun _ => (h.windows p rep).2.1⟩,
    zero, h.entry, h.stackRead, h.stackWrite, h.stackApart, h.unarmed⟩

end ProvableZdr.Llama2c
