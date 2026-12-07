import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! Kept-since rows (the engine, `Sub/Kept/Row.lean`) for the reply frame at 0x5510e1,
from the reply AES return to the write SYSCALL.

* `sendRow`: from PID 1's step back from the AES call at 0x40659f (a `returns` position) through
  the wrapper's tail, `gate_phase`'s exit and epilogue, `record_phase`'s tail with its `rep stos`
  and `wipe_images`, `gate_main`'s launch return 0x400ecf, the body wipe, the release sleep, the
  write setup and the write wrapper up to its SYSCALL 0x40016e. `gate_phase`'s failure exit
  0x4057dd joins the epilogue, so it is an anchor; the jumps of the other arms into the shared
  exits are dead under the reply arm's call chain.
* `tailRow`: the same tail from the `test rax,rax` at 0x400ecf (the anchor). It shows that PID 1
  passed the launch return marker after any anchor step of `sendRow` at 0x4057dd.

The body-wipe stores are checked by hand (their bound is the request body length in R14).
Call chains are innermost first: the wrapper runs under `0x403af3` in `gate_phase`, which runs
under `0x400020` in `record_phase`, which runs under `0x400eca` in `gate_main`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Sub.Kept

/-- The wire record: header, counter, ciphertext and tag, `[0x5510e1, 0x5510e1 + 0x3641)`. -/
def frameBytes : List (Nat × Nat) := [(0x5510e1, 0x554722)]

def wrapperChain : List Nat := [0x403af3, 0x400020, 0x400eca]
def phaseChain : List Nat := [0x400020, 0x400eca]
def recordChain : List Nat := [0x400eca]
def wipeChain : List Nat := [0x40003e, 0x400eca]

/-- Jumps of `gate_phase`'s other arms into the reply arm's exits: four into 0x402bd8 (`xor eax,eax`)
and three into the epilogue 0x4057e4. Under the reply arm's chain PID 1 never executes them: the
only caller at 0x400eca passes `edx = 0x82` (0x400ec3), so `gate_phase` dispatches to 0x402bdf. -/
def otherArmExits : List Nat :=
  [0x401327, 0x402bd1, 0x403221, 0x4032c2, 0x4030db, 0x4030e6, 0x40310c]

/-- The restore path from the AES return to the launch return 0x400ecf. -/
def restoreLive : List Span :=
  [⟨0x4065a4, 0x4065b0, wrapperChain⟩, .at 0x403af8 phaseChain,
    ⟨0x402bd8, 0x402bda, phaseChain⟩, ⟨0x4057e4, 0x4057f5, phaseChain⟩,
    ⟨0x400025, 0x400046, recordChain⟩, ⟨0x400047, 0x400082, wipeChain⟩, .at 0x400ecf]

/-- `gate_main`'s tail after the launch return, the release sleep's wrapper and the write wrapper
up to its SYSCALL. -/
def tailLive : List Span :=
  [⟨0x400ed2, 0x400f7d, []⟩, ⟨0x400330, 0x40034b, [0x400f56]⟩, ⟨0x400160, 0x40016e, [0x400f7d]⟩]

/-- The body-wipe stores of `gate_main` (`[0x4510c0, 0x4510c0 + r14)`). -/
def bodyWipeStores : List Nat :=
  [0x400eef, 0x400f07, 0x400f0a, 0x400f0e, 0x400f12, 0x400f16, 0x400f1a, 0x400f1e, 0x400f22]

def sendRow : Row where
  returns := [.at 0x40659f wrapperChain]
  anchors := [.at 0x4057dd phaseChain]
  live := restoreLive ++ tailLive
  dead := otherArmExits.map (Span.at · phaseChain)
  bytes := frameBytes
  byHand := bodyWipeStores

def tailRow : Row where
  anchors := [.at 0x400ecf]
  live := tailLive
  bytes := frameBytes
  byHand := bodyWipeStores

end ProvableZdr.Gate.Proof.Sub.SealSite
