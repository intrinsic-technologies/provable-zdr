import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.Sub.Kept.LibStores
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Census.Rows.F400400

/-! # The pipe pair in `Request::cleanup`

`gate_phase` sets `lea 0x3040(%rbx),%r14` at `0x402be7`, so `r14 = 0x451080` (the pipe pair) with
`rbx = 0x44e040` (`Session.rbx_session`). Its three calls of `Request::cleanup` (`0x400400`) pass
it in `rdi` (`mov %r14,%rdi` at `0x403a61`, `0x4057d3`, `0x405d66`), and cleanup keeps it in `rbp`
(`mov %rdi,%rbp` at `0x40040b`) through its body. Five kept-since rows carry this:
* `phaseR14Row`: `r14` from `0x402be7` to the three `mov %r14,%rdi` (the backward closure);
* `cleanRdiRow`: `rdi` from there into cleanup, up to `0x40040b`;
* `cleanRbpRow`: `rbp` from `0x40040b` through cleanup's body and its three syscall wrappers;
* `loopR14Row`: `r14 = rbp + 8` from `lea 0x8(%rbp),%r14` at `0x40045f` through the fd loop;
* `closeKeepRow`: `rbx`, `r12`, `r15` across the loop's `close` call (`0x4004c7`).
The rows were generated from `Census.Prov.successors` and the register rows (backward closure
from the targets, a callee span under each CALL). `cleanup_40042e` is the first use: the store
`movq $0,0x18(%rbp)` writes `[0x451098, 0x4510a0)` and keeps the BSS descriptor bytes. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (ctxOf here_of anchor_step pc_of_at)

/-! ### The rows hold -/

/-! ### The values -/

/-- `rbp = 0x451080` in cleanup's body. -/
theorem rbp_body {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (lo : 0x40040e ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400506) :
    s.regValue .rbp = 0x451080 :=
  rbp_body_src inv inv.sourceFacts active lo hi

/-! ### The store at `0x40042e` -/

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores
