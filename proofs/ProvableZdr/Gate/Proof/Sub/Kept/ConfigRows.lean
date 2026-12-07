import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # Rows for the CONFIG words at the fork

* `engineRow`: from the store `CONFIG.engine := 0x407105` at `0x400ae9` to the fork `SYSCALL` at
  `0x400214`, with the word `[0x44e018, 0x44e020)` as its byte. Live: the rest of `gate_main`'s
  boot code up to `ACTIVE := 1` at `0x400b56`, then the record loop, `record_phase`, `gate_phase`
  and every function only called after boot under the empty chain, and the wrappers shared with
  the boot code under their CALL sites (the backward closure of `Census.Prov.successors` from
  `0x400214`).
* `spillRow`: from `gate_phase`'s CONFIG load `mov rax, [rsp+0xc8]` at `0x4036ab` to the fork
  `SYSCALL`, with the spill `[0x447a98, 0x447aa0)` as its byte: the clock arm up to the fork CALL
  `0x4037a5`, the clock wrapper under `0x4036db` and the fork wrapper. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept

/-- From `CONFIG.engine := 0x407105` at `0x400ae9` to the fork `SYSCALL`. -/
def engineRow : Row where
  anchors := [⟨0x400ae9, 0x400ae9, []⟩]
  live := [
    ⟨0x400af4, 0x400b56, []⟩,
    ⟨0x400014, 0x400046, []⟩,
    ⟨0x4000e0, 0x400117, []⟩,
    ⟨0x400140, 0x400157, []⟩,
    ⟨0x400200, 0x400216, []⟩,
    ⟨0x400310, 0x40032a, []⟩,
    ⟨0x4003b0, 0x4003c8, []⟩,
    ⟨0x400400, 0x400509, []⟩,
    ⟨0x400b5d, 0x400be6, []⟩,
    ⟨0x400bf1, 0x400c10, []⟩,
    ⟨0x400c1b, 0x400c23, []⟩,
    ⟨0x400c2e, 0x400c36, []⟩,
    ⟨0x400c41, 0x400c65, []⟩,
    ⟨0x400c6c, 0x400c74, []⟩,
    ⟨0x400c7b, 0x400c83, []⟩,
    ⟨0x400c8a, 0x400c92, []⟩,
    ⟨0x400c99, 0x400c9e, []⟩,
    ⟨0x400ca5, 0x400d93, []⟩,
    ⟨0x400d9e, 0x400e6f, []⟩,
    ⟨0x400e7a, 0x401146, []⟩,
    ⟨0x4011a0, 0x401327, []⟩,
    ⟨0x40133a, 0x40443f, []⟩,
    ⟨0x4046bb, 0x40570e, []⟩,
    ⟨0x405734, 0x405d3c, []⟩,
    ⟨0x405d48, 0x405d86, []⟩,
    ⟨0x405e70, 0x405ffb, []⟩,
    ⟨0x406010, 0x40604a, []⟩,
    ⟨0x406060, 0x406299, []⟩,
    ⟨0x4062b0, 0x40639b, []⟩,
    ⟨0x4063b0, 0x406577, []⟩,
    ⟨0x406580, 0x4065b0, []⟩,
    ⟨0x4065d0, 0x40698e, []⟩,
    ⟨0x400047, 0x400082, [0x40003e]⟩,
    ⟨0x400280, 0x400297, [0x40041a]⟩,
    ⟨0x400260, 0x400272, [0x400446]⟩,
    ⟨0x400220, 0x400234, [0x4004c7]⟩,
    ⟨0x4000c0, 0x4000d0, [0x400b79]⟩,
    ⟨0x4000c0, 0x4000d0, [0x400ceb]⟩,
    ⟨0x400160, 0x400170, [0x400d8b]⟩,
    ⟨0x400160, 0x400170, [0x400e66]⟩,
    ⟨0x400330, 0x40034b, [0x400f56]⟩,
    ⟨0x400160, 0x400170, [0x400f7d]⟩,
    ⟨0x400160, 0x400170, [0x40107b]⟩,
    ⟨0x400160, 0x400170, [0x4031e9]⟩,
    ⟨0x400220, 0x400234, [0x4032ad]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩,
    ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩,
    ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩,
    ⟨0x400330, 0x40034b, [0x403849]⟩,
    ⟨0x400280, 0x400297, [0x403860]⟩,
    ⟨0x400260, 0x400272, [0x403895]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩,
    ⟨0x4000c0, 0x4000d0, [0x403954]⟩,
    ⟨0x400280, 0x400297, [0x40399c]⟩,
    ⟨0x400260, 0x400272, [0x4039c2]⟩,
    ⟨0x400220, 0x400234, [0x403a28]⟩,
    ⟨0x4000c0, 0x4000d0, [0x405781]⟩
  ]
  bytes := [(0x44e018, 0x44e020)]

/-- From the CONFIG load at `0x4036ab` to the fork `SYSCALL`. -/
def spillRow : Row where
  anchors := [⟨0x4036ab, 0x4036ab, []⟩]
  live := [⟨0x4036b3, 0x4037a5, []⟩, ⟨0x400310, 0x40032a, [0x4036db]⟩, ⟨0x400200, 0x400214, []⟩]
  bytes := [(0x447a98, 0x447aa0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spillRow_closed : spillRow.closed = true := by kept_closed spillRow

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem engineRow_closed : engineRow.closed = true := by kept_closed engineRow

end ProvableZdr.Gate.Proof.Sub.Kept
