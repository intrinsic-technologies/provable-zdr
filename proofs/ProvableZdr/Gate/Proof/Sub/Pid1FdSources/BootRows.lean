import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The rows of PID 1's boot walk

The boot path of `gate_main` up to the second `connect`, as fifteen `Sub.Kept` rows. Each row is
the backward closure of its target, stopped at its anchors (computed by the closure prototype,
checked here by `kept_closed`). No row keeps bytes, none has dead positions. The facts the rows
carry are in `Boot.lean`.

* `bootA`: from the entry and the retry `je` at `0x400999`, to the marker `open` (`0x400386`).
* `bootR1`: the marker `open`'s value in `rax`, from its RET (`0x400388`) to `0x40099b`.
* `bootB`: that value in `r14` (`0x40099b`), through the marker reads to `0x400a69`.
* `bootB2`: in `rdi` (`0x400a69`), to the `close` (`0x400232` under `0x400a6c`).
* `bootC`: from that `close`'s RET and the retry `je` at `0x400a91`, to the NSM `open`
  (`0x4003a6`).
* `bootR3`: the NSM `open`'s value in `rax`, from its RET (`0x4003a8`) to the `ja` at `0x400a99`.
* `bootDF`: from that `ja` and the heartbeat's `jne` at `0x400abe`, to the socket wrapper's
  SYSCALL (`0x4001da`) under either `connect`.
* `bootR4`: the socket's value in `rax`, from its RET (`0x4001dc`) to `0x40051d`.
* `bootE1` … `bootE5`: that value in `rbx`, `rdx`, `rdi`, `rbx`, `rdi`, to the heartbeat's `close`
  (`0x400232` under `0x4005cb`).
* `bootR5`: from that `close`'s RET to `0x4005d0`.
* `bootHB`: the heartbeat's result in `al`, from `0x4005b9`, `0x4005d0`, `0x4005dc`, to the `jne`
  at `0x400abe`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Sub.Kept

def bootA : Row where
  anchors := [⟨0x400000, 0x400000, []⟩, ⟨0x400999, 0x400999, []⟩]
  live := [⟨0x400003, 0x40000a, []⟩, ⟨0x400370, 0x400386, []⟩, ⟨0x400980, 0x400990, []⟩]

def bootR1 : Row where
  anchors := [⟨0x400388, 0x400388, []⟩]
  live := [⟨0x400995, 0x40099b, []⟩]
  regs := [.rax]

def bootB : Row where
  anchors := [⟨0x40099b, 0x40099b, []⟩]
  live := [⟨0x40099e, 0x4009a4, []⟩, ⟨0x4009b5, 0x400a69, []⟩, ⟨0x4000c0, 0x4000d0, [0x400a4b]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4009e9]⟩]
  regs := [.r14]

def bootB2 : Row where
  anchors := [⟨0x400a69, 0x400a69, []⟩]
  live := [⟨0x400a6c, 0x400a6c, []⟩, ⟨0x400220, 0x400232, [0x400a6c]⟩]
  regs := [.rdi]

def bootC : Row where
  anchors := [⟨0x400234, 0x400234, [0x400a6c]⟩, ⟨0x400a91, 0x400a91, []⟩]
  live := [⟨0x400390, 0x4003a6, []⟩, ⟨0x400a71, 0x400a88, []⟩, ⟨0x4002e0, 0x400308, [0x400a7a]⟩]

def bootR3 : Row where
  anchors := [⟨0x4003a8, 0x4003a8, []⟩]
  live := [⟨0x400a8d, 0x400a99, []⟩]
  regs := [.rax]

def bootDF : Row where
  anchors := [⟨0x400a99, 0x400a99, []⟩, ⟨0x400abe, 0x400abe, []⟩]
  live := [⟨0x4001c0, 0x4001da, []⟩, ⟨0x400510, 0x400518, []⟩, ⟨0x400a9f, 0x400aa7, []⟩,
    ⟨0x400ac4, 0x400ac9, []⟩]

def bootR4 : Row where
  anchors := [⟨0x4001dc, 0x4001dc, []⟩]
  live := [⟨0x40051d, 0x40051d, []⟩]
  regs := [.rax]

def bootE1 : Row where
  anchors := [⟨0x40051d, 0x40051d, []⟩]
  live := [⟨0x400520, 0x400552, []⟩, ⟨0x4001e0, 0x4001f5, [0x400542]⟩]
  regs := [.rbx]

def bootE2 : Row where
  anchors := [⟨0x400552, 0x400552, []⟩]
  live := [⟨0x400555, 0x40055b, [0x400aa7]⟩, ⟨0x400aac, 0x400ab4, []⟩]
  regs := [.rdx]

def bootE3 : Row where
  anchors := [⟨0x400ab4, 0x400ab4, []⟩]
  live := [⟨0x400560, 0x400564, []⟩, ⟨0x400ab7, 0x400ab7, []⟩]
  regs := [.rdi]

def bootE4 : Row where
  anchors := [⟨0x400564, 0x400564, []⟩]
  live := [⟨0x400567, 0x4005c8, []⟩, ⟨0x4000c0, 0x4000d0, [0x4005ab]⟩,
    ⟨0x400160, 0x400170, [0x40057f]⟩]
  regs := [.rbx]

def bootE5 : Row where
  anchors := [⟨0x4005c8, 0x4005c8, []⟩]
  live := [⟨0x4005cb, 0x4005cb, []⟩, ⟨0x400220, 0x400232, [0x4005cb]⟩]
  regs := [.rdi]

def bootR5 : Row where
  anchors := [⟨0x400234, 0x400234, [0x4005cb]⟩]
  live := [⟨0x4005d0, 0x4005d0, []⟩]

def bootHB : Row where
  anchors := [⟨0x4005b9, 0x4005b9, []⟩, ⟨0x4005d0, 0x4005d0, []⟩, ⟨0x4005dc, 0x4005dc, []⟩]
  live := [⟨0x4005bb, 0x4005c6, [0x400ab7]⟩, ⟨0x4005d4, 0x4005db, [0x400ab7]⟩,
    ⟨0x4005de, 0x4005e5, [0x400ab7]⟩, ⟨0x400abc, 0x400abe, []⟩]
  regs := [.rax]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootA_closed : bootA.closed = true := by kept_closed bootA

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootR1_closed : bootR1.closed = true := by kept_closed bootR1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootB_closed : bootB.closed = true := by kept_closed bootB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootB2_closed : bootB2.closed = true := by kept_closed bootB2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootC_closed : bootC.closed = true := by kept_closed bootC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootR3_closed : bootR3.closed = true := by kept_closed bootR3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootDF_closed : bootDF.closed = true := by kept_closed bootDF

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootR4_closed : bootR4.closed = true := by kept_closed bootR4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootE1_closed : bootE1.closed = true := by kept_closed bootE1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootE2_closed : bootE2.closed = true := by kept_closed bootE2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootE3_closed : bootE3.closed = true := by kept_closed bootE3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootE4_closed : bootE4.closed = true := by kept_closed bootE4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootE5_closed : bootE5.closed = true := by kept_closed bootE5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootR5_closed : bootR5.closed = true := by kept_closed bootR5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bootHB_closed : bootHB.closed = true := by kept_closed bootHB

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
