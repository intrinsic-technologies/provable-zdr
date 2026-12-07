import ProvableZdr.Gate.Proof.Sub.Kept.Check

/-! Register rows (the engine) for the release sleep loop of `gate_main` (piece 4 (d)):

```
0x400f56 call 0x400330      ; sleep wrapper: 0x400344 mov eax,0xe6 / 0x400349 syscall / 0x40034b ret
0x400f5b cmp rax,-4
0x400f5f je 0x400f4c
0x400f61 test rax,rax
0x400f64 js 0x4009a6
0x400f6a mov rdi,[CONFIG+8]
0x400f71 mov edx,0x3641
0x400f76 mov rsi,0x5510e1   ; write setup
```

* `testRow`: since the last `test` at 0x400f61, PID 1 stayed on 0x400f64 and 0x400f6a–0x400f76.
* `retRow`: since the last `ret` of the sleep wrapper (under the call at 0x400f56), PID 1 stayed on
  0x400f5b–0x400f61, and RAX is RAX after that `ret`.
* `wrapRow`: since the last `mov eax,0xe6` of the sleep wrapper, PID 1 stayed on the `syscall` and
  the `ret`.
* `rdxRow`: at 0x400f76 RDX is RDX after the last `mov edx,0x3641`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Sub.Kept

def testRow : Row := { anchors := [.at 0x400f61], live := [.at 0x400f64, ⟨0x400f6a, 0x400f76, []⟩] }

def retRow : Row :=
  { anchors := [.at 0x40034b [0x400f56]], live := [⟨0x400f5b, 0x400f61, []⟩], regs := [.rax] }

def rdxRow : Row := { anchors := [.at 0x400f71], live := [.at 0x400f76], regs := [.rdx] }

set_option maxRecDepth 100000 in
theorem testRow_closed : testRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem retRow_closed : retRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rdxRow_closed : rdxRow.closed = true := by decide +kernel

/-- The sleep wrapper's `ret` keeps RAX. -/
theorem retRow_regsOK : regsOK retRow 0x40034b = true := by decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite
