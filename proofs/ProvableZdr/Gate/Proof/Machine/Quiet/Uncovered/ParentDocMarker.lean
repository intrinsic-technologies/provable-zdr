import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp

/-! # Sign and state byte at the DOC marker

`docMarker_src`: PID 1 selected at the DOC marker `0x400d56` (`ReleasePC.document`) came there from
the `test` at `0x400d4d` through the `js` at `0x400d50`, not taken:

```
400d4d: 48 85 c0               test %rax,%rax
400d50: 0f 88 50 fc ff ff      js   4009a6
400d56: c7 05 81 03 15 00 ...  movl $0x8131475a, 0x150381(%rip)
```

So RAX was nonnegative at the `test`, and the state byte at the marker is the one at the `test`.

* `0x400d56`'s only measured predecessor is `0x400d50`, and `0x400d50`'s is `0x400d4d`
  (`ProtectedInterior`). So the history ends with the `test` edge, edges that are no PID-1
  instruction, the `js` edge, and again such edges (`cmp_history`, twice).
* Those edges keep PID 1's context, flags included, and the state byte (`byte_quietS`). The `test`
  and the `js` store nothing.
* The `js` falls through, so SF is clear at it, and SF is RAX's sign at the `test`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option quotPrecheck false
local notation "twoPath" =>
  privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp ProvableZdr.Gate.Proof.Pid1Entries.State.cmpPath
local notation "cmpHist" =>
  privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp ProvableZdr.Gate.Proof.Pid1Entries.State.cmp_history
local notation "quietByte" =>
  privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp ProvableZdr.Gate.Proof.Pid1Entries.State.byte_quietS

set_option maxRecDepth 16384 in
private theorem path_400d50_protected : ProtectedInterior (twoPath 0x400d4d 0x400d50) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
private theorem path_400d56_protected : ProtectedInterior (twoPath 0x400d50 0x400d56) := by
  unfold ProtectedInterior; decide +kernel

/-- **Sign and state byte at the DOC marker.** PID 1 selected at `0x400d56` passed the `test` at
`0x400d4d` with RAX nonnegative, and the state byte is the one it had there. -/
theorem docMarker_src (step : StateStepS) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = ReleasePC.document) :
    ∃ h0 e0 rest w0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      SourceFacts h0 e0.before ∧ Control.selected e0.before ∧ e0.before.RIP.toNat = 0x400d4d ∧
      (e0.before.regValue .rax).msb = false ∧
      Control.gateByte s stateAddr = Control.gateByte e0.before stateAddr := by
  have ip : s.RIP = 0x400d56 := BitVec.eq_of_toNat_eq pc
  -- Back to the `js` at `0x400d50`.
  obtain ⟨h1, e1, i1, _, _, split1, inv1, _, sel1, ip1, st1, quiet1, cap1⟩ :=
    cmpHist (machines_of_src src) src.extra.transfers inv sel
      0x400d50 0x400d56 ip path_400d56_protected (by decide +kernel) (by decide)
  subst split1
  have src1 : SourceFacts h1 e1.before := src_prefix src rfl
  let js := JumpForm.jcc32 8 0xfffffc50
  obtain ⟨_, ext1, _, dest⟩ := Receive.jumpForm_step_exact js inv1.endpoint.refined.machine sel1
    (by rw [ip1]; decide) (by rw [ip1]; decide) (by rw [ip1]; decide +kernel) st1
  have selAfter1 : Control.selected e1.after := by unfold Control.selected; rw [ext1]; exact sel1
  have rip1 : e1.after.RIP = 0x400d56 :=
    (congrArg Machine.ThreadContext.RIP (cap1 selAfter1)).symm.trans ip
  -- The `js` falls through: SF is clear at it.
  have clear : (StatusFlags.ofRFLAGS e1.before.RFLAGS).SF = false := by
    change e1.after.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS e1.before.RFLAGS) then
      js.target e1.before.RIP else BitVec.add e1.before.RIP (BitVec.ofNat 64 js.length)) at dest
    rw [condHolds_8] at dest
    cases c : (StatusFlags.ofRFLAGS e1.before.RFLAGS).SF with
    | false => rfl
    | true =>
      rw [c, ip1, rip1] at dest
      exact absurd dest (by decide +kernel)
  -- Back to the `test` at `0x400d4d`.
  obtain ⟨h0, e0, i0, _, w0, split0, inv0, _, sel0, ip0, st0, quiet0, cap0⟩ :=
    cmpHist (machines_of_src src1) src1.extra.transfers inv1 sel1
      0x400d4d 0x400d50 ip1 path_400d50_protected (by decide +kernel) (by decide)
  subst split0
  have src0 : SourceFacts h0 e0.before := src_prefix src1 rfl
  obtain ⟨eff, ext0⟩ := plain F400980P1.row400d4d inv0.endpoint.refined.machine sel0 ip0 st0
    (fun _ => rfl)
  have sf : (StatusFlags.ofRFLAGS e0.after.RFLAGS).SF =
      (e0.before.regValue .rax &&& e0.before.regValue .rax).msb := eff.flags.2.2.2.2.1
  rw [BitVec.and_self] at sf
  have selAfter0 : Control.selected e0.after := by unfold Control.selected; rw [ext0]; exact sel0
  have flags : e1.before.RFLAGS = e0.after.RFLAGS :=
    congrArg Machine.ThreadContext.RFLAGS (cap0 selAfter0)
  refine ⟨h0, e0, i0 ++ e1 :: i1, w0, by simp, inv0, src0, sel0, by rw [ip0]; decide, ?_, ?_⟩
  · rw [← sf, ← flags]
    exact clear
  · rw [quietByte step (h0 ++ e0 :: i0) e1 i1 inv src quiet1, gateByte_ext ext1,
      quietByte step h0 e0 i0 inv1 src1 quiet0, gateByte_ext ext0]

end ProvableZdr.Gate.Proof.Pid1Entries.State
