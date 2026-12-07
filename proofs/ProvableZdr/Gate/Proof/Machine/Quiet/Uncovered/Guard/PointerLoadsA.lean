import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.ChildArmSrc
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.ScanFacts
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.IndexLoop
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PipeLoad
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedProvenance

/-! # Pointer loads in the dispatcher `f_4011a0`

The 45 loads through a pointer or index register in `f_4011a0`. One statement per function of `Guard.loadResidue`; the module owns nothing else.

Every one is a lifted `exec` with precondition
`ForAllInputs (DataLoadPre p (fun s => AddrMode.addr am s (p + L)) w)` and an effect that writes no
memory, so the guard is "the `w` bytes at the address are readable" (`load_guard`). The shapes
differ only in where the base register points:

* `session` (21): `k(%rbx)`, `rbx = 0x44e040` (the session object, `Sub.Kept.Session.rbxRow`);
  the bytes lie in the gate BSS.
* `sessionIndex` (1): `0x328a(%rbx,%rcx)` with `rcx` a zero-extended word loaded at `0x4032e4`.
* `phaseR13` (4): `k(%r13)`, `r13 = Control.phaseSP + 0x1e8` (provenance table, `drawRegisters`).
* `phaseSlot` (9): `k(%rax)` with `rax` loaded from the phase-frame slot `0xc8(%rsp)`.
* `decoded` (3): `(%rax)`/`3(%rax)` with `rax` the CBOR string pointer at `0x140(%rsp)`.
* `derived` (2): `(%rax)` with `rax = rbx + 0x3050` (`0x4038b9`, the `lea` one step back) or the
  descriptor-closing loop's cursor (`0x403a17`).
* `scan` (5): byte/word scans through `rsi` (`0x4013fd`), `r8` (`0x402cc1`, `0x402ceb`), `r14`
  (`0x4030ec`, `0x4030f0`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-! ## Shapes -/

def loadsA_session : List Nat := [
  0x4011dc, 0x4011e6, 0x401347, 0x401dc5, 0x402c68, 0x403115, 0x4031cb, 0x40320e, 0x403297,
  0x4032e4, 0x403360, 0x4033ef, 0x4037c3, 0x4037e7, 0x40380b, 0x403910, 0x40398d, 0x403aa0,
  0x40444b, 0x40445e, 0x405db1]

def loadsA_sessionIndex : List Nat := [0x40331d]

def loadsA_phaseR13 : List Nat := [0x401561, 0x40156d, 0x401579, 0x40157d]

def loadsA_phaseSlot : List Nat := [
  0x4036b3, 0x4036b7, 0x4044c3, 0x4044e3, 0x4046a2, 0x404d08, 0x404d14, 0x404d20, 0x404d23]

def loadsA_decoded : List Nat := [0x402fa9, 0x402fb6, 0x403034]

def loadsA_derived : List Nat := [0x4038b9, 0x403a17]

def loadsA_scan : List Nat := [0x4013fd, 0x402cc1, 0x402ceb, 0x4030ec, 0x4030f0]

theorem loadsA_partition : ∀ pc ∈ loadResidue_4011a0,
    pc ∈ loadsA_session ∨ pc ∈ loadsA_sessionIndex ∨ pc ∈ loadsA_phaseR13 ∨
      pc ∈ loadsA_phaseSlot ∨ pc ∈ loadsA_decoded ∨ pc ∈ loadsA_derived ∨ pc ∈ loadsA_scan := by
  decide

/-! ## Loads whose base register the provenance table gives -/

private theorem loc_401561 : Control.locate 0x401561 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 33, 178, Img.Fn.f_4011a0.b33 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401561 : ResidueGuard 0x401561 :=
  residue_at (p := 0x401561) rfl loc_401561 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b33
    exact r.tableLoad rip frame k (reg := .r13) (lo := 0x447bb8) (hi := 0x447bb8)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40156d : Control.locate 0x40156d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 33, 180, Img.Fn.f_4011a0.b33 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40156d : ResidueGuard 0x40156d :=
  residue_at (p := 0x40156d) rfl loc_40156d fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b33
    exact r.tableLoad rip frame k (reg := .r13) (lo := 0x447bb8) (hi := 0x447bb8)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_401579 : Control.locate 0x401579 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 33, 182, Img.Fn.f_4011a0.b33 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401579 : ResidueGuard 0x401579 :=
  residue_at (p := 0x401579) rfl loc_401579 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b33
    exact r.tableLoad rip frame k (reg := .r13) (lo := 0x447bb8) (hi := 0x447bb8)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40157d : Control.locate 0x40157d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 33, 183, Img.Fn.f_4011a0.b33 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40157d : ResidueGuard 0x40157d :=
  residue_at (p := 0x40157d) rfl loc_40157d fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b33
    exact r.tableLoad rip frame k (reg := .r13) (lo := 0x447bb8) (hi := 0x447bb8)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4037c3 : Control.locate 0x4037c3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 176, 1468, Img.Fn.f_4011a0.b176 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4037c3 : ResidueGuard 0x4037c3 :=
  residue_at (p := 0x4037c3) rfl loc_4037c3 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b176
    exact r.tableLoad rip frame k (reg := .rbx) (lo := 0x44e040) (hi := 0x44e040)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4037e7 : Control.locate 0x4037e7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 179, 1475, Img.Fn.f_4011a0.b179 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4037e7 : ResidueGuard 0x4037e7 :=
  residue_at (p := 0x4037e7) rfl loc_4037e7 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b179
    exact r.tableLoad rip frame k (reg := .rbx) (lo := 0x44e040) (hi := 0x44e040)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40380b : Control.locate 0x40380b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 182, 1482, Img.Fn.f_4011a0.b182 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40380b : ResidueGuard 0x40380b :=
  residue_at (p := 0x40380b) rfl loc_40380b fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b182
    exact r.tableLoad rip frame k (reg := .rbx) (lo := 0x44e040) (hi := 0x44e040)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_403910 : Control.locate 0x403910 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 199, 1532, Img.Fn.f_4011a0.b199 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_403910 : ResidueGuard 0x403910 :=
  residue_at (p := 0x403910) rfl loc_403910 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b199
    exact r.tableLoad rip frame k (reg := .rbx) (lo := 0x44e040) (hi := 0x44e040)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_403aa0 : Control.locate 0x403aa0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 224, 1614, Img.Fn.f_4011a0.b224 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_403aa0 : ResidueGuard 0x403aa0 :=
  residue_at (p := 0x403aa0) rfl loc_403aa0 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b224
    exact r.tableLoad rip frame k (reg := .rbx) (lo := 0x44e040) (hi := 0x44e040)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

/-! ## `k(%rbx)` with `rbx` from `Session.rbxRow` at the successor -/

private theorem loc_4011dc : Control.locate 0x4011dc = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 2, 16, Img.Fn.f_4011a0.b2 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4011dc : ResidueGuard 0x4011dc :=
  residue_at (p := 0x4011dc) rfl loc_4011dc fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b2
    exact r.rbxLoad rip frame k (lo := 0x4011b4) (hi := 0x40122f) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_4011e6 : Control.locate 0x4011e6 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 2, 18, Img.Fn.f_4011a0.b2 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4011e6 : ResidueGuard 0x4011e6 :=
  residue_at (p := 0x4011e6) rfl loc_4011e6 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b2
    exact r.rbxLoad rip frame k (lo := 0x4011b4) (hi := 0x40122f) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_401347 : Control.locate 0x401347 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 19, 91, Img.Fn.f_4011a0.b19 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401347 : ResidueGuard 0x401347 :=
  residue_at (p := 0x401347) rfl loc_401347 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b19
    exact r.rbxLoad rip frame k (lo := 0x40133a) (hi := 0x4013a2) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_401dc5 : Control.locate 0x401dc5 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 45, 464, Img.Fn.f_4011a0.b45 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401dc5 : ResidueGuard 0x401dc5 :=
  residue_at (p := 0x401dc5) rfl loc_401dc5 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b45
    exact r.rbxLoad rip frame k (lo := 0x401dc5) (hi := 0x402bd1) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_402c68 : Control.locate 0x402c68 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 71, 968, Img.Fn.f_4011a0.b71 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_402c68 : ResidueGuard 0x402c68 :=
  residue_at (p := 0x402c68) rfl loc_402c68 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b71
    exact r.rbxLoad rip frame k (lo := 0x402bdf) (hi := 0x4030d6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_403115 : Control.locate 0x403115 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 118, 1173, Img.Fn.f_4011a0.b118 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_403115 : ResidueGuard 0x403115 :=
  residue_at (p := 0x403115) rfl loc_403115 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b118
    exact r.rbxLoad rip frame k (lo := 0x403111) (hi := 0x4032bb) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_4031cb : Control.locate 0x4031cb = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 125, 1202, Img.Fn.f_4011a0.b125 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4031cb : ResidueGuard 0x4031cb :=
  residue_at (p := 0x4031cb) rfl loc_4031cb fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b125
    exact r.rbxLoad rip frame k (lo := 0x403111) (hi := 0x4032bb) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_40320e : Control.locate 0x40320e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 131, 1217, Img.Fn.f_4011a0.b131 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40320e : ResidueGuard 0x40320e :=
  residue_at (p := 0x40320e) rfl loc_40320e fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b131
    exact r.rbxLoad rip frame k (lo := 0x403111) (hi := 0x4032bb) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_403297 : Control.locate 0x403297 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1238, Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_403297 : ResidueGuard 0x403297 :=
  residue_at (p := 0x403297) rfl loc_403297 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b133
    exact r.rbxLoad rip frame k (lo := 0x403111) (hi := 0x4032bb) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_4032e4 : Control.locate 0x4032e4 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 139, 1252, Img.Fn.f_4011a0.b139 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4032e4 : ResidueGuard 0x4032e4 :=
  residue_at (p := 0x4032e4) rfl loc_4032e4 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b139
    exact r.rbxLoad rip frame k (lo := 0x4032c7) (hi := 0x4033f6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_403360 : Control.locate 0x403360 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 144, 1281, Img.Fn.f_4011a0.b144 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_403360 : ResidueGuard 0x403360 :=
  residue_at (p := 0x403360) rfl loc_403360 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b144
    exact r.rbxLoad rip frame k (lo := 0x4032c7) (hi := 0x4033f6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_4033ef : Control.locate 0x4033ef = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 152, 1313, Img.Fn.f_4011a0.b152 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4033ef : ResidueGuard 0x4033ef :=
  residue_at (p := 0x4033ef) rfl loc_4033ef fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b152
    exact r.rbxLoad rip frame k (lo := 0x4032c7) (hi := 0x4033f6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => by rfl)

private theorem loc_40398d : Control.locate 0x40398d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 206, 1554, Img.Fn.f_4011a0.b206 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x3058(%rbx),%r15`, reached from the overflow branches `0x4036e3`–`0x40375b`
(`RunAfter.rbx_40398d`, the local row `clockRbx`). -/
theorem guard_40398d : ResidueGuard 0x40398d :=
  residue_at (p := 0x40398d) rfl loc_40398d fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b206
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x44e040) (hi := 0x44e040)
      (by rw [r.rbx_40398d (by rw [rip]; rfl)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_40444b : Control.locate 0x40444b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 234, 1996, Img.Fn.f_4011a0.b234 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movsxd 0x3040(%rbx),%rdi`, first instruction after `0x4037b3`’s jump to the child arm `0x404444`: PID 1 never gets here (`RunAfter.not_childArm`). -/
theorem guard_40444b : ResidueGuard 0x40444b :=
  residue_at (p := 0x40444b) rfl loc_40444b fun r rip _ _ _ =>
    (r.not_childArm (by rw [rip]; decide +kernel)).elim

private theorem loc_40445e : Control.locate 0x40445e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 235, 2000, Img.Fn.f_4011a0.b235 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movsxd 0x304c(%rbx),%r14`, in the child arm: PID 1 never gets here (`RunAfter.not_childArm`). -/
theorem guard_40445e : ResidueGuard 0x40445e :=
  residue_at (p := 0x40445e) rfl loc_40445e fun r rip _ _ _ =>
    (r.not_childArm (by rw [rip]; decide +kernel)).elim

private theorem loc_405db1 : Control.locate 0x405db1 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 317, 2983, Img.Fn.f_4011a0.b317 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movsxd 0x3054(%rbx),%rdi`, the child arm’s shared error exit (every step into it starts in the child arm): PID 1 never gets here (`RunAfter.not_childArm`). -/
theorem guard_405db1 : ResidueGuard 0x405db1 :=
  residue_at (p := 0x405db1) rfl loc_405db1 fun r rip _ _ _ =>
    (r.not_childArm (by rw [rip]; decide +kernel)).elim

theorem session_guard : ∀ pc ∈ loadsA_session, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_session, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guard_4011dc
  · exact guard_4011e6
  · exact guard_401347
  · exact guard_401dc5
  · exact guard_402c68
  · exact guard_403115
  · exact guard_4031cb
  · exact guard_40320e
  · exact guard_403297
  · exact guard_4032e4
  · exact guard_403360
  · exact guard_4033ef
  · exact guard_4037c3
  · exact guard_4037e7
  · exact guard_40380b
  · exact guard_403910
  · exact guard_40398d
  · exact guard_403aa0
  · exact guard_40444b
  · exact guard_40445e
  · exact guard_405db1

private theorem loc_40331d : Control.locate 0x40331d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 142, 1266, Img.Fn.f_4011a0.b142 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movzbl 0x328a(%rbx,%rcx),%esi` in the second formatting loop: `rbx = 0x44e040` and
`rcx ≤ r13 ≤ 0x3fe` (`RunAfter.idx_31d`, the loop invariant `idx_le`). -/
theorem guard_40331d : ResidueGuard 0x40331d :=
  residue_at (p := 0x40331d) rfl loc_40331d fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b142
    have v := r.idx_31d (by rw [rip]; rfl)
    exact r.idxLoad rip frame k v.1 v.2 (fun _ => by rfl)

/-- Shape `sessionIndex`. -/
theorem sessionIndex_guard : ∀ pc ∈ loadsA_sessionIndex, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_sessionIndex, List.mem_singleton] at mem
  subst mem
  exact guard_40331d

theorem phaseR13_guard : ∀ pc ∈ loadsA_phaseR13, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_phaseR13, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact guard_401561
  · exact guard_40156d
  · exact guard_401579
  · exact guard_40157d

/-! ## `k(%rax)` with `rax` the CONFIG pointer read from the spill `0xc8(%rsp)` -/

private theorem loc_4036b3 : Control.locate 0x4036b3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 162, 1418, Img.Fn.f_4011a0.b162 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x28(%rax),%r15` right after the CONFIG read (`RunAfter.rax_4036b3`). -/
theorem guard_4036b3 : ResidueGuard 0x4036b3 :=
  residue_at (p := 0x4036b3) rfl loc_4036b3 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b162
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e008) (hi := 0x44e008)
      (by rw [r.rax_4036b3 (by rw [rip]; rfl)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_4036b7 : Control.locate 0x4036b7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 162, 1419, Img.Fn.f_4011a0.b162 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x30(%rax),%rbp` (`RunAfter.rax_4036b7`, the local row `cfgRax`). -/
theorem guard_4036b7 : ResidueGuard 0x4036b7 :=
  residue_at (p := 0x4036b7) rfl loc_4036b7 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b162
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e008) (hi := 0x44e008)
      (by rw [r.rax_4036b7 (by rw [rip]; rfl)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_4044c3 : Control.locate 0x4044c3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 243, 2022, Img.Fn.f_4011a0.b243 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x18(%rax),%rdi` in the fork child’s arm: PID 1 never gets here (`RunAfter.not_childArm`). -/
theorem guard_4044c3 : ResidueGuard 0x4044c3 :=
  residue_at (p := 0x4044c3) rfl loc_4044c3 fun r rip _ _ _ =>
    (r.not_childArm (by rw [rip]; decide +kernel)).elim

private theorem loc_4044e3 : Control.locate 0x4044e3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 245, 2029, Img.Fn.f_4011a0.b245 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x20(%rax),%rdi` in the fork child’s arm: PID 1 never gets here (`RunAfter.not_childArm`). -/
theorem guard_4044e3 : ResidueGuard 0x4044e3 :=
  residue_at (p := 0x4044e3) rfl loc_4044e3 fun r rip _ _ _ =>
    (r.not_childArm (by rw [rip]; decide +kernel)).elim

private theorem loc_4046a2 : Control.locate 0x4046a2 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 257, 2086, Img.Fn.f_4011a0.b257 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x10(%rax),%rdi` in the fork child’s arm: PID 1 never gets here (`RunAfter.not_childArm`). -/
theorem guard_4046a2 : ResidueGuard 0x4046a2 :=
  residue_at (p := 0x4046a2) rfl loc_4046a2 fun r rip _ _ _ =>
    (r.not_childArm (by rw [rip]; decide +kernel)).elim

/-! ## `k(%rax)` with `rax = rbx + 0x30c1` (`RunAfter.rax_key`, the local row `keyRax`) -/

private theorem loc_404d08 : Control.locate 0x404d08 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 270, 2343, Img.Fn.f_4011a0.b270 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x18(%rax),%rcx`. -/
theorem guard_404d08 : ResidueGuard 0x404d08 :=
  residue_at (p := 0x404d08) rfl loc_404d08 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b270
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451101) (hi := 0x451101)
      (by rw [r.rax_key (by rw [rip]; decide)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_404d14 : Control.locate 0x404d14 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 270, 2345, Img.Fn.f_4011a0.b270 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x10(%rax),%rcx`. -/
theorem guard_404d14 : ResidueGuard 0x404d14 :=
  residue_at (p := 0x404d14) rfl loc_404d14 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b270
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451101) (hi := 0x451101)
      (by rw [r.rax_key (by rw [rip]; decide)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_404d20 : Control.locate 0x404d20 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 270, 2347, Img.Fn.f_4011a0.b270 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov (%rax),%rcx`. -/
theorem guard_404d20 : ResidueGuard 0x404d20 :=
  residue_at (p := 0x404d20) rfl loc_404d20 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b270
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451101) (hi := 0x451101)
      (by rw [r.rax_key (by rw [rip]; decide)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_404d23 : Control.locate 0x404d23 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 270, 2348, Img.Fn.f_4011a0.b270 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov 0x8(%rax),%rax`. -/
theorem guard_404d23 : ResidueGuard 0x404d23 :=
  residue_at (p := 0x404d23) rfl loc_404d23 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b270
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451101) (hi := 0x451101)
      (by rw [r.rax_key (by rw [rip]; decide)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

theorem phaseSlot_guard : ∀ pc ∈ loadsA_phaseSlot, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_phaseSlot, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guard_4036b3
  · exact guard_4036b7
  · exact guard_4044c3
  · exact guard_4044e3
  · exact guard_4046a2
  · exact guard_404d08
  · exact guard_404d14
  · exact guard_404d20
  · exact guard_404d23

/-! ## Shape `decoded`: the `tstr` key slices

`0x402fa9` (`xor (%rax),%r14`) and `0x402fb6` (`xor 0x3(%rax),%rcx`) read the 11-byte key
"Attestation", `0x403034` (`cmp %rcx,(%rax)`) the 8-byte key "document". `DecProv.slice_after`
puts `[rax, rax + n)` in the request buffer `[0x44e040, 0x451040)`. -/

private theorem loc_402fa9 : Control.locate 0x402fa9 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 99, 1108, Img.Fn.f_4011a0.b99 Img.place_f_4011a0⟩ := by
  kernel_rfl

private theorem decoded_402fa9 : ResidueGuard 0x402fa9 :=
  residue_at (p := 0x402fa9) rfl loc_402fa9 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b99
    have sl := DecProv.slice_after r (pc := 0x402fa9) (reg := .rax) (n := 11) (by decide)
      (by rw [rip]; rfl)
    unfold DecProv.InRequest at sl
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e040) (hi := 0x451040 - 11)
      ⟨sl.1, by omega⟩ (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_402fb6 : Control.locate 0x402fb6 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 99, 1110, Img.Fn.f_4011a0.b99 Img.place_f_4011a0⟩ := by
  kernel_rfl

private theorem decoded_402fb6 : ResidueGuard 0x402fb6 :=
  residue_at (p := 0x402fb6) rfl loc_402fb6 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b99
    have sl := DecProv.slice_after r (pc := 0x402fb6) (reg := .rax) (n := 11) (by decide)
      (by rw [rip]; rfl)
    unfold DecProv.InRequest at sl
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e040) (hi := 0x451040 - 11)
      ⟨sl.1, by omega⟩ (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_403034 : Control.locate 0x403034 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 106, 1129, Img.Fn.f_4011a0.b106 Img.place_f_4011a0⟩ := by
  kernel_rfl

private theorem decoded_403034 : ResidueGuard 0x403034 :=
  residue_at (p := 0x403034) rfl loc_403034 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b106
    have sl := DecProv.slice_after r (pc := 0x403034) (reg := .rax) (n := 8) (by decide)
      (by rw [rip]; rfl)
    unfold DecProv.InRequest at sl
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e040) (hi := 0x451040 - 8)
      ⟨sl.1, by omega⟩ (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem decoded_guard : ∀ pc ∈ loadsA_decoded, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_decoded, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact decoded_402fa9
  · exact decoded_402fb6
  · exact decoded_403034

/-! ## `(%rax)` with `rax` computed one step back -/

private theorem loc_4038b9 : Control.locate 0x4038b9 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 194, 1515, Img.Fn.f_4011a0.b194 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movsxd (%rax),%r15` after `lea 0x3050(%rbx),%rax` (`RunAfter.rax_4038b9`). -/
theorem guard_4038b9 : ResidueGuard 0x4038b9 :=
  residue_at (p := 0x4038b9) rfl loc_4038b9 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b194
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451090) (hi := 0x451090)
      (by rw [r.rax_4038b9 (by rw [rip]; rfl)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_403a17 : Control.locate 0x403a17 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 216, 1584, Img.Fn.f_4011a0.b216 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movslq (%rax),%rdi` in the pipe-close loop at `0x4039e0`: every way in keeps `rax`, a word of
`SESSION.pipes` (`0x451080 ≤ rax ≤ 0x451094`, `RunAfter.rax_a17`). -/
theorem guard_403a17 : ResidueGuard 0x403a17 :=
  residue_at (p := 0x403a17) rfl loc_403a17 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b216
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451080) (hi := 0x451094)
      (r.rax_a17 (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem derived_guard : ∀ pc ∈ loadsA_derived, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_derived, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact guard_4038b9
  · exact guard_403a17

/-! ## Scans through a pointer register -/

private theorem loc_4013fd : Control.locate 0x4013fd = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 28, 133, Img.Fn.f_4011a0.b28 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `mov (%rsi),%rax`: `rsi` is the CONFIG argument (`RunAfter.rsi_4013fd`). -/
theorem guard_4013fd : ResidueGuard 0x4013fd :=
  residue_at (p := 0x4013fd) rfl loc_4013fd fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b28
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x44e008) (hi := 0x44e008)
      (by rw [r.rsi_4013fd (by rw [rip]; rfl)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_4030ec : Control.locate 0x4030ec = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 116, 1164, Img.Fn.f_4011a0.b116 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movzwl (%r14),%ecx`: `r14 = rbx + 0x3088` (`RunAfter.r14_check`). -/
theorem guard_4030ec : ResidueGuard 0x4030ec :=
  residue_at (p := 0x4030ec) rfl loc_4030ec fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b116
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x4510c8) (hi := 0x4510c8)
      (by rw [r.r14_check (by rw [rip]; decide)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_4030f0 : Control.locate 0x4030f0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 116, 1165, Img.Fn.f_4011a0.b116 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movzbl 0x2(%r14),%edx` (`RunAfter.r14_check`). -/
theorem guard_4030f0 : ResidueGuard 0x4030f0 :=
  residue_at (p := 0x4030f0) rfl loc_4030f0 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b116
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x4510c8) (hi := 0x4510c8)
      (by rw [r.r14_check (by rw [rip]; decide)]; decide) (by decide +kernel) (fun _ => rfl)
      (fun _ => by rfl)

private theorem loc_402cc1 : Control.locate 0x402cc1 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 74, 988, Img.Fn.f_4011a0.b74 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movzbl (%r8),%r9d` in the first formatting loop, `r8 = rbx + 0x308a + rcx` with
`rcx + 2 ≤ 0x3fe` (`RunAfter.r8_cc1`). -/
theorem guard_402cc1 : ResidueGuard 0x402cc1 :=
  residue_at (p := 0x402cc1) rfl loc_402cc1 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b74
    exact r.regLoad rip frame k (reg := .r8) (lo := 0x4510ca) (hi := 0x4514c8)
      (r.r8_cc1 (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_402ceb : Control.locate 0x402ceb = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 75, 998, Img.Fn.f_4011a0.b75 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `movzbl (%r8),%r9d`, the loop's second byte, one past the first (`RunAfter.r8_ceb`). -/
theorem guard_402ceb : ResidueGuard 0x402ceb :=
  residue_at (p := 0x402ceb) rfl loc_402ceb fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b75
    exact r.regLoad rip frame k (reg := .r8) (lo := 0x4510ca) (hi := 0x4514c8)
      (r.r8_ceb (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem scan_guard : ∀ pc ∈ loadsA_scan, ResidueGuard pc := by
  intro pc mem
  simp only [loadsA_scan, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact guard_4013fd
  · exact guard_402cc1
  · exact guard_402ceb
  · exact guard_4030ec
  · exact guard_4030f0

theorem loadResidue_4011a0_guard : ∀ pc ∈ loadResidue_4011a0, ResidueGuard pc := by
  intro pc mem
  rcases loadsA_partition pc mem with m | m | m | m | m | m | m
  · exact session_guard pc m
  · exact sessionIndex_guard pc m
  · exact phaseR13_guard pc m
  · exact phaseSlot_guard pc m
  · exact decoded_guard pc m
  · exact derived_guard pc m
  · exact scan_guard pc m

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
