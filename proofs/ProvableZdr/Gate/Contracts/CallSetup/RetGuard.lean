import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

structure RetGuardRow where
  pc : BitVec 64
  gate : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000
  opcode : ReleasePC.reached pc.toNat = true ∧ Qemu.image.byte (0x23000 + (pc.toNat-0x400000)) = 0xc3
  pre : ∀ {s}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
    ForAllInputs (DataRetPre s.RIP) (attemptState s i.bits)

local macro "ret_field " proof:term "," depth:num : term => do
  let mut out := proof
  for _ in [:depth.getNat] do out ← `(($out).2)
  `((($out).1 rfl).1)

private def row (pc : BitVec 64) (loc : Control.Location)
    (gate : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000)
    (opcode : ReleasePC.reached pc.toNat = true ∧ Qemu.image.byte (0x23000 + (pc.toNat-0x400000)) = 0xc3)
    (placed : Control.locate pc = some loc)
    (node : ∀ s, Control.guards pc s loc.body → ForAllInputs (DataRetPre pc) s) : RetGuardRow :=
  ⟨pc,gate,opcode,by
    intro s gate atPC i
    have g := gate.pre (loc := loc) (atPC.symm ▸ placed) i
    rw [atPC] at g ⊢
    exact node _ g⟩

local macro "ret_row " pc:num "," fn:term "," place:term "," block:num "," idx:num "," body:term "," depth:num : term =>
  `(row $pc ⟨⟨$fn,$place⟩,$block,$idx,($body $place)⟩
      (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by intro s proof; exact ret_field proof,$depth))

/-- All 57 RET instructions in the measured lift, with their executable
opcode and the per-instruction kernel RET guard. -/
noncomputable def retGuardRows : List RetGuardRow := [
  ret_row 0x400046,Img.Fn.f_400014.fn,Img.place_f_400014,4,13,Img.Fn.f_400014.b4,4,
  ret_row 0x400082,Img.Fn.f_400047.fn,Img.place_f_400047,6,13,Img.Fn.f_400047.b6,2,
  ret_row 0x4000d0,Img.Fn.f_4000c0.fn,Img.place_f_4000c0,2,5,Img.Fn.f_4000c0.b2,2,
  ret_row 0x4000f8,Img.Fn.f_4000e0.fn,Img.place_f_4000e0,2,7,Img.Fn.f_4000e0.b2,2,
  ret_row 0x400117,Img.Fn.f_400100.fn,Img.place_f_400100,2,7,Img.Fn.f_400100.b2,2,
  ret_row 0x400138,Img.Fn.f_400120.fn,Img.place_f_400120,2,8,Img.Fn.f_400120.b2,2,
  ret_row 0x400157,Img.Fn.f_400140.fn,Img.place_f_400140,2,7,Img.Fn.f_400140.b2,2,
  ret_row 0x400170,Img.Fn.f_400160.fn,Img.place_f_400160,2,5,Img.Fn.f_400160.b2,2,
  ret_row 0x400192,Img.Fn.f_400180.fn,Img.place_f_400180,2,6,Img.Fn.f_400180.b2,2,
  ret_row 0x4001b6,Img.Fn.f_4001a0.fn,Img.place_f_4001a0,2,8,Img.Fn.f_4001a0.b2,2,
  ret_row 0x4001dc,Img.Fn.f_4001c0.fn,Img.place_f_4001c0,2,8,Img.Fn.f_4001c0.b2,2,
  ret_row 0x4001f5,Img.Fn.f_4001e0.fn,Img.place_f_4001e0,2,6,Img.Fn.f_4001e0.b2,2,
  ret_row 0x400216,Img.Fn.f_400200.fn,Img.place_f_400200,2,8,Img.Fn.f_400200.b2,2,
  ret_row 0x400234,Img.Fn.f_400220.fn,Img.place_f_400220,2,7,Img.Fn.f_400220.b2,2,
  ret_row 0x400257,Img.Fn.f_400240.fn,Img.place_f_400240,2,6,Img.Fn.f_400240.b2,2,
  ret_row 0x400272,Img.Fn.f_400260.fn,Img.place_f_400260,2,6,Img.Fn.f_400260.b2,2,
  ret_row 0x400297,Img.Fn.f_400280.fn,Img.place_f_400280,2,7,Img.Fn.f_400280.b2,2,
  ret_row 0x4002b0,Img.Fn.f_4002a0.fn,Img.place_f_4002a0,2,5,Img.Fn.f_4002a0.b2,2,
  ret_row 0x4002d0,Img.Fn.f_4002c0.fn,Img.place_f_4002c0,2,5,Img.Fn.f_4002c0.b2,2,
  ret_row 0x400308,Img.Fn.f_4002e0.fn,Img.place_f_4002e0,2,8,Img.Fn.f_4002e0.b2,2,
  ret_row 0x40032a,Img.Fn.f_400310.fn,Img.place_f_400310,2,8,Img.Fn.f_400310.b2,2,
  ret_row 0x40034b,Img.Fn.f_400330.fn,Img.place_f_400330,2,8,Img.Fn.f_400330.b2,2,
  ret_row 0x400369,Img.Fn.f_400350.fn,Img.place_f_400350,2,8,Img.Fn.f_400350.b2,2,
  ret_row 0x400388,Img.Fn.f_400370.fn,Img.place_f_400370,2,5,Img.Fn.f_400370.b2,2,
  ret_row 0x4003a8,Img.Fn.f_400390.fn,Img.place_f_400390,2,5,Img.Fn.f_400390.b2,2,
  ret_row 0x4003c8,Img.Fn.f_4003b0.fn,Img.place_f_4003b0,2,5,Img.Fn.f_4003b0.b2,2,
  ret_row 0x4003e8,Img.Fn.f_4003d0.fn,Img.place_f_4003d0,2,5,Img.Fn.f_4003d0.b2,2,
  ret_row 0x400509,Img.Fn.f_400400.fn,Img.place_f_400400,20,88,Img.Fn.f_400400.b20,26,
  ret_row 0x40055b,Img.Fn.f_400510.fn,Img.place_f_400510,5,21,Img.Fn.f_400510.b5,12,
  ret_row 0x4005db,Img.Fn.f_400560.fn,Img.place_f_400560,11,34,Img.Fn.f_400560.b11,10,
  ret_row 0x4005e5,Img.Fn.f_400560.fn,Img.place_f_400560,12,39,Img.Fn.f_400560.b12,12,
  ret_row 0x4008e5,Img.Fn.f_4005f0.fn,Img.place_f_4005f0,28,138,Img.Fn.f_4005f0.b28,2,
  ret_row 0x4009b4,Img.Fn.f_400980.fn,Img.place_f_400980,4,21,Img.Fn.f_400980.b4,22,
  ret_row 0x4057f5,Img.Fn.f_4011a0.fn,Img.place_f_4011a0,296,2746,Img.Fn.f_4011a0.b296,22,
  ret_row 0x405fee,Img.Fn.f_405e70.fn,Img.place_f_405e70,32,106,Img.Fn.f_405e70.b32,14,
  ret_row 0x40602e,Img.Fn.f_406010.fn,Img.place_f_406010,1,8,Img.Fn.f_406010.b1,4,
  ret_row 0x40604a,Img.Fn.f_406010.fn,Img.place_f_406010,4,18,Img.Fn.f_406010.b4,7,
  ret_row 0x4060bd,Img.Fn.f_406060.fn,Img.place_f_406060,8,31,Img.Fn.f_406060.b8,14,
  ret_row 0x4062f6,Img.Fn.f_4062b0.fn,Img.place_f_4062b0,7,22,Img.Fn.f_4062b0.b7,10,
  ret_row 0x406304,Img.Fn.f_4062b0.fn,Img.place_f_4062b0,8,28,Img.Fn.f_4062b0.b8,11,
  ret_row 0x40635f,Img.Fn.f_406310.fn,Img.place_f_406310,7,24,Img.Fn.f_406310.b7,11,
  ret_row 0x40639b,Img.Fn.f_406310.fn,Img.place_f_406310,12,45,Img.Fn.f_406310.b12,15,
  ret_row 0x406407,Img.Fn.f_4063b0.fn,Img.place_f_4063b0,7,32,Img.Fn.f_4063b0.b7,16,
  ret_row 0x406426,Img.Fn.f_406410.fn,Img.place_f_406410,2,7,Img.Fn.f_406410.b2,4,
  ret_row 0x4064a1,Img.Fn.f_406410.fn,Img.place_f_406410,13,43,Img.Fn.f_406410.b13,2,
  ret_row 0x4064e4,Img.Fn.f_406410.fn,Img.place_f_406410,19,65,Img.Fn.f_406410.b19,4,
  ret_row 0x40650e,Img.Fn.f_406410.fn,Img.place_f_406410,21,78,Img.Fn.f_406410.b21,4,
  ret_row 0x406577,Img.Fn.f_406520.fn,Img.place_f_406520,7,32,Img.Fn.f_406520.b7,16,
  ret_row 0x4065b0,Img.Fn.f_406580.fn,Img.place_f_406580,3,14,Img.Fn.f_406580.b3,4,
  ret_row 0x4065d5,Img.Fn.f_4065d0.fn,Img.place_f_4065d0,1,2,Img.Fn.f_4065d0.b1,2,
  ret_row 0x4066c6,Img.Fn.f_4065d0.fn,Img.place_f_4065d0,2,63,Img.Fn.f_4065d0.b2,62,
  ret_row 0x406714,Img.Fn.f_4066d0.fn,Img.place_f_4066d0,6,20,Img.Fn.f_4066d0.b6,4,
  ret_row 0x4067ef,Img.Fn.f_406720.fn,Img.place_f_406720,18,73,Img.Fn.f_406720.b18,19,
  ret_row 0x40681e,Img.Fn.f_4067f0.fn,Img.place_f_4067f0,6,15,Img.Fn.f_4067f0.b6,2,
  ret_row 0x4068fd,Img.Fn.f_406820.fn,Img.place_f_406820,17,58,Img.Fn.f_406820.b17,6,
  ret_row 0x406983,Img.Fn.f_406820.fn,Img.place_f_406820,32,107,Img.Fn.f_406820.b32,4,
  ret_row 0x40698e,Img.Fn.f_406820.fn,Img.place_f_406820,36,111,Img.Fn.f_406820.b36,2]

/-- The source RET guard ensures the current, eight-byte stack-top read
is accessible and its value is a user address before caller identification. -/
theorem release_ret_guard {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : s.RIP ∈ retGuardRows.map RetGuardRow.pc) (i : StepInputs) :
    Readable s.external (stackPtr s) 8 ∧ (stackTop s).toNat < LinuxUserProofs.Memory.userLimit := by
  obtain ⟨row,_,pc⟩ := List.mem_map.mp site
  have gate := m.gateAt active (pc ▸ row.gate.1) (pc ▸ row.gate.2)
  exact (forAllInputs_dataRetPre (s := attemptState s i.bits) (p := s.RIP) rfl).mp
    (row.pre gate pc.symm i)

end ProvableZdr.Gate.Proof.CallSetup
