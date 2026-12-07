import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs

/-! # The child-slot census

The decidable half of `ChildSlotStep` (`ChildSlot.lean`): every store of the write census other
than the eight writers and `slotLoosePCs` misses `ACTIVE` (`0x44e001`) and the child slot
(`[0x451098, 0x4510a0)`) by the engine's `writeOK`, one kernel check per census region, and every
crypto call site runs on a stack below `ACTIVE`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- The child-slot bytes as the bytes of a row. -/
def childSlotRow : Row where
  anchors := []
  live := []
  bytes := [(0x44e001, 0x44e002), (0x451098, 0x4510a0)]

theorem childSlotRow_Q {a : Nat} (addr : Sub.MTruncate.ChildSlotAddress a) : childSlotRow.Q a := by
  rcases addr with rfl | ⟨lo, hi⟩
  · exact ⟨(0x44e001, 0x44e002), by simp [childSlotRow], by decide, by decide⟩
  · exact ⟨(0x451098, 0x4510a0), by simp [childSlotRow], lo, hi⟩

/-- The gate PCs (not writers) whose store `writeOK` does not bound away from the slot. -/
def slotLoosePCs : List Nat :=
  [0x406704, 0x406709, 0x40670f, 0x406807, 0x406813, 0x40681c, 0x400487, 0x400699,
   0x400dda, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d,
   0x400eef, 0x400f07, 0x400f0a, 0x400f0e, 0x400f12, 0x400f16, 0x400f1a, 0x400f1e, 0x400f22,
   0x40101c, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043, 0x401047, 0x40104b, 0x40104f,
   0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
   0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
   0x4010d8, 0x4010ff, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e,
   0x401132, 0x401270, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297,
   0x40129b, 0x4012c5, 0x4012d9, 0x4012e7, 0x4013c0, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db,
   0x4013df, 0x4013e3, 0x4013e7, 0x4013eb, 0x402976, 0x40297d, 0x402984, 0x40298b, 0x402992,
   0x402999, 0x4029a0, 0x4029a7, 0x4029ae, 0x4029b5, 0x4029bc, 0x4029c3, 0x4029ca, 0x4029d1,
   0x4029d8, 0x4029df, 0x4029e6, 0x4029ed, 0x4029f4, 0x4029fb, 0x402a02, 0x402a09, 0x402a10,
   0x402a17, 0x402a1e, 0x402a25, 0x402a2c, 0x402a33, 0x402a3a, 0x402a41, 0x402a48, 0x402a4f,
   0x402a6f, 0x402a76, 0x402a7d, 0x402a84, 0x402a90, 0x402a9c, 0x402aa8, 0x402ab5, 0x402ac2,
   0x402acf, 0x402adc, 0x402ae9, 0x402af6, 0x402b06, 0x402b16, 0x402b25, 0x402b34, 0x402b43,
   0x402b52, 0x402b5e, 0x402b6a, 0x402b76, 0x402b82, 0x402b8e, 0x402b95, 0x402b9c, 0x402ba3,
   0x402baa, 0x402bb0, 0x402bb6, 0x402bbc, 0x402bc3, 0x402bca, 0x402bd1, 0x402c02, 0x402d4b,
   0x402d52, 0x402d61, 0x402d70, 0x402d77, 0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9,
   0x4030be, 0x4030c3, 0x4030c8, 0x403216, 0x403227, 0x40322e, 0x403235, 0x40323c, 0x403243,
   0x40324a, 0x403251, 0x403258, 0x40325f, 0x403266, 0x40326d, 0x403274, 0x40327b, 0x403282,
   0x403289, 0x403290, 0x40329e, 0x4032bb, 0x4033f6, 0x403a1a]

/-- The census check of one store: a writer, a loose PC, or `writeOK`. -/
def slotStoreOK (row : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  Sub.MTruncate.childSlotWriterPCs.contains row.1 || slotLoosePCs.contains row.1.toNat ||
    writeOK childSlotRow row.1.toNat row.2

set_option maxRecDepth 100000

theorem slot_SpecialRows : WriteCensus.SpecialRows.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400000 : WriteCensus.W400000.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400014 : WriteCensus.W400014.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400047 : WriteCensus.W400047.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400083 : WriteCensus.W400083.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4000c0 : WriteCensus.W4000c0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4000e0 : WriteCensus.W4000e0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400100 : WriteCensus.W400100.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400120 : WriteCensus.W400120.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400140 : WriteCensus.W400140.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400160 : WriteCensus.W400160.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400180 : WriteCensus.W400180.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4001a0 : WriteCensus.W4001a0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4001c0 : WriteCensus.W4001c0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4001e0 : WriteCensus.W4001e0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400200 : WriteCensus.W400200.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400220 : WriteCensus.W400220.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400240 : WriteCensus.W400240.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400260 : WriteCensus.W400260.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400280 : WriteCensus.W400280.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4002a0 : WriteCensus.W4002a0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4002c0 : WriteCensus.W4002c0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4002e0 : WriteCensus.W4002e0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400310 : WriteCensus.W400310.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400330 : WriteCensus.W400330.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400350 : WriteCensus.W400350.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400370 : WriteCensus.W400370.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400390 : WriteCensus.W400390.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4003b0 : WriteCensus.W4003b0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4003d0 : WriteCensus.W4003d0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4003f0 : WriteCensus.W4003f0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400400 : WriteCensus.W400400.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400510 : WriteCensus.W400510.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400560 : WriteCensus.W400560.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4005f0 : WriteCensus.W4005f0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400980P0 : WriteCensus.W400980P0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400980P1 : WriteCensus.W400980P1.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W400980P2 : WriteCensus.W400980P2.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P00 : WriteCensus.W4011a0P00.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P01 : WriteCensus.W4011a0P01.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P02 : WriteCensus.W4011a0P02.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P03 : WriteCensus.W4011a0P03.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P04 : WriteCensus.W4011a0P04.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P05 : WriteCensus.W4011a0P05.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P06 : WriteCensus.W4011a0P06.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P07 : WriteCensus.W4011a0P07.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P08 : WriteCensus.W4011a0P08.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P09 : WriteCensus.W4011a0P09.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P10 : WriteCensus.W4011a0P10.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P11 : WriteCensus.W4011a0P11.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P12 : WriteCensus.W4011a0P12.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P13 : WriteCensus.W4011a0P13.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P14 : WriteCensus.W4011a0P14.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P15 : WriteCensus.W4011a0P15.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P16 : WriteCensus.W4011a0P16.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P17 : WriteCensus.W4011a0P17.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P18 : WriteCensus.W4011a0P18.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P19 : WriteCensus.W4011a0P19.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4011a0P20 : WriteCensus.W4011a0P20.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W405e1f : WriteCensus.W405e1f.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W405e30 : WriteCensus.W405e30.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W405e40 : WriteCensus.W405e40.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W405e49 : WriteCensus.W405e49.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W405e60 : WriteCensus.W405e60.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W405e70 : WriteCensus.W405e70.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406010 : WriteCensus.W406010.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406060 : WriteCensus.W406060.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4062b0 : WriteCensus.W4062b0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406310 : WriteCensus.W406310.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4063b0 : WriteCensus.W4063b0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406410 : WriteCensus.W406410.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406520 : WriteCensus.W406520.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406578 : WriteCensus.W406578.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406580 : WriteCensus.W406580.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4065d0 : WriteCensus.W4065d0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4066d0 : WriteCensus.W4066d0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406720 : WriteCensus.W406720.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W4067f0 : WriteCensus.W4067f0.entries.all slotStoreOK = true := by decide +kernel
theorem slot_W406820 : WriteCensus.W406820.entries.all slotStoreOK = true := by decide +kernel

/-- Every other store of the write census misses the slot by `writeOK`. -/
theorem slot_writes_ok : WriteCensus.All.allEntries.all slotStoreOK = true := by
  rw [WriteCensus.All.allEntries, List.all_flatten]
  simp only [WriteCensus.All.allRegions, List.all_cons, List.all_nil, Bool.and_true,
    slot_SpecialRows, slot_W400000, slot_W400014, slot_W400047, slot_W400083, slot_W4000c0, slot_W4000e0, slot_W400100, slot_W400120, slot_W400140, slot_W400160, slot_W400180, slot_W4001a0, slot_W4001c0, slot_W4001e0, slot_W400200, slot_W400220, slot_W400240, slot_W400260, slot_W400280, slot_W4002a0, slot_W4002c0, slot_W4002e0, slot_W400310, slot_W400330, slot_W400350, slot_W400370, slot_W400390, slot_W4003b0, slot_W4003d0, slot_W4003f0, slot_W400400, slot_W400510, slot_W400560, slot_W4005f0, slot_W400980P0, slot_W400980P1, slot_W400980P2, slot_W4011a0P00, slot_W4011a0P01, slot_W4011a0P02, slot_W4011a0P03, slot_W4011a0P04, slot_W4011a0P05, slot_W4011a0P06, slot_W4011a0P07, slot_W4011a0P08, slot_W4011a0P09, slot_W4011a0P10, slot_W4011a0P11, slot_W4011a0P12, slot_W4011a0P13, slot_W4011a0P14, slot_W4011a0P15, slot_W4011a0P16, slot_W4011a0P17, slot_W4011a0P18, slot_W4011a0P19, slot_W4011a0P20, slot_W405e1f, slot_W405e30, slot_W405e40, slot_W405e49, slot_W405e60, slot_W405e70, slot_W406010, slot_W406060, slot_W4062b0, slot_W406310, slot_W4063b0, slot_W406410, slot_W406520, slot_W406578, slot_W406580, slot_W4065d0, slot_W4066d0, slot_W406720, slot_W4067f0, slot_W406820]

/-- Every crypto call site runs on a stack below `ACTIVE`. -/
theorem crypto_rsp_below : ReleasePC.cryptoCalls.all (fun row =>
    match Sub.Pid1Stack.rspRange row.1 with
    | some (_, hi) => decide (hi ≤ 0x44e001)
    | none => false) = true := by
  decide +kernel

end Sub.Kept
end ProvableZdr.Gate.Proof
