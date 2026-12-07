import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # The CHILD-byte census

The decidable half of `ChildByteStep`: every store of the write census other than
the CHILD writer `0x404444` and `gate_stop`'s zeroing scrub `0x4000a7` misses PID 1's CHILD byte
`0x44e000` by the engine's `writeOK`, one kernel check per census region. Unlike `ACTIVE` and the
child slot, the byte lies below every table object of the session, so no store is loose. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- The CHILD byte as the bytes of a row. -/
def childByteRow : Row where
  anchors := []
  live := []
  bytes := [(0x44e000, 0x44e001)]

theorem childByteRow_Q : childByteRow.Q 0x44e000 :=
  ⟨(0x44e000, 0x44e001), by simp [childByteRow], by decide, by decide⟩

/-- The census check of one store: the writer, the scrub, or `writeOK`. -/
def byteStoreOK (row : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  row.1 == 0x404444 || row.1 == 0x4000a7 || writeOK childByteRow row.1.toNat row.2

set_option maxRecDepth 100000

theorem byte_SpecialRows : WriteCensus.SpecialRows.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400000 : WriteCensus.W400000.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400014 : WriteCensus.W400014.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400047 : WriteCensus.W400047.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400083 : WriteCensus.W400083.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4000c0 : WriteCensus.W4000c0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4000e0 : WriteCensus.W4000e0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400100 : WriteCensus.W400100.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400120 : WriteCensus.W400120.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400140 : WriteCensus.W400140.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400160 : WriteCensus.W400160.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400180 : WriteCensus.W400180.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4001a0 : WriteCensus.W4001a0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4001c0 : WriteCensus.W4001c0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4001e0 : WriteCensus.W4001e0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400200 : WriteCensus.W400200.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400220 : WriteCensus.W400220.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400240 : WriteCensus.W400240.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400260 : WriteCensus.W400260.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400280 : WriteCensus.W400280.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4002a0 : WriteCensus.W4002a0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4002c0 : WriteCensus.W4002c0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4002e0 : WriteCensus.W4002e0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400310 : WriteCensus.W400310.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400330 : WriteCensus.W400330.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400350 : WriteCensus.W400350.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400370 : WriteCensus.W400370.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400390 : WriteCensus.W400390.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4003b0 : WriteCensus.W4003b0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4003d0 : WriteCensus.W4003d0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4003f0 : WriteCensus.W4003f0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400400 : WriteCensus.W400400.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400510 : WriteCensus.W400510.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400560 : WriteCensus.W400560.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4005f0 : WriteCensus.W4005f0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400980P0 : WriteCensus.W400980P0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400980P1 : WriteCensus.W400980P1.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W400980P2 : WriteCensus.W400980P2.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P00 : WriteCensus.W4011a0P00.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P01 : WriteCensus.W4011a0P01.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P02 : WriteCensus.W4011a0P02.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P03 : WriteCensus.W4011a0P03.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P04 : WriteCensus.W4011a0P04.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P05 : WriteCensus.W4011a0P05.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P06 : WriteCensus.W4011a0P06.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P07 : WriteCensus.W4011a0P07.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P08 : WriteCensus.W4011a0P08.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P09 : WriteCensus.W4011a0P09.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P10 : WriteCensus.W4011a0P10.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P11 : WriteCensus.W4011a0P11.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P12 : WriteCensus.W4011a0P12.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P13 : WriteCensus.W4011a0P13.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P14 : WriteCensus.W4011a0P14.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P15 : WriteCensus.W4011a0P15.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P16 : WriteCensus.W4011a0P16.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P17 : WriteCensus.W4011a0P17.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P18 : WriteCensus.W4011a0P18.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P19 : WriteCensus.W4011a0P19.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4011a0P20 : WriteCensus.W4011a0P20.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W405e1f : WriteCensus.W405e1f.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W405e30 : WriteCensus.W405e30.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W405e40 : WriteCensus.W405e40.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W405e49 : WriteCensus.W405e49.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W405e60 : WriteCensus.W405e60.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W405e70 : WriteCensus.W405e70.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406010 : WriteCensus.W406010.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406060 : WriteCensus.W406060.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4062b0 : WriteCensus.W4062b0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406310 : WriteCensus.W406310.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4063b0 : WriteCensus.W4063b0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406410 : WriteCensus.W406410.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406520 : WriteCensus.W406520.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406578 : WriteCensus.W406578.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406580 : WriteCensus.W406580.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4065d0 : WriteCensus.W4065d0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4066d0 : WriteCensus.W4066d0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406720 : WriteCensus.W406720.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W4067f0 : WriteCensus.W4067f0.entries.all byteStoreOK = true := by decide +kernel
theorem byte_W406820 : WriteCensus.W406820.entries.all byteStoreOK = true := by decide +kernel

/-- Every other store of the write census misses the CHILD byte by `writeOK`. -/
theorem byte_writes_ok : WriteCensus.All.allEntries.all byteStoreOK = true := by
  rw [WriteCensus.All.allEntries, List.all_flatten]
  simp only [WriteCensus.All.allRegions, List.all_cons, List.all_nil, Bool.and_true,
    byte_SpecialRows, byte_W400000, byte_W400014, byte_W400047, byte_W400083, byte_W4000c0, byte_W4000e0, byte_W400100, byte_W400120, byte_W400140, byte_W400160, byte_W400180, byte_W4001a0, byte_W4001c0, byte_W4001e0, byte_W400200, byte_W400220, byte_W400240, byte_W400260, byte_W400280, byte_W4002a0, byte_W4002c0, byte_W4002e0, byte_W400310, byte_W400330, byte_W400350, byte_W400370, byte_W400390, byte_W4003b0, byte_W4003d0, byte_W4003f0, byte_W400400, byte_W400510, byte_W400560, byte_W4005f0, byte_W400980P0, byte_W400980P1, byte_W400980P2, byte_W4011a0P00, byte_W4011a0P01, byte_W4011a0P02, byte_W4011a0P03, byte_W4011a0P04, byte_W4011a0P05, byte_W4011a0P06, byte_W4011a0P07, byte_W4011a0P08, byte_W4011a0P09, byte_W4011a0P10, byte_W4011a0P11, byte_W4011a0P12, byte_W4011a0P13, byte_W4011a0P14, byte_W4011a0P15, byte_W4011a0P16, byte_W4011a0P17, byte_W4011a0P18, byte_W4011a0P19, byte_W4011a0P20, byte_W405e1f, byte_W405e30, byte_W405e40, byte_W405e49, byte_W405e60, byte_W405e70, byte_W406010, byte_W406060, byte_W4062b0, byte_W406310, byte_W4063b0, byte_W406410, byte_W406520, byte_W406578, byte_W406580, byte_W4065d0, byte_W4066d0, byte_W406720, byte_W4067f0, byte_W406820]

end Sub.Kept
end ProvableZdr.Gate.Proof
