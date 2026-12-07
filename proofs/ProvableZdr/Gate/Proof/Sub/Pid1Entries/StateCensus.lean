import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateDefs

/-! # The state-byte census

The decidable half of `StateStep`: every store of the write census other than the four writers
(`writerPCs`), the loose PCs of the child slot (`Sub.Kept.slotLoosePCs`) and two more
(`stateExtraPCs`) misses the state byte `0x5510e0` by the engine's `writeOK`, one kernel check per
census region (a copy of `Sub/Kept/ChildSlotCensus.lean` with the state byte). The extra loose
stores are two lane clears of the child slot, `movq $0` through a pointer the provenance table
bounds only by the whole SESSION block: `0x40042e` (`0x18(%rbp)` in `Request::cleanup`) and
`0x4039a1` (`0x3058(%rbx)` in `gate_phase`'s failure lane). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Sub.Kept

/-- The state byte as the bytes of a row. -/
def stateRow : Row where
  anchors := []
  live := []
  bytes := [(0x5510e0, 0x5510e1)]

theorem stateRow_Q : stateRow.Q stateAddr :=
  ⟨(0x5510e0, 0x5510e1), by simp [stateRow], by decide, by decide⟩

/-- The loose stores of the state byte that are not loose for the child slot. -/
def stateExtraPCs : List Nat := [0x40042e, 0x4039a1]

/-- The census check of one store: a writer, a loose PC, or `writeOK`. -/
def stateStoreOK (row : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  writerPCs.contains row.1.toNat || slotLoosePCs.contains row.1.toNat ||
    stateExtraPCs.contains row.1.toNat || writeOK stateRow row.1.toNat row.2

set_option maxRecDepth 100000

theorem state_SpecialRows : WriteCensus.SpecialRows.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400000 : WriteCensus.W400000.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400014 : WriteCensus.W400014.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400047 : WriteCensus.W400047.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400083 : WriteCensus.W400083.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4000c0 : WriteCensus.W4000c0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4000e0 : WriteCensus.W4000e0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400100 : WriteCensus.W400100.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400120 : WriteCensus.W400120.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400140 : WriteCensus.W400140.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400160 : WriteCensus.W400160.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400180 : WriteCensus.W400180.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4001a0 : WriteCensus.W4001a0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4001c0 : WriteCensus.W4001c0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4001e0 : WriteCensus.W4001e0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400200 : WriteCensus.W400200.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400220 : WriteCensus.W400220.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400240 : WriteCensus.W400240.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400260 : WriteCensus.W400260.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400280 : WriteCensus.W400280.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4002a0 : WriteCensus.W4002a0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4002c0 : WriteCensus.W4002c0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4002e0 : WriteCensus.W4002e0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400310 : WriteCensus.W400310.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400330 : WriteCensus.W400330.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400350 : WriteCensus.W400350.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400370 : WriteCensus.W400370.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400390 : WriteCensus.W400390.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4003b0 : WriteCensus.W4003b0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4003d0 : WriteCensus.W4003d0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4003f0 : WriteCensus.W4003f0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400400 : WriteCensus.W400400.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400510 : WriteCensus.W400510.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400560 : WriteCensus.W400560.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4005f0 : WriteCensus.W4005f0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400980P0 : WriteCensus.W400980P0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400980P1 : WriteCensus.W400980P1.entries.all stateStoreOK = true := by decide +kernel
theorem state_W400980P2 : WriteCensus.W400980P2.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P00 : WriteCensus.W4011a0P00.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P01 : WriteCensus.W4011a0P01.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P02 : WriteCensus.W4011a0P02.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P03 : WriteCensus.W4011a0P03.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P04 : WriteCensus.W4011a0P04.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P05 : WriteCensus.W4011a0P05.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P06 : WriteCensus.W4011a0P06.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P07 : WriteCensus.W4011a0P07.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P08 : WriteCensus.W4011a0P08.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P09 : WriteCensus.W4011a0P09.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P10 : WriteCensus.W4011a0P10.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P11 : WriteCensus.W4011a0P11.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P12 : WriteCensus.W4011a0P12.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P13 : WriteCensus.W4011a0P13.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P14 : WriteCensus.W4011a0P14.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P15 : WriteCensus.W4011a0P15.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P16 : WriteCensus.W4011a0P16.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P17 : WriteCensus.W4011a0P17.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P18 : WriteCensus.W4011a0P18.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P19 : WriteCensus.W4011a0P19.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4011a0P20 : WriteCensus.W4011a0P20.entries.all stateStoreOK = true := by decide +kernel
theorem state_W405e1f : WriteCensus.W405e1f.entries.all stateStoreOK = true := by decide +kernel
theorem state_W405e30 : WriteCensus.W405e30.entries.all stateStoreOK = true := by decide +kernel
theorem state_W405e40 : WriteCensus.W405e40.entries.all stateStoreOK = true := by decide +kernel
theorem state_W405e49 : WriteCensus.W405e49.entries.all stateStoreOK = true := by decide +kernel
theorem state_W405e60 : WriteCensus.W405e60.entries.all stateStoreOK = true := by decide +kernel
theorem state_W405e70 : WriteCensus.W405e70.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406010 : WriteCensus.W406010.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406060 : WriteCensus.W406060.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4062b0 : WriteCensus.W4062b0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406310 : WriteCensus.W406310.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4063b0 : WriteCensus.W4063b0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406410 : WriteCensus.W406410.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406520 : WriteCensus.W406520.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406578 : WriteCensus.W406578.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406580 : WriteCensus.W406580.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4065d0 : WriteCensus.W4065d0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4066d0 : WriteCensus.W4066d0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406720 : WriteCensus.W406720.entries.all stateStoreOK = true := by decide +kernel
theorem state_W4067f0 : WriteCensus.W4067f0.entries.all stateStoreOK = true := by decide +kernel
theorem state_W406820 : WriteCensus.W406820.entries.all stateStoreOK = true := by decide +kernel

/-- Every other store of the write census misses the state byte by `writeOK`. -/
theorem state_writes_ok : WriteCensus.All.allEntries.all stateStoreOK = true := by
  rw [WriteCensus.All.allEntries, List.all_flatten]
  simp only [WriteCensus.All.allRegions, List.all_cons, List.all_nil, Bool.and_true,
    state_SpecialRows, state_W400000, state_W400014, state_W400047, state_W400083, state_W4000c0, state_W4000e0, state_W400100, state_W400120, state_W400140, state_W400160, state_W400180, state_W4001a0, state_W4001c0, state_W4001e0, state_W400200, state_W400220, state_W400240, state_W400260, state_W400280, state_W4002a0, state_W4002c0, state_W4002e0, state_W400310, state_W400330, state_W400350, state_W400370, state_W400390, state_W4003b0, state_W4003d0, state_W4003f0, state_W400400, state_W400510, state_W400560, state_W4005f0, state_W400980P0, state_W400980P1, state_W400980P2, state_W4011a0P00, state_W4011a0P01, state_W4011a0P02, state_W4011a0P03, state_W4011a0P04, state_W4011a0P05, state_W4011a0P06, state_W4011a0P07, state_W4011a0P08, state_W4011a0P09, state_W4011a0P10, state_W4011a0P11, state_W4011a0P12, state_W4011a0P13, state_W4011a0P14, state_W4011a0P15, state_W4011a0P16, state_W4011a0P17, state_W4011a0P18, state_W4011a0P19, state_W4011a0P20, state_W405e1f, state_W405e30, state_W405e40, state_W405e49, state_W405e60, state_W405e70, state_W406010, state_W406060, state_W4062b0, state_W406310, state_W4063b0, state_W406410, state_W406520, state_W406578, state_W406580, state_W4065d0, state_W4066d0, state_W406720, state_W4067f0, state_W406820]

end ProvableZdr.Gate.Proof.Pid1Entries.State
