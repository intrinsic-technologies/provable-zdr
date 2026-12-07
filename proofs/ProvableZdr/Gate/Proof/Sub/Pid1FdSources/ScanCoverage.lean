import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanProgram

/-! # Incoming census edges of the three pipe descriptor scans -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open Pid1Entries (intoOk)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem block0 : [SpecialRows.entries,F400000.entries,F400014.entries,F400047.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block1 : [F400083.entries,F4000c0.entries,F4000e0.entries,F400100.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block2 : [F400120.entries,F400140.entries,F400160.entries,F400180.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block3 : [F4001a0.entries,F4001c0.entries,F4001e0.entries,F400200.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block4 : [F400220.entries,F400240.entries,F400260.entries,F400280.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block5 : [F4002a0.entries,F4002c0.entries,F4002e0.entries,F400310.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block6 : [F400330.entries,F400350.entries,F400370.entries,F400390.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block7 : [F4003b0.entries,F4003d0.entries,F4003f0.entries,F400400.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block8 : [F400510.entries,F400560.entries,F4005f0.entries,F400980P0.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block9 : [F400980P1.entries,F400980P2.entries,F4011a0P00.entries,F4011a0P01.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block10 : [F4011a0P02.entries,F4011a0P03.entries,F4011a0P04.entries,F4011a0P05.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block11 : [F4011a0P06.entries,F4011a0P07.entries,F4011a0P08.entries,F4011a0P09.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block12 : [F4011a0P10.entries,F4011a0P11.entries,F4011a0P12.entries,F4011a0P13.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block13 : [F4011a0P14.entries,F4011a0P15.entries,F4011a0P16.entries,F4011a0P17.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block14 : [F4011a0P18.entries,F4011a0P19.entries,F4011a0P20.entries,F405e1f.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block15 : [F405e30.entries,F405e40.entries,F405e49.entries,F405e60.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block16 : [F405e70.entries,F406010.entries,F406060.entries,F4062b0.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block17 : [F406310.entries,F4063b0.entries,F406410.entries,F406520.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block18 : [F406578.entries,F406580.entries,F4065d0.entries,F4066d0.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel
private theorem block19 : [F406720.entries,F4067f0.entries,F406820.entries].all (fun rows => rows.all (intoOk sources nodes)) = true := by decide +kernel

theorem sweep : All.allEntries.all (intoOk sources nodes) = true := by
  rw [All.allEntries,List.all_flatten]
  change ([SpecialRows.entries,F400000.entries,F400014.entries,F400047.entries] ++ [F400083.entries,F4000c0.entries,F4000e0.entries,F400100.entries] ++ [F400120.entries,F400140.entries,F400160.entries,F400180.entries] ++ [F4001a0.entries,F4001c0.entries,F4001e0.entries,F400200.entries] ++ [F400220.entries,F400240.entries,F400260.entries,F400280.entries] ++ [F4002a0.entries,F4002c0.entries,F4002e0.entries,F400310.entries] ++ [F400330.entries,F400350.entries,F400370.entries,F400390.entries] ++ [F4003b0.entries,F4003d0.entries,F4003f0.entries,F400400.entries] ++ [F400510.entries,F400560.entries,F4005f0.entries,F400980P0.entries] ++ [F400980P1.entries,F400980P2.entries,F4011a0P00.entries,F4011a0P01.entries] ++ [F4011a0P02.entries,F4011a0P03.entries,F4011a0P04.entries,F4011a0P05.entries] ++ [F4011a0P06.entries,F4011a0P07.entries,F4011a0P08.entries,F4011a0P09.entries] ++ [F4011a0P10.entries,F4011a0P11.entries,F4011a0P12.entries,F4011a0P13.entries] ++ [F4011a0P14.entries,F4011a0P15.entries,F4011a0P16.entries,F4011a0P17.entries] ++ [F4011a0P18.entries,F4011a0P19.entries,F4011a0P20.entries,F405e1f.entries] ++ [F405e30.entries,F405e40.entries,F405e49.entries,F405e60.entries] ++ [F405e70.entries,F406010.entries,F406060.entries,F4062b0.entries] ++ [F406310.entries,F4063b0.entries,F406410.entries,F406520.entries] ++ [F406578.entries,F406580.entries,F4065d0.entries,F4066d0.entries] ++ [F406720.entries,F4067f0.entries,F406820.entries]).all _ = true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,Bool.and_self]

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
