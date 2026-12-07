import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderRules

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census

private theorem storedLow (b : UInt8) : UInt8.ofNat ((byteWord b).setWidth 8).toNat = b := by simp [byteWord]

private theorem Holds.put {pc dst req j k s u addr b} (old : Holds pc req j s) (store : PutByte s u addr b)
    (slot : addr = 0x447bb0 + (point pc req j).count) (low : addr < 0x4510c8)
    (byte : (lines req)[(point pc req j).count]! = b)
    (size : (point dst req k).count = (point pc req j).count + 1)
    (guard : (point dst req k).guard) (cpu : satisfies u (point dst req k).facts) : Holds dst req k u := by
  refine ⟨old.input.of_put store low,?_,guard,cpu⟩
  rw [size]
  exact old.output.extend (slot ▸ store) byte

set_option hygiene false in
local macro "format_store " row:term " to " dst:num : tactic => `(tactic|
  (have eff := (WriteCensus.fastStepExactBacking $row inv.endpoint.refined.machine sel pc run).1
   have dest : u.RIP = word $dst := eff.rip
   rw [dest]
   change ∃ k, Holds $dst req k u
   refine ⟨j,old.put store ?_ ?_ ?_ rfl guard ?_⟩
   · first | rfl | (simp only [point]; omega)
   · omega
   · simpa only [point, storedLow] using next
   simp only [point, satisfies]
   format_keep))

theorem evenStore : Advance 0x402cd7 := by
  format_start
  obtain ⟨value,atByte,ax,dx,si,di,cx,_⟩ := facts
  have bound := lengthBound (off := 0) full (by decide)
  have idx : (s.regValue .rcx).toNat = j := by rw [cx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have store := firstFieldStore inv src sel run (.inl pc)
  simp only [pc,show word 0x402cd7 = 0x402cd7 from rfl,ite_true,idx,Nat.add_zero,value] at store
  have next := firstOutputByte guard
  format_store F4011a0P06.row402cd7 to 0x402cdf

theorem oddStore : Advance 0x402d01 := by
  format_start
  obtain ⟨value,atByte,ax,dx,si,di,cx,_⟩ := facts
  have bound := lengthBound (off := 0) full (by decide)
  have idx : (s.regValue .rcx).toNat = j := by rw [cx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have store := firstFieldStore inv src sel run (.inr pc)
  simp only [pc,show word 0x402d01 ≠ 0x402cd7 by decide,ite_false,idx,value] at store
  have next := firstOutputByte guard
  format_store F4011a0P06.row402d01 to 0x402d09

theorem userStore : Advance 0x403334 := by
  format_start
  obtain ⟨value,ax,dx,cx,r13,_⟩ := facts
  have ba := lengthBound (off := 0) full (by decide)
  have bb := lengthBound (off := 512) full (by decide)
  have idx : (s.regValue .r13).toNat = lengthAt req 0 + 1 + j := by rw [r13,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have store := secondFieldStore inv src sel run (.inr (.inl pc))
  simp only [pc,show word 0x403334 = 0x403334 from rfl,ite_true,idx,value] at store
  have next := secondOutputByte guard
  format_store F4011a0P08.row403334 to 0x40333c

theorem storeFirstLF : Advance 0x4032d8 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  have ba := lengthBound (off := 0) full (by decide)
  have idx : (s.regValue .r13).toNat = lengthAt req 0 := by rw [r13,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have store := secondFieldStore inv src sel run (.inl pc)
  simp only [pc,show word 0x4032d8 ≠ 0x403334 by decide,ite_false,idx] at store
  have next := firstOutputLF req
  format_store F4011a0P08.row4032d8 to 0x4032e1

theorem storeFinalLF : Advance 0x403354 := by
  format_start
  obtain ⟨r13,_⟩ := facts
  have ba := lengthBound (off := 0) full (by decide)
  have bb := lengthBound (off := 512) full (by decide)
  have idx : (s.regValue .r13).toNat = lengthAt req 0 + 1 + lengthAt req 512 := by
    rw [r13,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have store := secondFieldStore inv src sel run (.inr (.inr pc))
  simp only [pc,show word 0x403354 ≠ 0x403334 by decide,ite_false,idx] at store
  have next := secondOutputLF req
  format_store F4011a0P08.row403354 to 0x40335d

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
