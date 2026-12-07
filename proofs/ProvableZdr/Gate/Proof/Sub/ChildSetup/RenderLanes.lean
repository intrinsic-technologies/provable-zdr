import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderByteOps

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census

theorem evenLoad : Advance 0x402cc1 := by
  format_start
  obtain ⟨atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cc1 to 0x402cc5 at j
  have bound := lengthBound (off := 0) full (by decide)
  have addr : (s.regValue .r8).toNat = 0x4510c8 + (2+j) := by
    rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have result := firstFormatLoad (j := j) inv sel run old.input (by omega) addr (.inl pc)
  format_keep

theorem evenSave : Advance 0x402cc5 := by
  format_start
  obtain ⟨val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cc5 to 0x402cc8 at j
  have result := copyByte (target := .r10) val eff.writes
  format_keep

theorem evenCompareLF : Advance 0x402cc8 := by
  format_start
  obtain ⟨copied,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cc8 to 0x402ccc at j
  have result := compareLF val eff.flags.2.2.2.1
  format_keep

theorem evenReplaceLF : Advance 0x402ccc := by
  format_start
  obtain ⟨flag,copied,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402ccc to 0x402cd0 at j
  have result := replaceLF blank val flag eff.writes
  format_keep

theorem evenCompareNUL : Advance 0x402cd0 := by
  format_start
  obtain ⟨copied,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cd0 to 0x402cd3 at j
  have result := compareNUL copied eff.flags.2.2.2.1
  format_keep

theorem evenReplaceNUL : Advance 0x402cd3 := by
  format_start
  obtain ⟨flag,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cd3 to 0x402cd7 at j
  have result := replaceNUL blank val flag eff.writes
  format_keep

theorem oddLoad : Advance 0x402ceb := by
  format_start
  obtain ⟨atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402ceb to 0x402cef at j
  have bound := lengthBound (off := 0) full (by decide)
  have addr : (s.regValue .r8).toNat = 0x4510c8 + (2+(j+1)) := by
    rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have result := firstFormatLoad (j := (j+1)) inv sel run old.input (by omega) addr (.inr pc)
  format_keep

theorem oddSave : Advance 0x402cef := by
  format_start
  obtain ⟨val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cef to 0x402cf2 at j
  have result := copyByte (target := .r10) val eff.writes
  format_keep

theorem oddCompareLF : Advance 0x402cf2 := by
  format_start
  obtain ⟨copied,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cf2 to 0x402cf6 at j
  have result := compareLF val eff.flags.2.2.2.1
  format_keep

theorem oddReplaceLF : Advance 0x402cf6 := by
  format_start
  obtain ⟨flag,copied,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cf6 to 0x402cfa at j
  have result := replaceLF blank val flag eff.writes
  format_keep

theorem oddCompareNUL : Advance 0x402cfa := by
  format_start
  obtain ⟨copied,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cfa to 0x402cfd at j
  have result := compareNUL copied eff.flags.2.2.2.1
  format_keep

theorem oddReplaceNUL : Advance 0x402cfd := by
  format_start
  obtain ⟨flag,val,atByte,ax,dx,si,blank,cx,_⟩ := facts
  format_pure F4011a0P06.row402cfd to 0x402d01 at j
  have result := replaceNUL blank val flag eff.writes
  format_keep

theorem userLoad : Advance 0x40331d := by
  format_start
  obtain ⟨ax,blank,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row40331d to 0x403325 at j
  have bound := lengthBound (off := 512) full (by decide)
  have idx : (s.regValue .rcx).toNat = j := by rw [cx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have result := secondFormatLoad inv src sel run old.input full (by omega) pc
  rw [idx] at result
  format_keep

theorem userSave : Advance 0x403325 := by
  format_start
  obtain ⟨val,ax,blank,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row403325 to 0x403327 at j
  have result := copyByte (target := .rdi) val eff.writes
  format_keep

theorem userCompareLF : Advance 0x403327 := by
  format_start
  obtain ⟨copied,val,ax,blank,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row403327 to 0x40332b at j
  have result := compareLF val eff.flags.2.2.2.1
  format_keep

theorem userReplaceLF : Advance 0x40332b := by
  format_start
  obtain ⟨flag,copied,val,ax,blank,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row40332b to 0x40332e at j
  have result := replaceLF blank val flag eff.writes
  format_keep

theorem userCompareNUL : Advance 0x40332e := by
  format_start
  obtain ⟨copied,val,ax,blank,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row40332e to 0x403331 at j
  have result := compareNUL copied eff.flags.2.2.2.1
  format_keep

theorem userReplaceNUL : Advance 0x403331 := by
  format_start
  obtain ⟨flag,val,ax,blank,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row403331 to 0x403334 at j
  have result := replaceNUL blank val flag eff.writes
  format_keep

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
