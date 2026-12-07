import ProvableZdr.Llama2c.Musl.Stdio.FreadAdvance

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The FILE already holds the complete item requested by read_checkpoint
or build_tokenizer. The endpoints are ordered, so the unsigned subtraction
in the machine gives the ordinary number of available bytes. -/
structure Fits (c : Call) : Prop where
  ordered : (first c).toNat ≤ (last c).toNat
  bytes : (size c).toNat ≤ (last c).toNat - (first c).toNat

theorem Fits.count {c} (f : Fits c) : takeCount c = size c := by
  apply BitVec.eq_of_toNat_eq
  rw [takeCount,clipped_length,Nat.min_eq_right]
  have ordered := f.ordered
  have enough := f.bytes
  bv_omega

def bufferedSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Entry c ∧ c.Returnable ∧ Layout c m ∧ v[22].get 1 = 0 ∧ Fits c
  post c o := c.Returns o ∧ word o.values 0 = 1 ∧ Buffered c o.store ∧
    field o.store (fp c) 8 64 = first c+size c ∧ ∀ i < (size c).toNat,
      memByte o.store (dst c+BitVec.ofNat 64 i) = memByte c.mem (first c+BitVec.ofNat 64 i)

/-- A fully buffered one-item fread executes without a syscall and returns
one. It copies each requested byte, advances rpos by the item size, and
restores the caller's System V frame. -/
theorem buffered_contract : SatisfiesWithin image "fread" bufferedSpec (fun c => 4*(size c).toNat+71) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,entry,ret,layout,df,fits⟩
  have nonempty : first c ≠ last c := by
    intro eq
    have enough := fits.bytes
    rw [eq,Nat.sub_self] at enough
    exact entry.positive (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero enough))
  obtain ⟨t,v,k,start,path,regs,result⟩ := bufferedPrefix entry ret layout df nonempty
  have noBytes : word v 3 = 0 := by rw [regs.remaining,fits.count,BitVec.sub_self]; rfl
  obtain ⟨o,finish,abi,value,store,_⟩ := complete result.exitFrame regs.sp regs.ctrl noBytes
    (result.frame.readable (layout.read .flag)) result.unlocked
  have count := fits.count
  refine ⟨t,o,start,(path.exec finish).mono ?_,abi,value.trans regs.items,store ▸ result,?_,?_⟩
  · rw [count]; dsimp only; unfold Memcpy.bound; omega
  · rw [store,result.pos,count]
  · rw [store,←count]; exact result.bytes

end ProvableZdr.Llama2c.Musl.Stdio.Fread
