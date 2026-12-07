import ProvableZdr.Llama2c.BuildTokenizer.EncodeSequence
import ProvableZdr.Llama2c.BuildTokenizer.EncodeFallback

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop

def pushId (m : KernelData) (base count : BitVec 64) (i id : Nat) :=
  memStore (memStore m count (BitVec.ofNat 32 (i+1))) (Assistant.cell base i) (BitVec.ofNat 32 id)

theorem Stored.appendId {m base count ids} (st : Stored m base count ids) (id : Nat) (cap : ids.length<1152)
    (wc : Writable Img.image.code m count 4) (wa : Writable Img.image.code m base 4608)
    (sep : Apart m count 4 base 4608) (inj : AllInjective m) :
    Stored (pushId m base count ids.length id) base count (ids++[id]) := by
  let i := ids.length
  let pos := Assistant.cell base i
  let mid := memStore m count (BitVec.ofNat 32 (i+1))
  have loc (j : Nat) (hj : j<1152) : (Assistant.cell base j).toNat=base.toNat+4*j :=
    toNat_add_ofNat wa.1 (by omega : 4*j<4608)
  have p : pos.toNat=base.toNat+4*i := loc i cap
  have slot : Writable Img.image.code m pos 4 := wa.sub (by omega) (by dsimp only [i] at *; omega)
  have split : Apart m count 4 pos 4 := sep.sub wa.1 (by omega) (by dsimp only [i] at *; omega)
  have a := KeptBytes.store m count (BitVec.ofNat 32 (i+1))
  have b := KeptBytes.store mid pos (BitVec.ofNat 32 id)
  have all_ := a.trans b
  refine ⟨all_.readable st.read,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]
    exact (b.load wc.1 (fun r hr => List.mem_singleton.mp hr ▸ Apart.of_space' a.space split)).trans
      (memLoad_memStore_kernel Img.image.code m count (by decide) (by decide) _ wc)
  · intro j hj
    by_cases before : j<ids.length
    · rw [List.getElem_append_left before]
      have cj := loc j (by omega)
      have low : (Assistant.cell base j).toNat+4≤LinuxUserProofs.Memory.userLimit := by have := wa.1; omega
      apply Eq.trans (all_.load (n:=32) low ?_) (st.cells j before)
      intro r hr
      rcases List.mem_cons.mp hr with rfl|last
      · exact (sep.sub wa.1 (by omega) (by omega)).symm
      · obtain rfl := List.mem_singleton.mp last
        exact inj.apart low slot.1 (.inl (by change (Assistant.cell base j).toNat+4≤pos.toNat; dsimp only [i] at *; omega))
    · simp only [List.length_append,List.length_singleton] at hj
      obtain rfl : j=ids.length := by omega
      simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
      exact memLoad_memStore_kernel Img.image.code mid pos (by decide) (by decide) (BitVec.ofNat 32 id) (a.writable slot)

/-- The first append uses ECX and RDX prepared by the lookup continuation.
    All subsequent unrolled sites reload the count and compute the cell address.
    Either way the exact post-store list gains the unsigned byte plus three. -/
theorem Stored.fallback {m base count ids v} (st : Stored m base count ids) (a : ByteSite) (byte : UInt8)
    (cap : ids.length<1152) (rc : word v 14=count) (rb : word v 5=base)
    (firstCount : a=.first → (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (firstDest : a=.first → word v 2=Assistant.cell base ids.length)
    (src : memLoad m (a.source v) 8=byte.toBitVec)
    (wc : Writable Img.image.code m count 4) (wa : Writable Img.image.code m base 4608)
    (sep : Apart m count 4 base 4608) (inj : AllInjective m) :
    Stored (a.store v m) base count (ids++[byte.toNat+3]) := by
  have ext : (BitVec.ofNat 32 ids.length).signExtend 64=BitVec.ofNat 64 ids.length := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
    · apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
      rw [BitVec.toNat_ofNat]; omega
  have addr : base+(BitVec.ofNat 64 ids.length <<< 2)=Assistant.cell base ids.length := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,←BitVec.ofNat_mul,Nat.mul_comm]; rfl
  have value : byte.toBitVec.setWidth 32+3#32=BitVec.ofNat 32 (byte.toNat+3) := by
    rw [BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth,UInt8.toNat_toBitVec,BitVec.toNat_ofNat]
  have next : (BitVec.ofNat 64 ids.length+1#64).setWidth 32=BitVec.ofNat 32 (ids.length+1) := by
    change ((BitVec.ofNat 64 ids.length+BitVec.ofNat 64 1).setWidth 32)=_
    rw [←BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have eq : a.store v m=pushId m base count ids.length (byte.toNat+3) := by
    unfold ByteSite.store pushId
    rw [src,value]
    cases a <;> simp only [ByteSite.count,ByteSite.dest,rc,rb,st.number,ext,addr,next]
    rw [firstCount rfl,firstDest rfl]
  exact eq ▸ st.appendId _ cap wc wa sep inj

end ProvableZdr.Llama2c.BuildTokenizer.Encode
