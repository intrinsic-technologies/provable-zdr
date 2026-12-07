import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Branch

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

def query (v : Regs) : BitVec 64 := word v 14 + (word v 13 <<< 2)
def key (v : Regs) : BitVec 64 := word v 5 + (word v 13 <<< 2)

private theorem halves {m a} (r : Readable m a 8) : Readable m a 4 ∧ Readable m (a+4) 4 := by
  have eq : (a+4).toNat = a.toNat+4 := toNat_add_ofNat r.1 (by decide : 4 < 8)
  exact ⟨r.sub (by omega) (by omega),r.sub (by omega) (by omega)⟩

private theorem readQuery (v : Regs) (m : KernelData) (mx : MxcsrMasked v) (r : Readable m (query v) 8) :
    ∃ w, StepsLe Img.image (counts 37).length (block 37 (b37 Img.place_forward) v m)
      (block 38 (b38 Img.place_forward) w m) ∧ Keep v w := by
  obtain ⟨r0,r4⟩ := halves r
  unfold query word at r0 r4
  unfold MxcsrMasked at mx
  obtain ⟨w,step,keep⟩ : ∃ w, (block 37 (b37 Img.place_forward) v m).blockStep Img.image =
      .next (block 38 (b38 Img.place_forward) w m) ∧ Keep v w := by
    unfold block
    rw [Thread.blockStep_enter Pair.lookup,b37_eval]
    try extract_lets
    simp only [r0,r4,mx,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func Pair.lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    scalar_keep_regs v
  exact ⟨w,StepsLe.blockAt Pair.lookup step (by decide : max 1 (counts 37).length ≤ (counts 37).length),keep⟩

/-- One 64-bit store writes the rotated Q pair. After that write, block 38 reads both K
lanes and stores the rotated K pair, preserving every byte outside those two cells. -/
private theorem writeBoth (v : Regs) (m : KernelData) (mx : MxcsrMasked v)
    (q : Writable Img.image.code m (query v) 8) (kr : Readable m (key v) 8) (kw : Writable Img.image.code m (key v) 8) :
    ∃ w n, StepsLe Img.image (counts 38).length (block 38 (b38 Img.place_forward) v m)
      (block 39 (b39 Img.place_forward) w n) ∧ Keep v w ∧ KeptBytes m n [(query v,8),(key v,8)] := by
  let x := movlpStoreSpec (Value.get 128 v[24])
  let mid := memStore m (query v) x
  have fr : KeptBytes m mid [(query v,8)] := KeptBytes.store m _ x
  obtain ⟨r0,r4⟩ := halves kr
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨w,y,step,keep⟩ : ∃ (w : Regs) (y : BitVec 64), (block 38 (b38 Img.place_forward) v m).blockStep Img.image =
      .next (block 39 (b39 Img.place_forward) w (memStore mid (key v) y)) ∧ Keep v w := by
    unfold block
    rw [Thread.blockStep_enter Pair.lookup,b38_eval]
    dsimp only [mid,query,key,word,x] at q r0 r4 kw
    simp only [readable_memStore_iff,writable_memStore_iff]
    try extract_lets
    simp only [q,r0,r4,kw,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func Pair.lookup]
    refine ⟨?_,?_,?move,?_⟩
    case move => rfl
    scalar_keep_regs v
  exact ⟨w,_,StepsLe.blockAt Pair.lookup step (by decide : max 1 (counts 38).length ≤ (counts 38).length),keep,fr.trans (KeptBytes.store mid _ y)⟩

theorem storePair (v : Regs) (m : KernelData) (mx : MxcsrMasked v)
    (qr : Readable m (query v) 8) (qw : Writable Img.image.code m (query v) 8)
    (kr : Readable m (key v) 8) (kw : Writable Img.image.code m (key v) 8) :
    ∃ w n, StepsLe Img.image ((counts 37).length+(counts 38).length) (block 37 (b37 Img.place_forward) v m)
      (block 39 (b39 Img.place_forward) w n) ∧ Keep v w ∧ KeptBytes m n [(query v,8),(key v,8)] := by
  obtain ⟨u,enter,keep⟩ := readQuery v m mx qr
  have qs : query u = query v := by unfold query word; rw [keep.2.2.2.2.2.1,keep.2.2.2.2.1]
  have ks : key u = key v := by unfold key word; rw [keep.2.2.1,keep.2.2.2.2.1]
  obtain ⟨w,n,steps,saved,frame⟩ := writeBoth u m (MxcsrMasked.of_saved keep.2.2.2.2.2.2.2 mx)
    (qs ▸ qw) (ks ▸ kr) (ks ▸ kw)
  rw [qs,ks] at frame
  exact ⟨w,n,enter.trans steps,keep.trans saved,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
