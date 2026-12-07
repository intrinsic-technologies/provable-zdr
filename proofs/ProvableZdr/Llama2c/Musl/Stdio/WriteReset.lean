import ProvableZdr.Llama2c.Musl.Stdio.WriteFileFields
import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem lanes (last pos : Ptr) :
    (Towrite.writePair last pos).extractLsb' 0 64=last ∧ (Towrite.writePair last pos).extractLsb' 64 64=pos := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb',Towrite.writePair,punpcklSpec,getLsbD_ofLanes _ _ (by omega)]
    simp [hk,lane,movdSpec,show k/64=0 by omega,show k%64=k by omega,show k<128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb',Towrite.writePair,punpcklSpec,getLsbD_ofLanes _ _ (by omega)]
    simp [hk,lane,movdSpec,show (64+k)/64=1 by omega,show (64+k)%64=k by omega,show 64+k<128 by omega]
    intro _; omega

structure Reset (m : KernelData) (p first last : Ptr) : Prop where
  base : field m p 56 64=first
  pos : field m p 40 64=first
  end_ : field m p 32 64=last

private theorem reset {m p first last} (acc : FileAccess m p) (v : BitVec 128)
    (lo : v.extractLsb' 0 64=last) (hi : v.extractLsb' 64 64=first) :
    Reset (memStore (memStore m (p+56) first) (p+32) v) p first last := by
  let prior := memStore m (p+56) first
  have written := KeptBytes.store m (p+56) first
  have pair := written.writable (acc.writeAt 32 16 (by decide) (by decide))
  have whole := memLoad_memStore_kernel code m (p+56) (by decide) (by decide) first (acc.writeAt 56 8 (by decide) (by decide))
  have left := Mallocng.load_store128 v pair 0 (by decide)
  have right := Mallocng.load_store128 v pair 8 (by decide)
  have a : p+BitVec.ofNat 64 32+BitVec.ofNat 64 0=p+32 := by bv_omega
  have b : p+BitVec.ofNat 64 32+BitVec.ofNat 64 8=p+40 := by bv_omega
  rw [a] at left; rw [b] at right
  refine ⟨?_,right.trans hi,left.trans lo⟩
  exact (memLoad_memStore_apart_kernel prior v (acc.readAt 56 8 (by decide) (by decide)).1
    (Apart.of_space' written.space (acc.apartAt 56 8 32 16 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))))).trans whole

theorem resetWindow {m p} (acc : FileAccess m p) (first last : Ptr) :
    Reset (memStore (memStore m (p+56) first) (p+32) (Towrite.writePair last first)) p first last :=
  reset acc (Towrite.writePair last first) (lanes last first).1 (lanes last first).2

theorem completedReset {c m} (acc : FileAccess m (file c)) :
    Reset (completed c m) (file c) (field m (file c) 88 64) (field m (file c) 96 64+field m (file c) 88 64) := by
  let first := field m (file c) 88 64
  let last := field m (file c) 96 64+first
  exact resetWindow acc first last

theorem failedReset {c m} (acc : FileAccess m (file c)) : Reset (failed c m) (file c) 0 0 := by
  let mark := KeptBytes.store m (file c) (memLoad m (file c) 32 ||| 32)
  exact reset (fileAccessOfSpace acc mark.space) 0 rfl rfl

/-- Both accepted writev outcomes leave zero bytes pending in the FILE. -/
theorem Post.drained {a o rs} (post : Post a o rs) (ready : Ready a) :
    field o.store (file a.caller) 40 64=field o.store (file a.caller) 56 64 := by
  have entry := (post.boundary ready).2.1
  obtain ⟨before,_,id,_,k,resumed,v,_,cur,phase,_,effect,restore,_,_,back⟩ := post
  obtain ⟨m,fr,_,_,store⟩ := back.store
  have view : Memory.space m=Memory.space a.caller.mem := fr.space.trans (back.frame.space.symm.trans entry)
  have acc := fileAccessOfSpace ready.input.access view
  rw [store]; split
  · exact (failedReset acc).pos.trans (failedReset acc).base.symm
  · exact (completedReset acc).pos.trans (completedReset acc).base.symm

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
