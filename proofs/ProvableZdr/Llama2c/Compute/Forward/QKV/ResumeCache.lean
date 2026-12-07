import ProvableZdr.Llama2c.Compute.Forward.QKV.Resume

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

theorem cacheSP (v m) : word (cacheArgs v m) 4=word v 4 := by simp [word,cacheArgs]
theorem cacheKey (v m) : word (cacheArgs v m) 5=memLoad m (model v m+216) 64 := by
  unfold word cacheArgs; rw [Vector.getElem_set_self]; rfl
theorem cacheModel (v m) : Cache.model (cacheArgs v m) m=model v m := by unfold Cache.model model; rw [cacheSP]

theorem resumeCache {v a m n layer pos file q scale W} (p : Before v m layer pos file q scale)
    (c : CacheInput v m layer pos file q scale) (lock : Across v m layer file q scale W)
    (f : KeptBytes m n W) (r : Addresses v a m n layer file q scale) (dim : word a 12=4096) (df : a[22]=v[22]) :
    CacheInput a n layer pos file q scale ∧ Cache.Addresses (cacheArgs v m) (cacheArgs a n) m n layer pos ∧
      toHeadsWrites a n layer pos file q scale=toHeadsWrites v m layer pos file q scale := by
  have buf := buffers_after p.query lock.protect f r
  have key := congrArg Rope.Rotation.Buffers.k buf
  have sp := (cacheSP a n).trans (r.sp.trans (cacheSP v m).symm)
  have rotated : rotatedWrites a n layer file q scale=rotatedWrites v m layer file q scale := by
    unfold rotatedWrites; rw [r.writes,buf]
  obtain ⟨b,s,i,addr⟩ := Cache.preserve c.buffers c.settings c.selection f lock.cache sp
    ((cacheKey a n).trans (key.trans (cacheKey v m).symm)) (by simp [word,cacheArgs])
    (by simpa [word,cacheArgs] using dim) (by simpa [cacheArgs] using df)
  refine ⟨⟨b,s,i,⟨?_,?_⟩,?_,?_⟩,addr,?_⟩
  · intro off bits mem; rw [sp,rotated]; exact c.stable.stack _ _ mem
  · rw [addr.model,rotated]; exact c.stable.model
  · rw [r.sp,addr.frame]; exact c.descriptor
  · rw [r.sp,addr.frame]; exact c.offset
  · unfold toHeadsWrites; rw [rotated,addr.frame]

theorem HeadInputs.before {v a w m k n layer pos file q scale W}
    (h : HeadInputs a w k n layer pos) (c : CacheInput v m layer pos file q scale)
    (lock : Across v m layer file q scale W) (f : KeptBytes m k W)
    (r : Addresses v a m k layer file q scale) (addr : Cache.Addresses (cacheArgs v m) (cacheArgs a k) m k layer pos)
    (residual : word a 14=word v 14) (df : a[22]=v[22]) (ctrl : savedControls a=savedControls v) :
    HeadInputs v w m n layer pos := by
  refine ⟨h.sp.trans r.sp,h.width,h.bytes,h.cursor,r.sp ▸ h.count,r.sp ▸ h.group,r.sp ▸ h.dim,
    r.sp ▸ h.residual.trans residual,r.sp ▸ h.cacheLayer,h.position,h.model.trans r.model,
    r.sp ▸ h.desc.trans r.desc,r.sp ▸ h.offset,?_,?_,?_,h.df.trans df,h.controls.trans ctrl⟩
  · intro j hj; rw [h.keys j hj,addr.key]
  · intro j hj; rw [h.values j hj,addr.row]
  · intro off bits fit
    apply (h.fields off bits fit).trans
    rw [r.model,← cacheModel v m]
    exact lock.cache.model.field f c.buffers.origin.injective c.buffers.origin.model fit

end ProvableZdr.Llama2c.Compute.Forward.QKV
