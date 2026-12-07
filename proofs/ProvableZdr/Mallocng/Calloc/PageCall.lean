import ProvableZdr.Mallocng.Calloc.Scan

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

noncomputable abbrev fillPC := place_calloc.pc Fn.calloc.code 55

theorem fill_fragment {c m₀ m p n v i k} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n)
    (r : Fragment c p (pos p i) k v) (hi : i+k ≤ n) (small : k ≤ 4096) (align : (pos p i).toNat % 16 = 0) :
    ∃ w z, StepsLe image 604 (blk 19 Fn.calloc.b19 v m []) (blk 20 Fn.calloc.b20 w z []) ∧
      ClearFrame c m₀ z p n ∧ Back c p w ∧ word w 5=4096 ∧ word w 0=pos p i := by
  let m' := memStore m (calleeSP c) fillPC
  have sf := a.pushed f fillPC
  have loc := r.toBack.pushAddr
  have wr := f.writable a.push
  have site : ∃ u, (blk 19 Fn.calloc.b19 v m []).blockStep image = .ofOption (Thread.enterFn image "memset" u m'
      [.call "calloc" 20 (some ⟨64,fillPC⟩)]) ∧ word u 4=calleeSP c ∧ word u 7=pos p i ∧
      (word u 2).toNat=k ∧ (word u 6).setWidth 8=0 ∧ CalleeSavedKept v u ∧ u[22]=v[22] := by
    unfold word at loc; rw [Thread.blockStep_enter lookup,Fn.calloc.b19_eval]; dsimp only
    rw [loc,ite_eq_left wr]
    exact ⟨_,rfl,rfl,r.dst,r.len,rfl,CalleeSavedKept.refl _,rfl⟩
  obtain ⟨u,go,sp,ptr,len,byte,kept,df⟩ := site
  let d : Call := ⟨u,m'⟩
  have ret : d.ret = fillPC := by
    change memLoad m' (word u 4) 64 = _; rw [sp]
    apply memLoad_memStore_kernel image.code _ _ (by decide) (by decide); exact wr
  have sub := a.sub hi
  have prep : Fill.spec.pre d u m' := by
    refine ⟨⟨rfl,rfl⟩,?_,by change (word u 2).toNat ≤ 4096; omega,?_,byte,?_,⟨?_,?_⟩,?_⟩
    · change Writable image.code m' (word u 7) (word u 2).toNat; rw [ptr,len]; exact sf.writable (a.write.sub sub.1 sub.2)
    · change (word u 7).toNat % 16=0; rwa [ptr]
    · change u[22].get 1=0; rw [df]; exact r.df
    · change Readable m' (word u 4) 8; rw [sp]; exact sf.readable a.pushRead
    · rw [ret]; decide +kernel
    · change Apart m' (word u 4) 8 (word u 7) (word u 2).toNat; rw [sp,ptr,len]; exact a.apart sf 4 hi
  obtain ⟨o,⟨back,ax,frame,flag⟩,resume⟩ := StepsLe.call Fill.within lookup go prep
  have tag : Frame.accepts (some ⟨64,fillPC⟩) o.tag = true := by rw [back.1,ret]; rfl
  have ex := resume _ tag (by rw [Thread.enter_of_func lookup]; rfl)
  change KeptBytes m' o.store [(word u 7,(word u 2).toNat)] at frame; rw [ptr,len] at frame
  have cs := kept.trans back.2.2
  refine ⟨o.values,o.store,ex.mono (by change max 1 ((Fn.calloc.ir place_calloc).counts 19).length + (600+1) ≤ 604; decide),
    a.filled sf frame hi,⟨cs.1.trans r.ptr,?_,(controls_saved cs).trans r.ctrl,?_⟩,cs.2.1.trans r.page,ax.trans ptr⟩
  · rw [back.2.1]; change word u 4+8=c.rsp-24; rw [sp]; change c.rsp-32+8=c.rsp-24; bv_omega
  · change o.values[22]=u[22] at flag; rw [flag,df]; exact r.df

/-- Convert the returned pointer to the number of bytes preceding it. -/
theorem after_fragment {c p i v m} (b : Back c p v) (bp : word v 5=4096) (ax : word v 0=pos p i) (low : i<2^64) :
    ∃ w, (blk 20 Fn.calloc.b20 v m []).blockStep image = .next
      (if i ≤ 4095 then blk 22 Fn.calloc.b22 w m [] else blk 21 Fn.calloc.b21 w m []) ∧
      Back c p w ∧ word w 5=4096 ∧ word w 0=pos p i ∧ (word w 12).toNat=i := by
  have eq : (word v 0 - word v 3).toNat = i := by
    have diff : word v 0-word v 3=BitVec.ofNat 64 i := by rw [ax,b.ptr]; unfold pos; bv_omega
    rw [diff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low]
  unfold word at eq; rw [Thread.blockStep_enter lookup,Fn.calloc.b20_eval,Fill.cmp_le,eq]
  change ∃ w, Thread.transfer image _ _ _ (if decide (i ≤ 4095)=true then _ else _) = _ ∧ _
  by_cases h : i ≤ 4095
  · simp only [h,decide_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,bp,ax,eq⟩
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,bp,ax,eq⟩

theorem before_scan {c p q v m} (b : Back c p v) (bp : word v 5=4096) (ax : word v 0=q+4096) :
    ∃ w, (blk 21 Fn.calloc.b21 v m []).blockStep image = .next (blk 15 Fn.calloc.b15 w m []) ∧ Scan c p q 256 w := by
  rw [Thread.blockStep_enter lookup,Fn.calloc.b21_eval]
  refine ⟨?_,?go,?_⟩
  case go => calloc_jump
  refine ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,bp,ax,ax,?_⟩
  change word v 0-4096=q; rw [ax]; bv_omega

end ProvableZdr.Mallocng.Calloc
