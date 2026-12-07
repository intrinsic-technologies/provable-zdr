import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDestRoom
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderBytes

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

private theorem timerSliceStep {c above initial inode pages body n m a o before answers pos}
    (here : RefillState c above initial inode pages body m true) (h : HeaderRoom c above)
    (step : Fread.Timer.RefillStep c n m a o [(before,.reply answers)])
    (bound : n.toNat≤(Fread.size c).toNat)
    (offset : AtOffset m inode (pos+n.toNat))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length) :
    (n+word o.values 0).toNat=n.toNat+(word o.values 0).toNat ∧
    InodeSlice (Spec.Llama2c.ckptBytes body) (pos+n.toNat) (Fread.refillBytes a before (word o.values 0).toNat) ∧
    ((n+word o.values 0).toNat<(Fread.size c).toNat → AtOffset o.store inode (pos+(n+word o.values 0).toNat)) := by
  obtain ⟨oriented,mode,v,loop,child⟩ := step.oriented
  have live := here.oriented h mode child
  have push : KeptBytes oriented.store a.caller.mem [(Fread.childSlot c,8)] :=
    child.memory ▸ KeptBytes.store _ _ _
  have off := (offset.kept mode.frame).kept push
  have fd : a.fd=3 := by
    have eq := step.ready.input.descriptor
    rw [child.file,live.file.descriptor] at eq; exact eq.symm
  obtain ⟨_,start,_,table⟩ := off.sourceFields live.image fd
  obtain ⟨count,_,_,actual,updated⟩ := off.afterTimerRead fd step.result step.ready
  have remain : (word a.caller.args 2).toNat=(Fread.size c).toNat-n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound)
  rw [remain] at actual
  have lim := (Fread.size c).isLt
  have le := Nat.min_le_right count ((Fread.size c).toNat-n.toNat)
  rw [←actual] at le
  have sum := BitVec.toNat_add_of_lt (x:=n) (y:=word o.values 0) (by omega)
  refine ⟨sum,?_,?_⟩
  · obtain ⟨_,_,prior,core,_,_⟩ := step.result
    obtain ⟨_,_,atSys,ans,tid,_,_,_,_,_,record,cur,inc,_⟩ := core
    have state := congrArg (fun l : Fread.Log => l.head?.map Prod.fst) record
    change some before=some atSys at state
    cases Option.some.inj state
    have fr := ReadRequest.frame a.caller a.buf
    have pre := live.toRefillKernel.kept fr (by
      intro r hr
      obtain ⟨i,rfl⟩ := callbackSpills child r hr
      exact (h.window.of_space live.view).writeAt (by have := i.isLt; omega) (by omega))
    have inodeImage := ((pre.expired prior).phase inc (inc.current.symm.trans cur)).image
    intro i hi
    simp only [Fread.refillBytes,List.length_ofFn] at hi
    simp only [Fread.refillBytes,List.getElem_ofFn,table,start]
    have idx : pos+n.toNat+i<(Spec.Llama2c.ckptBytes body).length := by omega
    rw [inodeImage.byte _ idx,List.getElem?_eq_getElem idx,Option.getD_some]
  · intro short
    have equal : count=(word o.values 0).toNat := by omega
    have eq : pos+(n+word o.values 0).toNat=pos+n.toNat+count := by omega
    exact eq ▸ updated

/-- Reconstruct the logical file position across arbitrarily many short
reads. The kernel can read ahead only on the final iteration of an item. -/
theorem RefillState.timerDelivered {c above initial inode pages body n m rs bs pos}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (initialBytes : InodeSlice (Spec.Llama2c.ckptBytes body) pos (Fread.prefixBytes c))
    (position : (Fread.takeCount c).toNat<(Fread.size c).toNat → AtOffset c.mem inode (pos+(Fread.takeCount c).toNat))
    (actual : Fread.Timer.Delivered c n m rs bs) :
    Fread.Timer.History c n m rs ∧ bs.length=n.toNat ∧ InodeSlice (Spec.Llama2c.ckptBytes body) pos bs ∧
      (n.toNat<(Fread.size c).toNat → AtOffset m inode (pos+n.toNat)) := by
  induction actual with
  | start initial => exact ⟨.start initial,by simp [Fread.prefixBytes],initialBytes,fun short => (position short).kept initial.frame⟩
  | @next n k rs bs a o before answers _ step positive ih =>
    obtain ⟨history,len,earlier,offset⟩ := ih
    obtain ⟨bound,live⟩ := start.timerHistory h whole en below statics history
    obtain ⟨_,_,_,_,child⟩ := step.oriented
    have more : n.toNat<(Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply step.ready.input.positive
      rw [child.count,BitVec.eq_of_toNat_eq eq,BitVec.sub_self]; rfl
    obtain ⟨sum,late,next⟩ := timerSliceStep live h step bound (offset more) fits
    exact ⟨.next history step positive,by simp [Fread.refillBytes,len,sum],InodeSlice.append earlier (len ▸ late),next⟩


theorem RefillState.timerCompleteBytes {c above initial inode pages body o rs pos}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (initialBytes : InodeSlice (Spec.Llama2c.ckptBytes body) pos (Fread.prefixBytes c))
    (position : (Fread.takeCount c).toNat<(Fread.size c).toNat → AtOffset c.mem inode (pos+(Fread.takeCount c).toNat))
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0=1) :
    ∀ i<(Fread.size c).toNat, memLoad o.store (Fread.dst c+BitVec.ofNat 64 i) 8=
      (((Spec.Llama2c.ckptBytes body)[pos+i]?).getD 0).toBitVec := by
  obtain ⟨nominal,_,result,_,times,same⟩ := post
  have values := congrArg (fun x : Fdopen.Out => x.values) same
  change o.values = nominal.values at values
  rw [values] at one
  cases result with
  | full past count =>
    obtain ⟨bs,delivered,len,_,loads⟩ := past.contents (start.timerDestRoom h whole en below statics)
    obtain ⟨_,_,slice,_⟩ := start.timerDelivered h whole en below statics fits initialBytes position delivered
    intro i hi
    have index : i<bs.length := len ▸ hi
    exact (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans
      ((loads i index).trans (slice i index))
  | sticky _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
  | stopped _ _ _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim

end ProvableZdr.Llama2c.ReadCheckpoint
