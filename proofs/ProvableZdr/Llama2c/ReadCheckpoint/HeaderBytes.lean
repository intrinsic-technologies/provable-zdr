import ProvableZdr.Llama2c.ReadCheckpoint.HeaderDestination

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

/-- The bytes of an item in file order, with the logical position of
the item's first byte measured from the start of the inode. -/
def InodeSlice (bytes : List UInt8) (pos : Nat) (bs : List (BitVec 8)) : Prop :=
  ∀ i (hi : i<bs.length), bs[i]=((bytes[pos+i]?).getD 0).toBitVec

theorem InodeSlice.append {bytes pos bs rest}
    (first : InodeSlice bytes pos bs) (next : InodeSlice bytes (pos+bs.length) rest) :
    InodeSlice bytes pos (bs++rest) := by
  intro i hi
  by_cases old : i<bs.length
  · rw [List.getElem_append_left old]; exact first i old
  · rw [List.getElem_append_right (by omega)]
    have bound : i-bs.length<rest.length := by rw [List.length_append] at hi; omega
    have eq : pos+bs.length+(i-bs.length)=pos+i := by omega
    simpa only [eq] using next _ bound

/-- Identify the inode slice chosen by the observed positive reply.
If fread still needs more bytes afterwards, every fetched byte was
delivered and the descriptor offset agrees with the destination count. -/
private theorem sliceStep {c above initial inode pages body n m a o before answers pos}
    (here : RefillState c above initial inode pages body m) (h : HeaderRoom c above)
    (step : Fread.RefillStep c n m a o [(before,.reply answers)])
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
  obtain ⟨count,_,_,actual,updated⟩ := off.afterRead fd step.result step.ready
  have remain : (word a.caller.args 2).toNat=(Fread.size c).toNat-n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound)
  rw [remain] at actual
  have lim := (Fread.size c).isLt
  have le := Nat.min_le_right count ((Fread.size c).toNat-n.toNat)
  rw [←actual] at le
  have sum := BitVec.toNat_add_of_lt (x:=n) (y:=word o.values 0) (by omega)
  refine ⟨sum,?_,?_⟩
  · obtain ⟨_,_,atSys,ans,tid,_,_,_,_,_,record,cur,inc,_⟩ := step.result
    have state := congrArg (fun l : Fread.Log => l.head?.map Prod.fst) record
    change some before=some atSys at state
    cases Option.some.inj state
    have fr := ReadRequest.frame a.caller a.buf
    have pre := live.toRefillKernel.kept fr (by
      intro r hr
      obtain ⟨i,rfl⟩ := callbackSpills child r hr
      exact (h.window.of_space live.view).writeAt (by have := i.isLt; omega) (by omega))
    have inodeImage := (pre.phase inc (inc.current.symm.trans cur)).image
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
theorem RefillState.delivered {c above initial inode pages body n m rs bs pos}
    (start : RefillState c above initial inode pages body c.mem) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (initialBytes : InodeSlice (Spec.Llama2c.ckptBytes body) pos (Fread.prefixBytes c))
    (position : (Fread.takeCount c).toNat<(Fread.size c).toNat → AtOffset c.mem inode (pos+(Fread.takeCount c).toNat))
    (actual : Fread.Delivered c n m rs bs) :
    Fread.History c n m rs ∧ bs.length=n.toNat ∧ InodeSlice (Spec.Llama2c.ckptBytes body) pos bs ∧
      (n.toNat<(Fread.size c).toNat → AtOffset m inode (pos+n.toNat)) := by
  induction actual with
  | start initial => exact ⟨.start initial,by simp [Fread.prefixBytes],initialBytes,fun short => (position short).kept initial.frame⟩
  | @next n k rs bs a o before answers _ step positive ih =>
    obtain ⟨history,len,earlier,offset⟩ := ih
    obtain ⟨bound,live⟩ := start.history h whole en below statics history
    obtain ⟨_,_,_,_,child⟩ := step.oriented
    have more : n.toNat<(Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply step.ready.input.positive
      rw [child.count,BitVec.eq_of_toNat_eq eq,BitVec.sub_self]; rfl
    obtain ⟨sum,late,next⟩ := sliceStep live h step bound (offset more) fits
    exact ⟨.next history step positive,by simp [Fread.refillBytes,len,sum],InodeSlice.append earlier (len ▸ late),next⟩


/-- A completed item occupies the caller's destination in inode order.
This uses fread's own delivered-history witness, including the syscall
state which determines each positive refill's bytes. -/
theorem RefillState.completeBytes {c above initial inode pages body o rs pos}
    (start : RefillState c above initial inode pages body c.mem) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (initialBytes : InodeSlice (Spec.Llama2c.ckptBytes body) pos (Fread.prefixBytes c))
    (position : (Fread.takeCount c).toNat<(Fread.size c).toNat → AtOffset c.mem inode (pos+(Fread.takeCount c).toNat))
    (post : Fread.regularSpec.post c o rs) (one : word o.values 0=1) :
    ∀ i<(Fread.size c).toNat, memLoad o.store (Fread.dst c+BitVec.ofNat 64 i) 8=
      (((Spec.Llama2c.ckptBytes body)[pos+i]?).getD 0).toBitVec := by
  obtain ⟨n,m,prior,tail,bs,_,_,actual,len,count,bytes⟩ := post.2.1.contents (start.destRoom h whole en below statics)
  obtain ⟨_,_,slice,_⟩ := start.delivered h whole en below statics fits initialBytes position actual
  rcases count with ⟨_,full⟩|⟨zero,_⟩
  · intro i hi
    have index : i<bs.length := full ▸ hi
    exact (bytes i index).trans (slice i index)
  · exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim

private theorem magicSize : 4≤Spec.Llama2c.header.length := by decide +kernel

/-- The first successful four-byte header read contains the release
magic in little-endian order, even when several readv replies supplied it. -/
theorem FirstHeader.magic {c above initial inode pages body o rs}
    (hdr : FirstHeader c above) (start : RefillState c above initial inode pages body c.mem)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (offset : AtOffset c.mem inode 0) (post : Fread.regularSpec.post c o rs) (one : word o.values 0=1) :
    memLoad o.store (Fread.dst c) 32=0x616b3432 := by
  have length : (Fread.size c).toNat=4 := hdr.size ▸ rfl
  have none : Fread.prefixBytes c=[] := by
    apply List.eq_nil_of_length_eq_zero
    simpa only [Fread.prefixBytes,List.length_ofFn] using hdr.noPrefix
  have fits : 0+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length := by
    rw [length]; simp only [Spec.Llama2c.ckptBytes,List.length_append]; exact Nat.le_trans magicSize (Nat.le_add_right ..)
  have part := start.completeBytes hdr.room whole (hdr.room.entry hdr.one (hdr.size ▸ (by decide))) below statics
    fits (by rw [none]; intro i hi; simp at hi) (fun _ => by rw [hdr.noPrefix]; exact offset) post one
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have bound : i<4 := hi
  have header : i<Spec.Llama2c.header.length := Nat.lt_of_lt_of_le bound magicSize
  have observed := part i (length ▸ bound)
  simp only [Nat.zero_add,Spec.Llama2c.ckptBytes,List.getElem?_append_left header,List.getElem?_eq_getElem header,Option.getD_some] at observed
  have byte := storedByte_memLoad o.store (Fread.dst c+BitVec.ofNat 64 i) (n:=8) 0 (by decide)
  rw [observed] at byte
  rw [show Fread.dst c+BitVec.ofNat 64 i+BitVec.ofNat 64 0=Fread.dst c+BitVec.ofNat 64 i from by bv_omega] at byte
  rw [←byte]
  have magic : ∀ j : Fin 4, storedByte (Spec.Llama2c.header[j.val]'(Nat.lt_of_lt_of_le j.isLt magicSize)).toBitVec 0=
      storedByte (0x616b3432 : BitVec 32) j.val := by decide +kernel
  exact magic ⟨i,bound⟩

end ProvableZdr.Llama2c.ReadCheckpoint
