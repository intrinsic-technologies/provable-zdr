import ProvableZdr.Llama2c.Musl.Fmt.Print.StringWriter

/-! # The fitting branch: the span is appended to the temporary buffer -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

namespace SnWriteAt

variable {B D : BitVec 64} {L k q : Nat} {c : Call} (h : SnWriteAt B D L k q c)
include h

theorem posEq : Fwritex.currentPos c=snBuffer B+u64 q := by
  unfold Fwritex.currentPos Fwritex.writePos; rw [h.fp,h.setupField 40 64 (by decide) (by decide)]; exact h.file.wpos

theorem posNat : (Fwritex.currentPos c).toNat=B.toNat+512+q := by
  have small := h.file.small
  rw [h.posEq,show snBuffer B+u64 q=B+u64 (512+q) by unfold snBuffer u64; rw [BitVec.add_assoc,←BitVec.ofNat_add]]
  rw [offNat h.low _ (by omega)]; omega

theorem srcLow : (Fwritex.src c).toNat+(Fwritex.count c).toNat≤Memory.userLimit := h.source.1

theorem awayAt {x : BitVec 64} {n : Nat} {i : Nat} (_ : i<5) (inside : (snWriterWrites B D L)[i]?=some (x,n)) :
    Apart c.mem (Fwritex.src c) (Fwritex.count c).toNat x n :=
  h.sourceAway _ (List.mem_of_getElem? inside)

theorem roomLeft (fits : q+(Fwritex.count c).toNat≤80) :
    (Fwritex.count c).toNat≤(field (Fwritex.setup c) (Fwritex.fp c) 32 64-Fwritex.writePos c (Fwritex.setup c)).toNat := by
  have small := h.file.small
  unfold Fwritex.writePos
  rw [h.fp,h.setupField 32 64 (by decide) (by decide),h.setupField 40 64 (by decide) (by decide),h.file.wend,h.file.wpos]
  rw [show snBuffer B+80#64-(snBuffer B+u64 q)=u64 (80-q) by unfold u64; bv_omega]
  unfold u64; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega

theorem fittingRoom (fits : q+(Fwritex.count c).toNat≤80) : StringFittingRoom c := by
  have fr := h.file.frame
  have low := h.low
  have pos := h.posNat
  have small := h.file.small
  have file := h.fileNat
  have fb : Stdio.fileBytes=232 := rfl
  have slot := h.slotNat
  have buf : Apart c.mem (Fwritex.src c) (Fwritex.count c).toNat (snBuffer B) 80 := h.awayAt (i:=1) (by decide) rfl
  have stack : Apart c.mem (Fwritex.src c) (Fwritex.count c).toNat B 56 := h.awayAt (i:=0) (by decide) rfl
  have bufN := h.bufferNat
  have cs : (Fwritex.childSlot c).toNat=B.toNat+8 := by unfold Fwritex.childSlot; rw [h.slotNat 6]; rfl
  have srcPos : Apart c.mem (Fwritex.src c) (Fwritex.count c).toNat (Fwritex.currentPos c) (Fwritex.count c).toNat :=
    buf.sub (by omega) (by omega) (by omega)
  have srcStack (i : Fin 7) (_ : 0<i.val) : Apart c.mem (StackWords.slot c i) 8 (Fwritex.src c) (Fwritex.count c).toNat := by
    have n := slot i; have b := i.isLt
    exact (stack.sub (by omega) (by omega) (by omega)).symm
  have lbf : Fwritex.lineMode c (Fwritex.setup c)=0xffffffff#32 := by
    unfold Fwritex.lineMode; rw [h.fp,h.setupField 144 32 (by decide) (by decide)]; exact h.file.lbf
  have allowed : Towrite.denied (memLoad c.mem (Fwritex.fp c) 32)=false := by rw [h.fp]; exact h.file.flags
  refine ⟨⟨h.entry,allowed,h.roomLeft fits,h.source,?_⟩,?_,h.ret,h.df,⟨?_,h.source,?_,srcPos,?_,?_,?_,?_⟩,?_,?_⟩
  · intro w hw
    simp only [Fwritex.setupWrites,h.limitNonzero,↓reduceIte,List.append_nil,Fwritex.spills,StackWords.ranges,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> exact srcStack _ (by decide)
  · intro ⟨msb,_⟩; rw [lbf] at msb; exact absurd msb (by decide)
  · unfold Injective; intro u w hu hw; apply fr.injective <;> omega
  · exact fr.write.sub (by omega) (by omega)
  · rw [show Fwritex.childSlot c=B+u64 8 from h.slotAt 6]; exact fr.readAt 8 8 (by decide) (by decide)
  · rw [show Fwritex.childSlot c=B+u64 8 from h.slotAt 6]; exact fr.writeAt 8 8 (by decide) (by decide)
  · have n := slot 6; apply fr.apartNat <;> omega
  · exact srcStack 6 (by decide)
  · rw [h.fp]; apply fr.apartNat <;> omega
  · intro i; have n := slot i; have b := i.isLt; apply fr.apartNat <;> omega

end SnWriteAt


namespace SnWriteAt

variable {B D : BitVec 64} {L k q : Nat} {c : Call} (h : SnWriteAt B D L k q c)
include h

/-- Every range of the fitting path lies in the writer stack, the buffer
slice or the FILE cursor word. -/
theorem fitInside :
    ∀ w∈Fwritex.fittingWrites c, (B.toNat+8≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+56) ∨
      (w.1.toNat=B.toNat+512+q ∧ w.2=(Fwritex.count c).toNat) ∨ (w.1.toNat=B.toNat+888 ∧ w.2=8) := by
  have s1 : (StackWords.slot c (1:Fin 7)).toNat=B.toNat+48 := by rw [h.slotNat]; rfl
  have s2 : (StackWords.slot c (2:Fin 7)).toNat=B.toNat+40 := by rw [h.slotNat]; rfl
  have s3 : (StackWords.slot c (3:Fin 7)).toNat=B.toNat+32 := by rw [h.slotNat]; rfl
  have s4 : (StackWords.slot c (4:Fin 7)).toNat=B.toNat+24 := by rw [h.slotNat]; rfl
  have s5 : (StackWords.slot c (5:Fin 7)).toNat=B.toNat+16 := by rw [h.slotNat]; rfl
  have cs : (Fwritex.childSlot c).toNat=B.toNat+8 := by unfold Fwritex.childSlot; rw [h.slotNat 6]; rfl
  have pos := h.posNat
  have f40 : (Fwritex.fp c+40).toNat=B.toNat+888 := by
    rw [h.fp,show stringFile B+40=B+BitVec.ofNat 64 888 by unfold stringFile; bv_omega]; exact offLit h.low 888 (by decide)
  intro w hw
  simp only [Fwritex.fittingWrites,Fwritex.setupWrites,h.limitNonzero,↓reduceIte,List.append_nil,Fwritex.spills,
    StackWords.ranges,Fwritex.copyTailWrites,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact .inl (by dsimp only; omega)
    | exact .inr (.inl ⟨pos,rfl⟩)
    | exact .inr (.inr ⟨f40,rfl⟩)

/-- A load in the scratch frame outside the fitting ranges is unchanged. -/
theorem fitLoad (fits : q+(Fwritex.count c).toNat≤80) {o : KernelData} (kept : KeptBytes c.mem o (Fwritex.fittingWrites c))
    {x : BitVec 64} {n : Nat} (lo : B.toNat≤x.toNat) (hi : x.toNat+n/8≤B.toNat+1328)
    (away : x.toNat+n/8≤B.toNat+8 ∨ (B.toNat+56≤x.toNat ∧ (x.toNat+n/8≤B.toNat+512+q ∨ B.toNat+512+q+(Fwritex.count c).toNat≤x.toNat) ∧
      (x.toNat+n/8≤B.toNat+888 ∨ B.toNat+896≤x.toNat))) :
    memLoad o x n=memLoad c.mem x n := by
  have low := h.low
  have small := h.file.small
  apply kept.load (by omega)
  intro w hw
  rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply h.file.frame.apartNat <;> omega
  · apply h.file.frame.apartNat <;> omega
  · apply h.file.frame.apartNat <;> omega


theorem fieldNat (off : Nat) (hi : off<232) : (stringFile B+BitVec.ofNat 64 off).toNat=B.toNat+848+off := by
  rw [stringFile,BitVec.add_assoc,←BitVec.ofNat_add]; rw [offLit h.low (848+off) (by omega)]; omega

theorem cookieHiNat : (stringCookie B+8#64).toNat=B.toNat+840 := by
  rw [stringCookie,BitVec.add_assoc]; exact offLit h.low 840 (by decide)

theorem dstAway {x : BitVec 64} {n : Nat} (lo : B.toNat≤x.toNat) (hi : x.toNat+n≤B.toNat+1328) :
    Apart c.mem D k x n :=
  have fit := h.file.fit
  ((h.file.frame.apartIn h.file.apart lo hi).sub h.file.out.low (Nat.le_refl _) (by omega)).symm

/-- The fitting copy appends the span to the pending buffer. -/
theorem fitDone (fits : q+(Fwritex.count c).toNat≤80) {o : Output} (post : Fwritex.FittingPost c o) :
    SnWriteDone B D L k q c o.store ∧ memLoad o.store (stringFile B) 32=memLoad c.mem (stringFile B) 32 ∧
      memLoad o.store (stringFile B) 8=memLoad c.mem (stringFile B) 8 ∧ KeptBytes c.mem o.store (snWriterWrites B D L) := by
  have kept := post.frame
  have low := h.low
  have small := h.file.small
  have fit := h.file.fit
  have total := h.total
  have bound := h.file.bound
  have pos := h.posNat
  have view := kept.space
  have fld (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) (far : off+w/8≤40 ∨ 48≤off) :
      field o.store (stringFile B) off w=field c.mem (stringFile B) off w := by
    unfold field; have n := h.fieldNat off (by omega)
    apply h.fitLoad fits kept <;> omega
  have flags : memLoad o.store (stringFile B) 32=memLoad c.mem (stringFile B) 32 := by
    have n := h.fileNat; apply h.fitLoad fits kept <;> omega
  have flags8 : memLoad o.store (stringFile B) 8=memLoad c.mem (stringFile B) 8 := by
    have n := h.fileNat; apply h.fitLoad fits kept <;> omega
  have cur : memLoad o.store (stringCookie B) 64=memLoad c.mem (stringCookie B) 64 := by
    have n := h.cookieNat; apply h.fitLoad fits kept <;> omega
  have rm : memLoad o.store (stringCookie B+8#64) 64=memLoad c.mem (stringCookie B+8#64) 64 := by
    have n := h.cookieHiNat; apply h.fitLoad fits kept <;> omega
  have wpos : field o.store (stringFile B) 40 64=snBuffer B+u64 (q+(Fwritex.count c).toNat) := by
    have cur := post.cursor
    unfold Fwritex.writePos at cur; rw [h.fp] at cur; rw [cur,h.posEq]
    unfold u64; rw [BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have file : SnFile B D L k (q+(Fwritex.count c).toNat) o.store :=
    ⟨h.file.frame.ofSpace view,h.file.out.ofSpace view,Apart.of_space' view h.file.apart,by omega,fits,bound,
      (fld 32 64 (by decide) (by decide) (by decide)).trans h.file.wend,wpos,
      (fld 56 64 (by decide) (by decide) (by decide)).trans h.file.wbase,
      (fld 72 64 (by decide) (by decide) (by decide)).trans h.file.write,
      (fld 88 64 (by decide) (by decide) (by decide)).trans h.file.buf,
      (fld 144 32 (by decide) (by decide) (by decide)).trans h.file.lbf,
      (fld 152 64 (by decide) (by decide) (by decide)).trans h.file.cookie,by rw [flags]; exact h.file.flags,
      cur.trans h.file.cursor,rm.trans h.file.room⟩
  have bufN := h.bufferNat
  have away (x : BitVec 64) (n : Nat) (lo : B.toNat≤x.toNat) (hi : x.toNat+n≤B.toNat+1328)
      (far : B.toNat+56≤x.toNat ∧ (x.toNat+n≤B.toNat+512+q ∨ B.toNat+512+q+(Fwritex.count c).toNat≤x.toNat) ∧
        (x.toNat+n≤B.toNat+888 ∨ B.toNat+896≤x.toNat)) :
      ∀ w∈Fwritex.fittingWrites c, Apart c.mem x n w.1 w.2 := by
    intro w hw
    rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> apply h.file.frame.apartNat <;> omega
  have dstKept : chunk o.store D k=chunk c.mem D k := by
    apply chunkKept kept (by have := h.file.out.low; omega)
    intro w hw
    rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> apply h.dstAway <;> omega
  have oldKept : chunk o.store (snBuffer B) q=chunk c.mem (snBuffer B) q :=
    chunkKept kept (by omega) (away _ _ (by omega) (by omega) ⟨by omega,.inl (by omega),.inl (by omega)⟩)
  have fresh : chunk o.store (snBuffer B+u64 q) (Fwritex.count c).toNat=chunk c.mem (Fwritex.src c) (Fwritex.count c).toNat := by
    rw [←h.posEq]; exact chunkCopied post.bytes
  refine ⟨⟨⟨k,q+(Fwritex.count c).toNat,by omega,file⟩,?_⟩,flags,flags8,?_⟩
  · rw [file.bytes,h.file.bytes,chunkAppend,dstKept,oldKept,fresh,List.append_assoc]
  · apply (KeptBytes.refl c.mem _).absorb kept
    intro w hw
    have hl := low
    rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact ⟨(B,56),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨(snBuffer B,80),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · have f := h.fileNat
      exact ⟨(stringFile B,232),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩

end SnWriteAt

end ProvableZdr.Llama2c.Musl.Fmt.Print
