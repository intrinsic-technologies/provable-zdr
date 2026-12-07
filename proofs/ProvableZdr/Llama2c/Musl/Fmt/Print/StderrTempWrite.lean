import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempFile

/-! # One fitting `__fwritex` call into stderr's temporary buffer -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

variable {requireQuiet : Bool}
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

/-- A formatter call of __fwritex on stderr. The formatter frame starts at
`B+64`, so the writer's return slot is `B+56`. -/
structure ErrWriteAt (B : BitVec 64) (q : Nat) (c : Call) (requireQuiet : Bool := true) : Prop where
  file : ErrFile (requireQuiet:=requireQuiet) B q c.mem
  fp : Fwritex.fp c=stderr
  sp : c.rsp=B+56#64
  ret : c.Returnable
  df : c.args[22].get 1=0
  total : q+(Fwritex.count c).toNat≤80
  source : Readable c.mem (Fwritex.src c) (Fwritex.count c).toNat
  sourceAway : ∀ w∈errWriterWrites B, NumDisjoint (Fwritex.src c,(Fwritex.count c).toNat) w

namespace ErrWriteAt

variable {B : BitVec 64} {q : Nat} {c : Call} (h : ErrWriteAt (requireQuiet:=requireQuiet) B q c)
include h

theorem low : B.toNat+592≤Memory.userLimit := h.file.low

theorem slotAt (i : Fin 7) : StackWords.slot c i=B+u64 (56-8*i.val) := by
  have bound := i.isLt
  unfold StackWords.slot; rw [h.sp]
  have sum : 56-8*i.val+8*i.val=56 := by omega
  rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,u64,←BitVec.ofNat_add,sum]

theorem slotNat (i : Fin 7) : (StackWords.slot c i).toNat=B.toNat+(56-8*i.val) := by
  rw [h.slotAt]; exact offNat h.low _ (by omega)

theorem room : StackWords.Room 6 c := by
  have fr := h.file.frame
  constructor
  · intro i; rw [h.slotAt]; exact fr.readAt _ 8 (by omega) (by decide)
  · intro i _; rw [h.slotAt]; exact fr.writeAt _ 8 (by omega) (by decide)
  · intro i j ne
    have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
    rw [h.slotAt,h.slotAt]
    exact fr.apartAt _ 8 _ 8 (by omega) (by omega) (by decide) (by decide) (by omega)

/-- Two numerically disjoint ranges below the user limit are apart. -/
theorem apartNum {x y : BitVec 64} {a b : Nat} (hx : x.toNat+a≤Memory.userLimit) (hy : y.toNat+b≤Memory.userLimit)
    (d : x.toNat+a≤y.toNat ∨ y.toNat+b≤x.toNat) : Apart c.mem x a y b :=
  h.file.inj.apart hx hy d

theorem entry : Fwritex.Entry c := by
  have fb : Stdio.fileBytes=232 := rfl
  refine ⟨h.fp ▸ h.file.file,h.room,fun i => ?_⟩
  have n := h.slotNat i; have bound := i.isLt; have ab := h.file.above; have lo := h.low
  rw [h.fp,fb]; apply h.apartNum <;> (try simp only [stderrNat]) <;> omega

theorem limitNonzero : Fwritex.limit c≠0 := by
  intro zero
  unfold Fwritex.limit at zero; rw [h.fp,h.file.wend] at zero
  have n : (errBuffer B+80#64).toNat=B.toNat+592 := by
    rw [show errBuffer B+80#64=B+u64 592 by unfold errBuffer u64; bv_omega]; exact addNat h.low (by decide)
  have := congrArg BitVec.toNat zero; rw [n] at this; simp at this

theorem setupEq : Fwritex.setup c=Fwritex.pushed c := by
  simp only [Fwritex.setup,h.limitNonzero,↓reduceIte]

theorem setupField (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤Stdio.fileBytes) :
    field (Fwritex.setup c) stderr off bits=field c.mem stderr off bits := by
  rw [h.setupEq,←h.fp]; exact Fwritex.pushedField h.entry off bits lo hi

theorem posEq : Fwritex.currentPos c=errBuffer B+u64 q := by
  unfold Fwritex.currentPos Fwritex.writePos; rw [h.fp,h.setupField 40 64 (by decide) (by decide)]; exact h.file.wpos

theorem posNat : (Fwritex.currentPos c).toNat=B.toNat+512+q := by rw [h.posEq]; exact h.file.posNat

theorem roomLeft :
    (Fwritex.count c).toNat≤(field (Fwritex.setup c) (Fwritex.fp c) 32 64-Fwritex.writePos c (Fwritex.setup c)).toNat := by
  have small := h.file.small; have total := h.total
  unfold Fwritex.writePos
  rw [h.fp,h.setupField 32 64 (by decide) (by decide),h.setupField 40 64 (by decide) (by decide),h.file.wend,h.file.wpos]
  rw [show errBuffer B+80#64-(errBuffer B+u64 q)=u64 (80-q) by unfold u64; bv_omega]
  unfold u64; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega

theorem srcLow : (Fwritex.src c).toNat+(Fwritex.count c).toNat≤Memory.userLimit := h.source.1

/-- The actual fitting room: the slice lies in the buffer, the FILE is static,
    and the writer stack lies below the formatter frame. -/
theorem fittingRoom : Fwritex.FittingRoom c := by
  have low := h.low; have ab := h.file.above; have fb : Stdio.fileBytes=232 := rfl
  have pos := h.posNat; have total := h.total; have small := h.file.small
  have sl := h.srcLow
  have away := h.sourceAway
  have aStack : NumDisjoint (Fwritex.src c,(Fwritex.count c).toNat) (B,56) := away _ (by simp)
  have aBuf : NumDisjoint (Fwritex.src c,(Fwritex.count c).toNat) (errBuffer B,80) := away _ (by simp)
  have bufN := h.file.bufNat
  unfold NumDisjoint at aStack aBuf; dsimp only at aStack aBuf; rw [bufN] at aBuf
  have cs : (Fwritex.childSlot c).toNat=B.toNat+8 := by unfold Fwritex.childSlot; rw [h.slotNat 6]; rfl
  have lbf : Fwritex.lineMode c (Fwritex.setup c)=0xffffffff#32 := by
    unfold Fwritex.lineMode; rw [h.fp,h.setupField 144 32 (by decide) (by decide)]; exact h.file.lbf
  refine ⟨⟨h.entry,?_,h.roomLeft,h.source,?_⟩,?_,h.ret,h.df,⟨h.file.inj,?_,?_,h.source,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [h.fp]; exact h.file.flags
  · intro w hw
    simp only [Fwritex.setupWrites,h.limitNonzero,↓reduceIte,List.append_nil,Fwritex.spills,StackWords.ranges,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> dsimp only
    all_goals first
      | (have n := h.slotNat 1; apply h.apartNum <;> omega)
      | (have n := h.slotNat 2; apply h.apartNum <;> omega)
      | (have n := h.slotNat 3; apply h.apartNum <;> omega)
      | (have n := h.slotNat 4; apply h.apartNum <;> omega)
      | (have n := h.slotNat 5; apply h.apartNum <;> omega)
  · intro ⟨msb,_⟩; rw [lbf] at msb; exact absurd msb (by decide)
  · rw [show Fwritex.childSlot c=B+u64 8 from h.slotAt 6]; exact h.file.frame.readAt 8 8 (by decide) (by decide)
  · rw [show Fwritex.childSlot c=B+u64 8 from h.slotAt 6]; exact h.file.frame.writeAt 8 8 (by decide) (by decide)
  · exact h.file.frame.write.sub (by omega) (by omega)
  · unfold NumDisjoint; dsimp only; omega
  · unfold NumDisjoint; dsimp only; omega
  · apply h.apartNum <;> omega
  · rw [h.fp,fb]; apply h.apartNum <;> (try simp only [stderrNat]) <;> omega
  · intro i; have n := h.slotNat i; have b := i.isLt; apply h.apartNum <;> omega

/-- Every range of the fitting path lies in the writer stack, the buffer
slice or the FILE cursor word. -/
theorem fitInside :
    ∀ w∈Fwritex.fittingWrites c, (B.toNat+8≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+56) ∨
      (w.1.toNat=B.toNat+512+q ∧ w.2=(Fwritex.count c).toNat) ∨ (w.1.toNat=0x417048 ∧ w.2=8) := by
  have s1 : (StackWords.slot c (1:Fin 7)).toNat=B.toNat+48 := by rw [h.slotNat]; rfl
  have s2 : (StackWords.slot c (2:Fin 7)).toNat=B.toNat+40 := by rw [h.slotNat]; rfl
  have s3 : (StackWords.slot c (3:Fin 7)).toNat=B.toNat+32 := by rw [h.slotNat]; rfl
  have s4 : (StackWords.slot c (4:Fin 7)).toNat=B.toNat+24 := by rw [h.slotNat]; rfl
  have s5 : (StackWords.slot c (5:Fin 7)).toNat=B.toNat+16 := by rw [h.slotNat]; rfl
  have cs : (Fwritex.childSlot c).toNat=B.toNat+8 := by unfold Fwritex.childSlot; rw [h.slotNat 6]; rfl
  have pos := h.posNat
  have f40 : (Fwritex.fp c+40).toNat=0x417048 := by rw [h.fp]; rfl
  intro w hw
  simp only [Fwritex.fittingWrites,Fwritex.setupWrites,h.limitNonzero,↓reduceIte,List.append_nil,Fwritex.spills,
    StackWords.ranges,Fwritex.copyTailWrites,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact .inl (by dsimp only; omega)
    | exact .inr (.inl ⟨pos,rfl⟩)
    | exact .inr (.inr ⟨f40,rfl⟩)

/-- The fitting copy appends the span to the pending buffer and changes
    nothing outside the writer stack, the buffer and the FILE. -/
theorem done {o : Output} (post : Fwritex.FittingPost c o) :
    ErrFile (requireQuiet:=requireQuiet) B (q+(Fwritex.count c).toNat) o.store ∧
      chunk o.store (field o.store stderr 56 64) (pending o.store stderr)=
        chunk c.mem (field c.mem stderr 56 64) (pending c.mem stderr)++chunk c.mem (Fwritex.src c) (Fwritex.count c).toNat ∧
      memLoad o.store stderr 32=memLoad c.mem stderr 32 ∧ memLoad o.store stderr 8=memLoad c.mem stderr 8 ∧
      KeptBytes c.mem o.store (errWriterWrites B) := by
  have kept := post.frame
  have low := h.low; have ab := h.file.above
  have small := h.file.small; have total := h.total
  have pos := h.posNat
  have view := kept.space
  have far {x : BitVec 64} {r : Nat} (hi : x.toNat+r/8≤Memory.userLimit)
      (gap : ∀ w∈Fwritex.fittingWrites c, x.toNat+r/8≤w.1.toNat ∨ w.1.toNat+w.2≤x.toNat) :
      memLoad o.store x r=memLoad c.mem x r := by
    apply h.file.loadKept kept hi
    intro w hw
    refine ⟨?_,gap w hw⟩
    rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega
  have fld (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) (gap : off+w/8≤40 ∨ 48≤off) :
      field o.store stderr off w=field c.mem stderr off w := by
    unfold field; have a := stderrOff off (by omega)
    apply far (by omega)
    intro x hx; rcases h.fitInside x hx with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> omega
  have flags : memLoad o.store stderr 32=memLoad c.mem stderr 32 := by
    apply far (by (try simp only [stderrNat]); omega)
    intro x hx; rcases h.fitInside x hx with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> (try simp only [stderrNat]) <;> omega
  have flags8 : memLoad o.store stderr 8=memLoad c.mem stderr 8 := by
    apply far (by (try simp only [stderrNat]); omega)
    intro x hx; rcases h.fitInside x hx with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> (try simp only [stderrNat]) <;> omega
  have wpos : field o.store stderr 40 64=errBuffer B+u64 (q+(Fwritex.count c).toNat) := by
    have cur := post.cursor
    unfold Fwritex.writePos at cur; rw [h.fp] at cur; rw [cur,h.posEq]
    unfold u64; rw [BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have file : ErrFile (requireQuiet:=requireQuiet) B (q+(Fwritex.count c).toNat) o.store :=
    ⟨h.file.inj.of_space view,h.file.frame.ofSpace view,ab,WriteRequest.fileAccessOfSpace h.file.file view,by omega,
      (fld 32 64 (by decide) (by decide) (by decide)).trans h.file.wend,wpos,
      (fld 56 64 (by decide) (by decide) (by decide)).trans h.file.wbase,
      (fld 144 32 (by decide) (by decide) (by decide)).trans h.file.lbf,by rw [flags]; exact h.file.flags,
      by unfold clearFile; rw [flags]; exact h.file.clear,by rw [flags8]; exact h.file.clearByte,fittingTimerKept (requireQuiet:=requireQuiet) h.file.timer kept⟩
  have bufN := h.file.bufNat
  have oldKept : chunk o.store (errBuffer B) q=chunk c.mem (errBuffer B) q := by
    apply chunkKept kept (by omega)
    intro w hw
    have lo : w.1.toNat+w.2≤Memory.userLimit := by rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega
    apply h.apartNum (by omega) lo
    rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega
  have fresh : chunk o.store (errBuffer B+u64 q) (Fwritex.count c).toNat=chunk c.mem (Fwritex.src c) (Fwritex.count c).toNat := by
    rw [←h.posEq]; exact chunkCopied post.bytes
  refine ⟨file,?_,flags,flags8,?_⟩
  · rw [file.bytes,h.file.bytes,chunkAppend,oldKept,fresh]
  · apply (KeptBytes.refl c.mem _).absorb kept
    intro w hw
    rcases h.fitInside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact ⟨(B,56),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨(errBuffer B,80),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · have f40 : (stderr+40 : BitVec 64).toNat=0x417048 := rfl
      exact ⟨(stderr+40,8),by simp,by dsimp only; rw [f40]; omega,by dsimp only; rw [f40]; omega,by dsimp only; rw [f40]; decide⟩

end ErrWriteAt

end ProvableZdr.Llama2c.Musl.Fmt.Print
