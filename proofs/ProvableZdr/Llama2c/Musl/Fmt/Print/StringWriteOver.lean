import ProvableZdr.Llama2c.Musl.Fmt.Print.StringWriteFit

/-! # The overflow branch: sn_write drains the buffer and the new span -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

namespace SnWriteAt

variable {B D : BitVec 64} {L k q : Nat} {c : Call} (h : SnWriteAt B D L k q c)
include h

theorem spillInside : ∀ w∈StackWords.ranges c (Fwritex.spills c), B.toNat+16≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+56 := by
  have s1 : (StackWords.slot c (1:Fin 7)).toNat=B.toNat+48 := by rw [h.slotNat]; rfl
  have s2 : (StackWords.slot c (2:Fin 7)).toNat=B.toNat+40 := by rw [h.slotNat]; rfl
  have s3 : (StackWords.slot c (3:Fin 7)).toNat=B.toNat+32 := by rw [h.slotNat]; rfl
  have s4 : (StackWords.slot c (4:Fin 7)).toNat=B.toNat+24 := by rw [h.slotNat]; rfl
  have s5 : (StackWords.slot c (5:Fin 7)).toNat=B.toNat+16 := by rw [h.slotNat]; rfl
  intro w hw
  simp only [Fwritex.spills,StackWords.ranges,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> (dsimp only; omega)

/-- A frame load outside the five spill slots is unchanged by the pushes. -/
theorem pushedLoad {x : BitVec 64} {n : Nat} (lo : B.toNat≤x.toNat) (hi : x.toNat+n/8≤B.toNat+1328)
    (away : x.toNat+n/8≤B.toNat+16 ∨ B.toNat+56≤x.toNat) :
    memLoad (Fwritex.pushed c) x n=memLoad c.mem x n := by
  have low := h.low
  apply (Fwritex.pushFrame c).load (by omega)
  intro w hw
  have i := h.spillInside w hw
  apply h.file.frame.apartNat <;> omega

theorem pushedField (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) :
    field (Fwritex.pushed c) (stringFile B) off w=field c.mem (stringFile B) off w := by
  unfold field; have n := h.fieldNat off (by omega); apply h.pushedLoad <;> omega


theorem dstNat : (D+u64 k).toNat=D.toNat+k := by
  have fit := h.file.fit; exact offNat h.file.out.low k (by omega)

/-- The callback sees the committed cursor, the pending span and room for
every remaining byte of the payload. -/
theorem snInput {inner : Call} (child : Fwritex.TailChild c inner (Fwritex.setup c)) :
    SnInput inner (B+8#64) (stringCookie B) (snBuffer B) (D+u64 k) q (2147483646-k) := by
  have low := h.low
  have fit := h.file.fit
  have small := h.file.small
  have total := h.total
  have bound := h.file.bound
  have mem : inner.mem=Fwritex.pushed c := child.memory.trans h.setupEq
  have view : Memory.space inner.mem=Memory.space c.mem := by rw [mem]; exact (Fwritex.pushFrame c).space
  have fr := h.file.frame.ofSpace view
  have out := h.file.out.ofSpace view
  have cnt : snCount inner=(Fwritex.count c).toNat := congrArg BitVec.toNat child.count
  have file : word inner.args 7=stringFile B := child.file.trans h.fp
  have fileN := h.fileNat; have cookN := h.cookieNat; have bufN := h.bufferNat; have dN := h.dstNat
  have outLow := h.file.out.low
  have S8 : (B+8#64).toNat=B.toNat+8 := offLit low 8 (by decide)
  have dstIn : Region inner.mem (D+u64 k) (snCapacity inner q) := by
    apply out.regionNat <;> first | omega | (unfold snCapacity; omega)
  have dstOut (x : BitVec 64) (n : Nat) (lo : B.toNat≤x.toNat) (hi : x.toNat+n≤B.toNat+1328) :
      Apart inner.mem x n (D+u64 k) (snCapacity inner q) := by
    apply Apart.of_space' view
    exact (h.file.frame.apartIn h.file.apart lo hi).sub outLow (by omega) (by unfold snCapacity; omega)
  have srcAway := h.sourceAway
  have srcAt (i : Nat) (x : BitVec 64) (n : Nat) (inside : (snWriterWrites B D L)[i]?=some (x,n)) :
      Apart c.mem (Fwritex.src c) (Fwritex.count c).toNat x n := srcAway _ (List.mem_of_getElem? inside)
  refine ⟨?sp,?ret,?df,?stack,?file,?area,dstIn,?fits,?limit,?slot,?base,?buffer,?pending,?cursor,?room,?text,?away,
    ?stackFile,?stackCookie,?stackDst,?cookieFile,?cookieDst,?dstFile⟩
  case sp => rw [child.stack,h.sp]; bv_omega
  case ret =>
    have r := h.ret
    have same : inner.ret=c.ret := by
      unfold Call.ret; rw [child.stack,mem,h.sp]; apply h.pushedLoad <;> (rw [offLit low 56 (by decide)]; omega)
    exact ⟨by rw [child.stack]; exact (Fwritex.pushFrame c).readable r.1 |> (mem ▸ ·),same ▸ r.2⟩
  case df => rw [child.df]; exact h.df
  case stack => apply fr.regionNat <;> omega
  case file => rw [file]; apply fr.regionNat <;> omega
  case area => apply fr.regionNat <;> omega
  case fits => rw [cnt]; omega
  case limit => omega
  case slot => rw [file,mem,h.pushedField 152 64 (by decide) (by decide)]; exact h.file.cookie
  case base => rw [file,mem,h.pushedField 56 64 (by decide) (by decide)]; exact h.file.wbase
  case buffer => rw [file,mem,h.pushedField 88 64 (by decide) (by decide)]; exact h.file.buf
  case pending => rw [file,mem,h.pushedField 40 64 (by decide) (by decide),h.file.wpos]; bv_omega
  case cursor => rw [mem,h.pushedLoad (by omega) (by omega) (by omega)]; exact h.file.cursor
  case room =>
    have n := h.cookieHiNat
    rw [mem,h.pushedLoad (by omega) (by omega) (by omega)]; exact h.file.room
  case text =>
    intro a ha
    simp only [snSources,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> dsimp only
    · exact fr.read.sub (by omega) (by omega)
    · rw [child.source,cnt,mem]; exact (Fwritex.pushFrame c).readable h.source
  case away =>
    intro a ha w hw
    simp only [snSources,List.mem_cons,List.not_mem_nil,or_false] at ha
    simp only [snWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases ha with rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> dsimp only
    · apply fr.apartNat <;> omega
    · apply fr.apartNat <;> omega
    · exact dstOut _ _ (by omega) (by omega)
    · rw [child.source,cnt]; apply Apart.of_space' view
      exact (srcAt 0 B 56 rfl).sub (by omega) (by omega) (by omega)
    · rw [child.source,cnt]; apply Apart.of_space' view
      exact (srcAt 2 _ 16 rfl).sub (by omega) (by omega) (by omega)
    · rw [child.source,cnt]; apply Apart.of_space' view
      exact (srcAt 4 D (L+1) rfl).sub outLow (by omega) (by first | omega | (unfold snCapacity; omega))
  case stackFile => rw [file]; apply fr.apartNat <;> omega
  case stackCookie => apply fr.apartNat <;> omega
  case stackDst => exact dstOut _ _ (by omega) (by omega)
  case cookieFile => rw [file]; apply fr.apartNat <;> omega
  case cookieDst => exact dstOut _ _ (by omega) (by omega)
  case dstFile => rw [file]; exact (dstOut _ _ (by omega) (by omega)).symm


/-- Every range written on the overflow path: the spills and callback
stack, the cookie, two FILE pointers, and the copied tail with its NUL. -/
theorem overInside {inner : Call} (child : Fwritex.TailChild c inner (Fwritex.setup c)) :
    ∀ w∈StackWords.ranges c (Fwritex.spills c)++(snWrites inner (B+8#64) (stringCookie B) (D+u64 k) q++
        snResetWrites (word inner.args 7) (snLast inner (D+u64 k) q)),
      (B.toNat+8≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+56) ∨ (w.1.toNat=B.toNat+832 ∧ w.2=16) ∨
      (w.1.toNat=B.toNat+904 ∧ w.2=8) ∨ (w.1.toNat=B.toNat+888 ∧ w.2=8) ∨
      (D.toNat+k≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+k+q+(Fwritex.count c).toNat+1) := by
  have low := h.low
  have fit := h.file.fit; have total := h.total; have bound := h.file.bound
  have cnt : snCount inner=(Fwritex.count c).toNat := congrArg BitVec.toNat child.count
  have file : word inner.args 7=stringFile B := child.file.trans h.fp
  have cookN := h.cookieNat; have dN := h.dstNat
  have outLow := h.file.out.low
  have S8 : (B+8#64).toNat=B.toNat+8 := offLit low 8 (by decide)
  have f56 : (stringFile B+56#64).toNat=B.toNat+904 := h.fieldNat 56 (by decide)
  have f40 : (stringFile B+40#64).toNat=B.toNat+888 := h.fieldNat 40 (by decide)
  have last : (snLast inner (D+u64 k) q).toNat=D.toNat+k+q+(Fwritex.count c).toNat := by
    unfold snLast; rw [cnt,BitVec.add_assoc,u64,u64,←BitVec.ofNat_add]
    rw [offLit outLow _ (by omega)]; omega
  intro w hw
  rcases List.mem_append.mp hw with hw|hw
  · exact .inl (by have := h.spillInside w hw; omega)
  simp only [snWrites,snResetWrites,snCapacity,file,cnt,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · exact .inl (by omega)
  · exact .inr (.inl ⟨cookN,rfl⟩)
  · exact .inr (.inr (.inr (.inr (by omega))))
  · exact .inr (.inr (.inr (.inr (by omega))))
  · exact .inr (.inr (.inl ⟨f56,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨f40,rfl⟩)))


/-- After the callback all pending and new bytes are committed. -/
theorem overDone {inner : Call} {o : Output} (child : Fwritex.TailChild c inner (Fwritex.setup c))
    (r : SnResult inner (B+8#64) (stringCookie B) (snBuffer B) (D+u64 k) q (2147483646-k) o) :
    SnWriteDone B D L k q c o.store ∧ memLoad o.store (stringFile B) 32=memLoad c.mem (stringFile B) 32 ∧
      memLoad o.store (stringFile B) 8=memLoad c.mem (stringFile B) 8 ∧ KeptBytes c.mem o.store (snWriterWrites B D L) := by
  have low := h.low
  have fit := h.file.fit; have total := h.total; have bound := h.file.bound; have small := h.file.small
  have cnt : snCount inner=(Fwritex.count c).toNat := congrArg BitVec.toNat child.count
  have mem : inner.mem=Fwritex.pushed c := child.memory.trans h.setupEq
  have kept : KeptBytes c.mem o.store _ := (Fwritex.pushFrame c).trans (mem ▸ r.frame)
  have inside := h.overInside child
  have outLow := h.file.out.low
  have dN := h.dstNat
  have view := kept.space
  have frameLoad {x : BitVec 64} {n : Nat} (lo : B.toNat+56≤x.toNat) (hi : x.toNat+n/8≤B.toNat+1328)
      (a1 : x.toNat+n/8≤B.toNat+832 ∨ B.toNat+848≤x.toNat) (a2 : x.toNat+n/8≤B.toNat+904 ∨ B.toNat+912≤x.toNat)
      (a3 : x.toNat+n/8≤B.toNat+888 ∨ B.toNat+896≤x.toNat) : memLoad o.store x n=memLoad c.mem x n := by
    apply kept.load (by omega)
    intro w hw
    rcases inside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact h.file.frame.apartNat (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h.file.frame.apartNat (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h.file.frame.apartNat (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact h.file.frame.apartNat (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact (h.file.frame.apartIn h.file.apart (by omega) (by omega)).sub outLow (by omega) (by omega) |>.symm.symm
  have fld (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) (far : (off+w/8≤40 ∨ 48≤off) ∧ (off+w/8≤56 ∨ 64≤off)) :
      field o.store (stringFile B) off w=field c.mem (stringFile B) off w := by
    unfold field; have n := h.fieldNat off (by omega); apply frameLoad <;> omega
  have flags : memLoad o.store (stringFile B) 32=memLoad c.mem (stringFile B) 32 := by
    have n := h.fileNat; apply frameLoad <;> omega
  have flags8 : memLoad o.store (stringFile B) 8=memLoad c.mem (stringFile B) 8 := by
    have n := h.fileNat; apply frameLoad <;> omega
  have cnt' : (Fwritex.count c).toNat=snCount inner := cnt.symm
  have cursor : memLoad o.store (stringCookie B) 64=D+u64 (k+q+(Fwritex.count c).toNat) := by
    rw [r.dest]; unfold snLast; rw [cnt]; unfold u64; rw [BitVec.add_assoc,←BitVec.ofNat_add]; congr 2; omega
  have room : memLoad o.store (stringCookie B+8#64) 64=u64 (2147483646-(k+q+(Fwritex.count c).toNat)) := by
    rw [r.room,cnt]; congr 1; omega
  have file : SnFile B D L (k+q+(Fwritex.count c).toNat) 0 o.store :=
    ⟨h.file.frame.ofSpace view,h.file.out.ofSpace view,Apart.of_space' view h.file.apart,by omega,by omega,bound,
      (fld 32 64 (by decide) (by decide) (by decide)).trans h.file.wend,
      by rw [show field o.store (stringFile B) 40 64=_ from (child.file.trans h.fp) ▸ r.pos]; simp [u64],
      (child.file.trans h.fp) ▸ r.base,
      (fld 72 64 (by decide) (by decide) (by decide)).trans h.file.write,
      (fld 88 64 (by decide) (by decide) (by decide)).trans h.file.buf,
      (fld 144 32 (by decide) (by decide) (by decide)).trans h.file.lbf,
      (fld 152 64 (by decide) (by decide) (by decide)).trans h.file.cookie,by rw [flags]; exact h.file.flags,
      cursor,room⟩
  have committed : chunk o.store D k=chunk c.mem D k := by
    apply chunkKept kept (by omega)
    intro w hw
    rcases inside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact h.dstAway (by omega) (by omega)
    · exact h.dstAway (by omega) (by omega)
    · exact h.dstAway (by omega) (by omega)
    · exact h.dstAway (by omega) (by omega)
    · exact h.file.out.apartNat (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  have bufN := h.bufferNat
  have oldBuf : chunk (Fwritex.pushed c) (snBuffer B) q=chunk c.mem (snBuffer B) q := by
    apply chunkKept (Fwritex.pushFrame c) (by omega)
    intro w hw; have i := h.spillInside w hw
    exact h.file.frame.apartNat (by omega) (by omega) (by omega) (by omega) (by omega)
  have src : chunk (Fwritex.pushed c) (word inner.args 6) (snCount inner)=chunk c.mem (Fwritex.src c) (Fwritex.count c).toNat := by
    rw [child.source,cnt]
    apply chunkKept (Fwritex.pushFrame c) h.source.1
    intro w hw; have i := h.spillInside w hw
    have sa : Apart c.mem (Fwritex.src c) (Fwritex.count c).toNat B 56 := h.sourceAway (B,56) (by simp)
    exact sa.sub (by omega) (by omega) (by omega)
  have moved := r.bytes
  rw [cnt] at moved
  refine ⟨⟨⟨_,0,by omega,file⟩,?_⟩,flags,flags8,?_⟩
  · rw [file.bytes,h.file.bytes,chunkZero,List.append_nil,show k+q+(Fwritex.count c).toNat=k+(q+(Fwritex.count c).toNat) by omega,
      chunkAppend,committed,moved]
    unfold snContent; rw [mem,oldBuf,cnt',src]; simp only [List.append_assoc,cnt]
  · apply (KeptBytes.refl c.mem _).absorb kept
    intro w hw
    have f := h.fileNat; have cookN := h.cookieNat
    rcases inside w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact ⟨(B,56),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨(stringCookie B,16),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨(stringFile B,232),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨(stringFile B,232),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨(D,L+1),by simp,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩

end SnWriteAt

end ProvableZdr.Llama2c.Musl.Fmt.Print
