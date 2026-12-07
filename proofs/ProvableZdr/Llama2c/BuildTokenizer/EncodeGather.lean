import ProvableZdr.Llama2c.Musl.Fmt.Region
import ProvableZdr.Llama2c.BuildTokenizer.EncodeUtf8
import ProvableZdr.Llama2c.BuildTokenizer.RecordFinish
import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

/-- The current scratch prefix need not have a terminator before the first
    iteration. Only bytes before the append position are used. -/
def Prefix (m : KernelData) (p : BitVec 64) (bs : List UInt8) : Prop :=
  0 ∉ bs ∧ ∀ j (h : j<bs.length), memLoad m (p+BitVec.ofNat 64 j) 8=bs[j].toBitVec

theorem Prefix.ofString {m p bs} (str : CString m p bs) : Prefix m p bs := by
  refine ⟨str.1,fun j hj => ?_⟩
  have h := str.2.2 j (by simp; omega)
  simpa only [List.getElem_append_left hj] using h

def gatherStore (m : KernelData) (p : BitVec 64) (n : Nat) (b : UInt8) :=
  memStore (memStore m (p+BitVec.ofNat 64 n) b.toBitVec) (p+BitVec.ofNat 64 (n+1)) (0#8)

theorem gatherString {m p pre b} (buf : Musl.Fmt.Region m p 57) (inj : AllInjective m)
    (old : Prefix m p pre) (short : pre.length<4) (nz : b≠0) :
    CString (gatherStore m p pre.length b) p (pre++[b]) := by
  let k := memStore m (p+BitVec.ofNat 64 pre.length) b.toBitVec
  have after := buf.store (p+BitVec.ofNat 64 pre.length) b.toBitVec
  have len : (pre++[b]).length=pre.length+1 := by simp
  have rd : Readable k p ((pre++[b]).length+1) := after.read.sub (by omega) (by rw [len]; omega)
  have wr := after.writeAt (pre++[b]).length 1 (by rw [len]; omega) (by decide)
  rw [gatherStore,←len]
  apply Build.terminated rd wr (inj.of_space (space_memStore ..)) (by simpa using And.intro old.1 (Ne.symm nz))
  intro j hj
  by_cases before : j<pre.length
  · rw [List.getElem_append_left before]
    exact (buf.load_store_apart (r:=8) j pre.length b.toBitVec (by omega) (by omega) (by decide) (by decide) (.inl (by omega))).trans (old.2 j before)
  · obtain rfl : j=pre.length := by omega
    simpa using buf.load_store_self pre.length (by decide) (by decide) (by omega) (by decide) b.toBitVec

/-- Physical state at the first store of one nonempty input group. RBX
    points at the next byte to copy, and R15 already counts that byte. -/
structure GatherState (m : KernelData) (v : Regs) (pre : List UInt8) (b : UInt8) (rest : List UInt8) : Prop where
  scratch : Musl.Fmt.Region m (word v 12) 57
  injective : AllInjective m
  raw : Prefix m (word v 12) pre
  text : CString m (word v 3) (b::rest)
  apart : Apart m (word v 3) ((b::rest).length+1) (word v 12) 57
  byte : (word v 0).setWidth 8=b.toBitVec
  dest : word v 2=word v 12+BitVec.ofNat 64 pre.length
  size : word v 15=BitVec.ofNat 64 (pre.length+1)
  flag : (word v 1).setWidth 8=(if pre.length+1=4 then 0 else 1)
  short : pre.length<4

theorem GatherState.step {m v pre b rest} (h : GatherState m v pre b rest) (s : Frames) :
    let k := gatherStore m (word v 12) pre.length b
    ∃ w, (block 35 b35 v m s).blockStep Img.image=.next
        (if continuation (rest.headD 0).toBitVec then block 36 b36 w k s else block 28 b28 w k s) ∧
      word w 0=(rest.headD 0).toBitVec.setWidth 64 ∧ RegistersKeptBut [0,2,19] v w ∧
      CString k (word v 12) (pre++[b]) ∧ CString k (word v 3+1) rest := by
  dsimp only
  have cap := h.short
  have rd := h.text.tail.head
  have cursor : (word v 3+1).toNat=(word v 3).toNat+1 := toNat_add_ofNat h.text.2.1.1 (show 1<(b::rest).length+1 by simp)
  have sep : Apart m (word v 3+1) (rest.length+1) (word v 12) 57 :=
    (h.apart.symm.sub h.text.2.1.1 (by omega) (by simp at *; omega)).symm
  have one := (sep.symm.sub h.text.tail.2.1.1 (Nat.le_refl _) (by omega : (word v 3+1).toNat+1≤(word v 3+1).toNat+(rest.length+1))).symm
  have room : AppendRoom v m := ⟨h.dest ▸ h.scratch.writeAt _ _ (by omega) (by decide),rd.1,
    h.dest ▸ h.scratch.apartOut one _ _ (by omega) (by decide),h.size ▸ h.scratch.writeAt _ _ (by omega) (by decide)⟩
  obtain ⟨w,path,ax,held⟩ := appendByte v m s room
  have mem : scratchTerminated v m=gatherStore m (word v 12) pre.length b := by
    unfold scratchTerminated scratchByte gatherStore; rw [h.dest,h.byte,h.size]
  rw [mem,rd.2] at path
  rw [rd.2] at ax
  refine ⟨w,path,ax,held,gatherString h.scratch h.injective h.raw cap (by intro z; exact h.text.1 (z ▸ List.mem_cons_self)),?_⟩
  apply Trinkle.unchangedString h.text.tail ((KeptBytes.store _ _ b.toBitVec).trans (KeptBytes.store _ _ (0#8)))
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact h.scratch.apartOut sep _ 1 (by omega) (by decide)
  · obtain rfl := List.mem_singleton.mp hr
    exact h.scratch.apartOut sep _ 1 (by omega) (by decide)

theorem gatherFrame {m p n b} (buf : Musl.Fmt.Region m p 57) (short : n<4) :
    KeptBytes m (gatherStore m p n b) [(p,57)] := by
  have lo := buf.low
  have one := toNat_add_ofNat buf.low (by omega : n<57)
  have two := toNat_add_ofNat buf.low (by omega : n+1<57)
  have old := KeptBytes.refl m [(p,57)]
  have first := old.extend (KeptBytes.store _ _ b.toBitVec) (List.mem_singleton_self _)
    (show p.toNat≤(p+BitVec.ofNat 64 n).toNat by omega) (by omega) lo
  exact first.extend (KeptBytes.store _ _ (0#8)) (List.mem_singleton_self _)
    (show p.toNat≤(p+BitVec.ofNat 64 (n+1)).toNat by omega) (by omega) lo

structure Gathered (m : KernelData) (v : Regs) (pre input taken rest : List UInt8) (k : KernelData) (w : Regs) : Prop where
  split : taken++rest=input
  nonempty : 0<taken.length
  length : (pre++taken).length≤4
  key : CString k (word w 12) (pre++taken)
  tail : CString k (word w 3+1) rest
  count : word w 15=BitVec.ofNat 64 (pre++taken).length
  cursor : word w 3=word v 3+BitVec.ofNat 64 (taken.length-1)
  kept : RegistersKeptBut [0,1,2,3,15,19] v w
  frame : KeptBytes m k [(word v 12,57)]
  stop : continuation (rest.headD 0).toBitVec=false ∨ (pre++taken).length=4

private theorem proj {v w : Regs} {l : List Nat} (keep : RegistersKeptBut l v w) (i : Nat) (hi : i<Reg.count) (hl : i∉l) :
    word w i hi=word v i hi := congrArg (Value.get 64) (keep.get i hi hl)

set_option maxRecDepth 8000 in
/-- Consume exactly the next group of one to four bytes and arrive at the
    code-point search. Bytes in the tail need not be well-formed UTF-8. -/
theorem gatherLoop (s : Frames) {m v pre b rest} (h : GatherState m v pre b rest) :
    ∃ w k taken tail, StepsLe Img.image (15*(4-pre.length)) (block 35 b35 v m s) (block 28 b28 w k s) ∧
      Gathered m v pre (b::rest) taken tail k w := by
  generalize fuelEq : 4-pre.length=fuel
  induction fuel generalizing m v pre b rest with
  | zero => have := h.short; omega
  | succ n ih =>
    let k := gatherStore m (word v 12) pre.length b
    have fr : KeptBytes m k [(word v 12,57)] := gatherFrame h.scratch h.short
    obtain ⟨x,step,ax,kept,key,tail⟩ := h.step s
    have first := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 35).length≤7)
    have cap := h.short
    have single (w : Regs) (held : RegistersKeptBut [0,2,19] v w)
        (stop : continuation (rest.headD 0).toBitVec=false ∨ pre.length+1=4) :
        Gathered m v pre (b::rest) [b] rest k w := by
      have ptr := proj held 12 (by decide) (by decide)
      have cur := proj held 3 (by decide) (by decide)
      exact ⟨rfl,by simp,by simp; omega,ptr ▸ key,cur ▸ tail,
        by rw [proj held 15 (by decide) (by decide),h.size]; simp,
        by simpa using cur,fun i hi => held i (by intro e; apply hi; simp_all),fr,by simpa using stop⟩
    by_cases cont : continuation (rest.headD 0).toBitVec=true
    · rw [ite_eq_left cont] at first
      obtain ⟨y,gate,gkeep⟩ := lengthGate x k s
      have second := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn gate (by decide : max 1 (counts 36).length≤2)
      have held : RegistersKeptBut [0,2,19] v y := fun i hi =>
        (gkeep i (by intro e; apply hi; simp_all)).trans (kept i hi)
      have flag := congrArg (BitVec.setWidth 8) (proj kept 1 (by decide) (by decide))
      rw [flag,h.flag] at second
      by_cases full : pre.length+1=4
      · simp only [full,↓reduceIte] at second
        exact ⟨y,k,[b],rest,(first.trans second).mono (by omega),single y held (.inr full)⟩
      · simp only [full,↓reduceIte] at second
        cases rest with
        | nil => contradiction
        | cons c cs =>
          obtain ⟨z,third,cursor,size,dest,flag',more⟩ := extendGroup y k s
          have cur : word z 3=word v 3+1 := cursor.trans (congrArg (·+1) (proj held 3 (by decide) (by decide)))
          have buf : word z 12=word v 12 := (proj more 12 (by decide) (by decide)).trans (proj held 12 (by decide) (by decide))
          have prev : word y 15=BitVec.ofNat 64 (pre.length+1) := (proj held 15 (by decide) (by decide)).trans h.size
          have len : (pre++[b]).length=pre.length+1 := by simp
          have idx : word y 15+1=BitVec.ofNat 64 ((pre++[b]).length+1) := by rw [prev,len,BitVec.ofNat_add (pre.length+1) 1]; rfl
          have neg : BitVec.ofNat 64 ((pre++[b]).length+1)=4 ↔ (pre++[b]).length+1=4 := by
            constructor
            · intro eq
              have n := congrArg BitVec.toNat eq
              change ((pre++[b]).length+1)%(2^64)=4 at n
              omega
            · rintro eq; rw [eq]; rfl
          have after : GatherState k z (pre++[b]) c cs := by
            refine ⟨buf ▸ h.scratch.ofSpace fr.space,h.injective.of_space fr.space,buf ▸ Prefix.ofString key,
              cur ▸ tail,?_,?_,?_,size.trans idx,?_,by omega⟩
            · rw [cur,buf]
              have a : (word v 3+1).toNat=(word v 3).toNat+1 :=
                toNat_add_ofNat h.text.2.1.1 (show 1<(b::c::cs).length+1 by simp)
              exact Apart.of_space' fr.space (h.apart.symm.sub h.text.2.1.1 (by omega) (by simp at *; omega)).symm
            · rw [proj more 0 (by decide) (by decide),proj gkeep 0 (by decide) (by decide),ax]
              simp
            · rw [dest,buf,proj held 12 (by decide) (by decide),prev,len]
            · rw [flag',idx]; simp only [neg]
          obtain ⟨w,k',t,rest,path,out⟩ := ih after (by omega)
          have keepAll : RegistersKeptBut [0,1,2,3,15,19] v w := by
            intro i hi
            exact (out.kept i hi).trans ((more i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)))
          have mem' := out.frame
          rw [buf] at mem'
          have post : Gathered m v pre (b::c::cs) (b::t) rest k' w := by
            have eq : pre++b::t=(pre++[b])++t := by simp
            refine ⟨congrArg (b::·) out.split,by simp,eq ▸ out.length,eq ▸ out.key,out.tail,eq ▸ out.count,?_,keepAll,
              fr.extend mem' (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _) h.scratch.low,eq ▸ out.stop⟩
            rw [out.cursor,cur]
            have pos := out.nonempty
            have dist : 1+(t.length-1)=(b::t).length-1 := by simp; omega
            change word v 3+BitVec.ofNat 64 1+BitVec.ofNat 64 (t.length-1)=_
            rw [BitVec.add_assoc,←BitVec.ofNat_add,dist]
          exact ⟨w,k',b::t,rest,(((first.trans second).trans third).trans path).mono (by omega),post⟩
    · rw [ite_eq_right cont] at first
      exact ⟨x,k,[b],rest,first.mono (by omega),single x kept (.inl (Bool.eq_false_iff.mpr cont))⟩

private def Begin (v w : Regs) : Prop := word w 2=word v 12 ∧ word w 15=1 ∧
  (word w 1).setWidth 8=1 ∧ RegistersKeptBut [1,2,15,19,20,21] v w

private theorem beginGroup (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, StepsLe Img.image 11 (block 33 b33 v m s) (block 35 b35 w m s) ∧ Begin v w := by
  have following : ∃ x, (block 33 b33 v m s).blockStep Img.image=.next
      (if ((word v 0).setWidth 32 &&& 192)==128 then block 44 b44 x m s else block 34 b34 x m s) ∧
      RegistersKeptBut [2,19] v x := by
    rw [Thread.blockStep_enter encodeFn,b33_eval]
    simp only [cmpSpec_ZF,word]
    by_cases h : (((Value.get 64 v[0]).setWidth 32 &&& 192) == 128)=true <;>
      simp only [h,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
      exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨x,step,held⟩ := following
  have first := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 33).length≤4)
  have x12 := proj held 12 (by decide) (by decide)
  split at first
  · have reset : ∃ y, (block 44 b44 x m s).blockStep Img.image=.next (block 38 b38 y m s) ∧
        word y 15=0 ∧ RegistersKeptBut [15,19,20,21] x y := by
      rw [Thread.blockStep_enter encodeFn,b44_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      exact ⟨_,rfl,rfl,by program_kept_but⟩
    obtain ⟨y,rst,count,keep⟩ := reset
    have start : ∃ w, (block 38 b38 y m s).blockStep Img.image=.next (block 35 b35 w m s) ∧ Begin y w := by
      change Value.get 64 y[15]=0 at count
      rw [Thread.blockStep_enter encodeFn,b38_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      refine ⟨_,rfl,?_,?_,?_,by program_kept_but⟩
      · change Value.get 64 y[12]+Value.get 64 y[15]=Value.get 64 y[12]; rw [count]; exact BitVec.add_zero _
      · change Value.get 64 y[15]+1=_; rw [count]; rfl
      · change (mergeGPR 8 _ _).setWidth 8=1; rw [setWidth_mergeGPR8,count]; rfl
    obtain ⟨w,start,dx,n,flag,kept⟩ := start
    exact ⟨w,((first.trans (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn rst (by decide : max 1 (counts 44).length≤2))).trans
      (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn start (by decide : max 1 (counts 38).length≤5))),dx.trans ((proj keep 12 (by decide) (by decide)).trans x12),
      n,flag,fun i hi => (kept i hi).trans ((keep i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)))⟩
  · have start : ∃ w, (block 34 b34 x m s).blockStep Img.image=.next (block 35 b35 w m s) ∧ Begin x w := by
      rw [Thread.blockStep_enter encodeFn,b34_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
      exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩
    obtain ⟨w,start,dx,n,flag,kept⟩ := start
    exact ⟨w,(first.trans (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn start (by decide : max 1 (counts 34).length≤3))).mono (by decide),
      dx.trans x12,n,flag,fun i hi => (kept i hi).trans (held i (by intro e; apply hi; simp_all))⟩

/-- Both input branches put the scratch base in RDX at the first byte store. -/
theorem firstScratchStore (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, StepsLe Img.image 11 (block 33 b33 v m s) (block 35 b35 w m s) ∧ word w 2=word v 12 := by
  obtain ⟨w,path,dx,_⟩ := beginGroup v m s
  exact ⟨w,path,dx⟩

/-- The input-loop entry handles both a leading byte and a stray continuation.
    Both paths begin with an empty scratch prefix, as required after a lookup. -/
theorem inputGroup (s : Frames) {m v b rest} (buf : Musl.Fmt.Region m (word v 12) 57) (inj : AllInjective m)
    (str : CString m (word v 3) (b::rest)) (apart : Apart m (word v 3) ((b::rest).length+1) (word v 12) 57)
    (byte : (word v 0).setWidth 8=b.toBitVec) :
    ∃ w k taken tail, StepsLe Img.image 71 (block 33 b33 v m s) (block 28 b28 w k s) ∧
      taken++tail=b::rest ∧ 0<taken.length ∧ taken.length≤4 ∧ CString k (word w 12) taken ∧
      CString k (word w 3+1) tail ∧ word w 15=BitVec.ofNat 64 taken.length ∧
      word w 3=word v 3+BitVec.ofNat 64 (taken.length-1) ∧
      RegistersKeptBut [0,1,2,3,15,19,20,21] v w ∧ KeptBytes m k [(word v 12,57)] ∧
      (continuation (tail.headD 0).toBitVec=false ∨ taken.length=4) := by
  obtain ⟨x,start,dx,n,flag,held⟩ := beginGroup v m s
  have ptr := proj held 12 (by decide) (by decide)
  have cur := proj held 3 (by decide) (by decide)
  have state : GatherState m x [] b rest :=
    ⟨ptr ▸ buf,inj,⟨by simp,by simp⟩,cur ▸ str,ptr ▸ cur ▸ apart,
      (congrArg (BitVec.setWidth 8) (proj held 0 (by decide) (by decide))).trans byte,
      by simpa [ptr] using dx,n,flag,by decide⟩
  obtain ⟨w,k,t,r,body,out⟩ := gatherLoop s state
  exact ⟨w,k,t,r,start.trans body,out.split,out.nonempty,out.length,out.key,out.tail,out.count,cur ▸ out.cursor,
    fun i hi => (out.kept i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)),ptr ▸ out.frame,out.stop⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
