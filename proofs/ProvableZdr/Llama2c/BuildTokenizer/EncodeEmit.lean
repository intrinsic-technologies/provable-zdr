import ProvableZdr.Llama2c.BuildTokenizer.EncodeArray
import ProvableZdr.Llama2c.BuildTokenizer.EncodeCodepoint
import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Img.Fn.encode

/-- The writable token outputs are separate from the code point (including
    its terminator). The first three registers are callee-saved at lookup. -/
structure EmitArea (m : KernelData) (base num buf : BitVec 64) (key : List UInt8) : Prop where
  count : Writable Img.image.code m num 4
  countRead : Readable m num 4
  array : Writable Img.image.code m base 4608
  apart : Apart m num 4 base 4608
  string : CString m buf key
  keyCount : Apart m buf (key.length+1) num 4
  keyArray : Apart m buf (key.length+1) base 4608
  injective : AllInjective m

structure EmitAt (v : Regs) (base num buf : BitVec 64) (key : List UInt8) : Prop where
  array : word v 5=base
  count : word v 14=num
  scratch : word v 12=buf
  size : word v 15=BitVec.ofNat 64 key.length

theorem EmitAt.kept {v w base num buf key} (h : EmitAt v base num buf key) (kept : RegistersKeptBut [0,1,2,19] v w) :
    EmitAt w base num buf key := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | exact (congrArg (Value.get 64) (kept.get _ (by decide) (by decide))).trans h.array
                  | exact (congrArg (Value.get 64) (kept.get _ (by decide) (by decide))).trans h.count
                  | exact (congrArg (Value.get 64) (kept.get _ (by decide) (by decide))).trans h.scratch
                  | exact (congrArg (Value.get 64) (kept.get _ (by decide) (by decide))).trans h.size

theorem tokenIndex {size : Nat} (cap : size≤1152) :
    (BitVec.ofNat 32 size).signExtend 64=BitVec.ofNat 64 size ∧
    (BitVec.ofNat 64 size <<< 2)=BitVec.ofNat 64 (4*size) := by
  constructor
  · rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
    · apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
      rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,←BitVec.ofNat_mul,Nat.mul_comm]

theorem EmitRegs.slot {v w m base num ids} (args : EmitRegs v w m) (st : Stored m base num ids)
    (bp : word v 5=base) (rc : word v 14=num) (cap : ids.length≤1152) :
    (word w 1).setWidth 32=BitVec.ofNat 32 (ids.length+1) ∧ word w 2=Assistant.cell base ids.length := by
  obtain ⟨wide,scale⟩ := tokenIndex cap
  refine ⟨?_,?_⟩
  · rw [args.count]; unfold emitCount; rw [rc,st.number,wide]
    change (((BitVec.ofNat 64 ids.length+BitVec.ofNat 64 1).setWidth 32).setWidth 64).setWidth 32=_
    rw [←BitVec.ofNat_add]; simp
  · rw [args.dest]; unfold emitDest; rw [bp,rc,st.number,wide,scale]; rfl

private theorem offsetByte {k buf key} (str : CString k buf key) {i : Nat} (hi : i<key.length) :
    Readable k (buf+BitVec.ofNat 64 i) 1 ∧ memLoad k (buf+BitVec.ofNat 64 i) 8=key[i].toBitVec := by
  have loc := toNat_add_ofNat str.2.1.1 (by omega : i<key.length+1)
  have val := str.2.2 i (by simp; omega)
  rw [List.getElem_append_left hi] at val
  exact ⟨str.2.1.sub (by omega) (by omega),val⟩

private theorem arrayFrame {m k base num ids key buf} (area : EmitArea m base num buf key)
    (cap : ids<1152) (kept : KeptBytes m k [(num,4),(Assistant.cell base ids,4)]) :
    KeptBytes m k [(num,4),(base,4608)] := by
  have loc : (Assistant.cell base ids).toNat=base.toNat+4*ids := toNat_add_ofNat area.array.1 (by omega : 4*ids<4608)
  apply (KeptBytes.refl m _).absorb kept
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨(num,4),by simp,Nat.le_refl _,Nat.le_refl _,area.count.1⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact ⟨(base,4608),by simp,by change base.toNat≤(Assistant.cell base ids).toNat; omega,
      by change (Assistant.cell base ids).toNat+4≤base.toNat+4608; omega,area.array.1⟩

/-- Execute the stores of one unrolled fallback site, retaining the scratch
    bytes, the exact token prefix, and the write footprint for the next site. -/
theorem byteAppend {m v base num buf key ids} (area : EmitArea m base num buf key) (reg : EmitAt v base num buf key)
    (st : Stored m base num ids) (s : Frames) (a : ByteSite) (bound : a.offset<key.length) (cap : ids.length<1152)
    (firstCount : a=.first → (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (firstDest : a=.first → word v 2=Assistant.cell base ids.length) :
    let k := a.store v m
    ∃ w, (block (39+a.offset) a.body v m s).blockStep Img.image=.next
      (if a.more v then block (40+a.offset) a.nextBody w k s else block 43 b43 w k s) ∧
      RegistersKeptBut [0,1,2,19] v w ∧ EmitArea k base num buf key ∧
      Stored k base num (ids++[key[a.offset].toNat+3]) ∧ KeptBytes m k [(num,4),(base,4608)] := by
  dsimp only
  have src : a.source v=buf+BitVec.ofNat 64 a.offset := by unfold ByteSite.source; rw [reg.scratch]
  obtain ⟨rd,byte⟩ := offsetByte area.string bound
  obtain ⟨ext,scale⟩ := tokenIndex (Nat.le_of_lt cap)
  have dst : a.dest v m=Assistant.cell base ids.length := by
    cases a
    · exact firstDest rfl
    all_goals unfold ByteSite.dest; rw [reg.array,reg.count,st.number,ext,scale]; rfl
  have loc : (Assistant.cell base ids.length).toNat=base.toNat+4*ids.length := toNat_add_ofNat area.array.1 (by omega : 4*ids.length<4608)
  have wr : Writable Img.image.code m (Assistant.cell base ids.length) 4 := area.array.sub (by omega) (by omega)
  obtain ⟨w,path,held⟩ := fallbackStep a v m s ⟨src ▸ rd,reg.count ▸ area.countRead,reg.count ▸ area.count,dst ▸ wr⟩
  have kept := a.frame v m
  rw [reg.count,dst] at kept
  have frame := arrayFrame area cap kept
  have str : CString (a.store v m) buf key := Trinkle.unchangedString area.string frame (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact area.keyCount
    · exact List.mem_singleton.mp hr ▸ area.keyArray)
  refine ⟨w,path,held,⟨frame.writable area.count,frame.readable area.countRead,frame.writable area.array,
    Apart.of_space' frame.space area.apart,str,Apart.of_space' frame.space area.keyCount,
    Apart.of_space' frame.space area.keyArray,area.injective.of_space frame.space⟩,?_,frame⟩
  exact st.fallback a key[a.offset] cap reg.count reg.array firstCount firstDest (src ▸ byte)
    area.count area.array area.apart area.injective

private def successor : ByteSite → ByteSite
  | .first => .second | .second => .third | .third => .fourth | .fourth => .fourth

private theorem byteBranch (a : ByteSite) {v : Regs} {n : Nat} (inside : a.offset<n) (lim : n≤4)
    (size : word v 15=BitVec.ofNat 64 n) : a.more v=decide (a.offset+1<n) := by
  have cases_ : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases cases_ with rfl|rfl|rfl|rfl <;> cases a <;>
    simp_all only [ByteSite.offset,ByteSite.more] <;> first | rfl | omega

private theorem nextSite {a : ByteSite} (small : a.offset+1<4) :
    (successor a).offset=a.offset+1 ∧ (successor a).body=a.nextBody ∧ successor a≠.first := by
  cases a <;> simp_all [ByteSite.offset,ByteSite.body,ByteSite.nextBody,successor]

private def byteId (b : UInt8) := b.toNat+3

private theorem byteWalk (s : Frames) {base num buf key} (lim : key.length≤4) (rest : List UInt8)
    {m v} {a : ByteSite} {prefix_ b ids} (splitKey : key=prefix_++b::rest) (offset : a.offset=prefix_.length)
    (area : EmitArea m base num buf key) (reg : EmitAt v base num buf key) (st : Stored m base num ids)
    (fits : ids.length+(b::rest).length≤1152)
    (firstCount : a=.first → (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (firstDest : a=.first → word v 2=Assistant.cell base ids.length) :
    ∃ w k, StepsLe Img.image (8*(b::rest).length) (block (39+a.offset) a.body v m s) (block 43 b43 w k s) ∧
      RegistersKeptBut [0,1,2,19] v w ∧ EmitArea k base num buf key ∧
      Stored k base num (ids++(b::rest).map byteId) ∧ KeptBytes m k [(num,4),(base,4608)] := by
  induction rest generalizing m v a prefix_ b ids
  all_goals
      have inside : a.offset<key.length := by simp [splitKey,offset]
      have cap : ids.length<1152 := by simp only [List.length_cons] at fits; omega
      have head : key[a.offset]=b := by
        simp only [splitKey,offset,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
      obtain ⟨x,path,held,area',out,fr⟩ := byteAppend area reg st s a inside cap firstCount firstDest
      simp only [head] at out
      have first := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn path
        (show max 1 (counts (39+a.offset)).length≤8 by cases a <;> decide)
      rw [byteBranch a inside lim reg.size] at first
  case nil =>
    have end_ : key.length=a.offset+1 := by simp [splitKey,offset]
    simp only [end_,Nat.lt_irrefl,decide_false,Bool.false_eq_true,↓reduceIte] at first
    exact ⟨x,_,first,held,area',out,fr⟩
  case cons c cs ih =>
    have onward : a.offset+1<key.length := by simp [splitKey,offset]
    simp only [onward,decide_true,↓reduceIte] at first
    obtain ⟨ix,body,notFirst⟩ := nextSite (by omega : a.offset+1<4)
    have continuationKey : key=(prefix_++[b])++c::cs := by simp [splitKey]
    obtain ⟨w,k,path',kept,done_,stored,frame⟩ := ih continuationKey
      (by simp [ix,offset] : (successor a).offset=(prefix_++[b]).length) area' (reg.kept held) out
      (by simp at fits ⊢; omega) (fun h => (notFirst h).elim) (fun h => (notFirst h).elim)
    have pathEq : 39+(successor a).offset=40+a.offset := by omega
    rw [pathEq,body] at path'
    have frame' := fr.absorb frame (fun r hr => ⟨r,hr,Nat.le_refl _,Nat.le_refl _,by
      rcases List.mem_cons.mp hr with rfl|hr
      · exact area.count.1
      · exact List.mem_singleton.mp hr ▸ area.array.1⟩)
    exact ⟨w,k,(first.trans path').mono (by simp; omega),fun i hi => (kept i hi).trans (held i hi),done_,
      by simpa [byteId,List.append_assoc] using stored,frame'⟩

/-- An entire fallback for a missed key reaches the input update after
    writing exactly its unsigned bytes plus three, in order. -/
theorem fallbackRun {m v base num buf key ids} (s : Frames) (area : EmitArea m base num buf key)
    (reg : EmitAt v base num buf key) (st : Stored m base num ids) (nonempty : 0<key.length)
    (cap : key.length≤4) (fits : ids.length+key.length≤1152)
    (firstCount : (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (firstDest : word v 2=Assistant.cell base ids.length) :
    ∃ w k, StepsLe Img.image (8*key.length) (block 39 b39 v m s) (block 43 b43 w k s) ∧
      RegistersKeptBut [0,1,2,19] v w ∧ EmitArea k base num buf key ∧
      Stored k base num (ids++key.map (fun b => b.toNat+3)) ∧ KeptBytes m k [(num,4),(base,4608)] := by
  cases key with
  | nil => contradiction
  | cons b rest => exact byteWalk s cap rest (a:=.first) (prefix_:=[]) rfl rfl area reg st fits (fun _ => firstCount) (fun _ => firstDest)

/-- A vocabulary hit writes its returned ID and reads the next input byte
    after those stores. The footprint includes the count and token array. -/
theorem hitAppend {m v base num buf key ids} (s : Frames) (area : EmitArea m base num buf key)
    (st : Stored m base num ids) (rc : word v 14=num) (id : Nat) (cap : ids.length<1152)
    (value : word v 0=BitVec.ofNat 64 id) (n : (word v 1).setWidth 32=BitVec.ofNat 32 (ids.length+1))
    (ptr : word v 2=Assistant.cell base ids.length) (peek : Readable m (word v 3+1) 1) :
    let k := pushId m base num ids.length id
    ∃ w, (block 31 b31 v m s).blockStep Img.image=.next (block 32 b32 w k s) ∧
      word w 0=(memLoad k (word v 3+1) 8).setWidth 64 ∧ RegistersKeptBut [0] v w ∧
      Stored k base num (ids++[id]) ∧ KeptBytes m k [(num,4),(base,4608)] := by
  dsimp only
  have loc : (Assistant.cell base ids.length).toNat=base.toNat+4*ids.length := toNat_add_ofNat area.array.1 (by omega : 4*ids.length<4608)
  have wr : Writable Img.image.code m (Assistant.cell base ids.length) 4 := area.array.sub (by omega) (by omega)
  have fr := (KeptBytes.store m num (BitVec.ofNat 32 (ids.length+1))).trans (KeptBytes.store _ (Assistant.cell base ids.length) (BitVec.ofNat 32 id))
  have frame := arrayFrame area cap fr
  have r14 : Value.get 64 v[14]=num := rc
  have r2 : Value.get 64 v[2]=Assistant.cell base ids.length := ptr
  have r1 : (Value.get 64 v[1]).setWidth 32=BitVec.ofNat 32 (ids.length+1) := n
  have r0 : (Value.get 64 v[0]).setWidth 32=BitVec.ofNat 32 id := by
    change (word v 0).setWidth 32=_; rw [value,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  unfold word at peek
  rw [Thread.blockStep_enter encodeFn,b31_eval]
  simp only [r14,r2,r1,r0,area.count,writable_memStore_iff,wr,readable_memStore_iff,peek,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,rfl,by program_kept_but,st.appendId id cap area.count area.array area.apart area.injective,frame⟩

theorem fallbackPeek (v : Regs) (m : KernelData) (s : Frames) (peek : Readable m (word v 3+1) 1) :
    ∃ w, (block 43 b43 v m s).blockStep Img.image=.next (block 32 b32 w m s) ∧
      word w 0=(memLoad m (word v 3+1) 8).setWidth 64 ∧ RegistersKeptBut [0] v w := by
  unfold word at peek
  rw [Thread.blockStep_enter encodeFn,b43_eval]
  simp only [peek,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,rfl,by program_kept_but⟩

theorem advanceInput {v m tail} (s : Frames) (str : CString m (word v 3+1) tail)
    (ax : word v 0=(memLoad m (word v 3+1) 8).setWidth 64) :
    ∃ w, (block 32 b32 v m s).blockStep Img.image=.next
      (if tail=[] then block 5 b5 w m s else block 33 b33 w m s) ∧
      word w 3=word v 3+1 ∧ word w 0=(tail.headD 0).toBitVec.setWidth 64 ∧ RegistersKeptBut [3,19] v w := by
  rw [str.head.2] at ax
  have low : (Value.get 64 v[0]).setWidth 8=(tail.headD 0).toBitVec := by
    change (word v 0).setWidth 8=_; rw [ax]; simp
  rw [Thread.blockStep_enter encodeFn,b32_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,low]
  cases tail with
  | nil =>
    simp only [List.headD_nil,↓reduceIte]
    exact ⟨_,rfl,rfl,ax,by program_kept_but⟩
  | cons c cs =>
    have no : (c.toBitVec == 0)=false := beq_eq_false_iff_ne.mpr str.head_nonzero
    simp only [List.headD_cons,no,Bool.false_eq_true,List.cons_ne_nil,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,ax,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
