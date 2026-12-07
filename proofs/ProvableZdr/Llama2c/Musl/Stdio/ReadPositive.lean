import ProvableZdr.Llama2c.Musl.Stdio.ReadNormalize
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadReply
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem findRead : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn, place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

theorem selectIovec (v : Regs) (m : KernelData) (pos : 0 < (word v 0).toInt)
    (rd : Readable m (word v 4+8) 8) :
    let first := memLoad m (word v 4+8) 64
    ∃ w, StepsLe image 6 (block 5 Fn.__stdio_read.b5 v m)
      (if (word v 0).toNat ≤ first.toNat then block 13 Fn.__stdio_read.b13 w m else block 7 Fn.__stdio_read.b7 w m) ∧
      Keep v w ∧ word w 1 = first ∧ word w 0 = word v 0 ∧ word w 2 = word v 0 := by
  dsimp only
  have nz : Value.get 64 v[0] ≠ 0 := by intro h; change 0 < (Value.get 64 v[0]).toInt at pos; rw [h] at pos; contradiction
  have sign : ¬ (Value.get 64 v[0]).toInt < 0 := by change 0 < (Value.get 64 v[0]).toInt at pos; omega
  have test_ : ∃ u, (block 5 Fn.__stdio_read.b5 v m).blockStep image =
      .next (block 6 Fn.__stdio_read.b6 u m) ∧ Keep v u ∧ word u 0 = word v 0 := by
    rw [Thread.blockStep_enter findRead,Fn.__stdio_read.b5_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,Refine.testFlags_SF,Refine.testFlags_OF,BitVec.msb_eq_toInt,
      decide_eq_false sign,beq_eq_false_iff_ne.mpr nz,Bool.false_or]
    exact ⟨_,rfl,Keep.refl _,rfl⟩
  obtain ⟨u,test_,ku,ax⟩ := test_
  have start := StepsLe.blockAt findRead test_ (by decide : max 1 (Fn.__stdio_read.counts 5).length ≤ 2)
  have sp : word u 4 = word v 4 := congrArg (Value.get 64) ku.2.1
  have side : ∃ w, (block 6 Fn.__stdio_read.b6 u m).blockStep image = .next
      (if (word v 0).toNat ≤ (memLoad m (word v 4+8) 64).toNat then block 13 Fn.__stdio_read.b13 w m else block 7 Fn.__stdio_read.b7 w m) ∧
      Keep u w ∧ word w 1 = memLoad m (word v 4+8) 64 ∧ word w 0 = word v 0 ∧ word w 2 = word v 0 := by
    rw [Thread.blockStep_enter findRead,Fn.__stdio_read.b6_eval]
    unfold word at sp rd ax ⊢
    rw [sp,ax,ite_eq_left rd]
    simp only [Refine.cmpSpec_CF,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt]
    split <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func findRead,Fn.__stdio_read.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;> exact ⟨_,rfl,Keep.refl _,rfl,ax,rfl⟩
  obtain ⟨w,step,k,rcx,rax,rdx⟩ := side
  exact ⟨w,start.trans (StepsLe.blockAt findRead step (by decide : max 1 (Fn.__stdio_read.counts 6).length ≤ 4)),
    ku.trans k,rcx,rax,rdx⟩

/-- A positive short read fits entirely in the user's first iovec. The
callback returns the raw byte count and leaves the post-normalization store intact. -/
theorem first_iovec (c : Call) (v : Regs) (m : KernelData) (reg : Saved c v) (room : FrameReady c m)
    (pos : 0 < (word v 0).toInt) (read : Readable m (word v 4+8) 8)
    (fits : (word v 0).toNat ≤ (memLoad m (word v 4+8) 64).toNat) :
    ∃ o, ExecWithin image 12 (block 5 Fn.__stdio_read.b5 v m) o ∧ c.Returns o ∧ word o.values 0 = word v 0 ∧ o.store = m := by
  obtain ⟨w,route,k,_,_,rdx⟩ := selectIovec v m pos read
  rw [ite_eq_left fits] at route
  obtain ⟨o,done_,ret,out,mem⟩ := epilogue c w m (reg.keep k) room
  exact ⟨o,route.exec done_,ret,out.trans rdx,mem⟩

theorem packPointers (low high : BitVec 64) :
    punpcklSpec 64 (movdSpec 64 128 low) (movdSpec 64 128 high) = high ++ low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold punpcklSpec
  rw [getLsbD_ofLanes _ _ hi,BitVec.getLsbD_append (x := high) (y := low) (i := i)]
  by_cases left : i < 64
  · have z : i/64 = 0 := by omega
    have rem : i%64=i := Nat.mod_eq_of_lt left
    simp [z,rem,lane,movdSpec,hi,left]
  · have one : i/64 = 1 := by omega
    have rem : i%64=i-64 := by omega
    simp [one,rem,lane,movdSpec,hi,left,show i-64 < 64 by omega,show i-64 < 128 by omega]


abbrev lastByte (c : Call) := word c.args 6 + word c.args 2 - 1

/-- Actual buffer and length fields used when a positive result exceeds the
first iovec. The caller's final byte and the first input-buffer byte are both separate
from the FILE metadata. -/
structure BufferReady (c : Call) (v : Regs) (m : KernelData) (buf : BitVec 64) : Prop where
  file : FileAccess m (word c.args 7)
  buffer : memLoad m (word c.args 7+88) 64 = buf
  capacity : memLoad m (word c.args 7+96) 64 = 1024
  source : Readable m buf 1
  destination : Writable code m (lastByte c) 1
  srcApart : Apart m buf 1 (word c.args 7) 232
  dstApart : Apart m (lastByte c) 1 (word c.args 7) 232
  stackFile : ∀ i ∈ ([0,8,16,24] : List Nat), Apart m (c.rsp-BitVec.ofNat 64 i) 8 (word c.args 7) 232
  stackDst : ∀ i ∈ ([0,8,16,24] : List Nat), Apart m (c.rsp-BitVec.ofNat 64 i) 8 (lastByte c) 1
  count : word v 5 = word c.args 2
  dest : word v 12 = word c.args 6

def filled (c : Call) (m : KernelData) (buf ending : BitVec 64) :=
  let packed := memStore m (word c.args 7+8) (ending ++ buf)
  let consumed := memStore packed (word c.args 7+8) (buf+1)
  memStore consumed (lastByte c) (memLoad m buf 8)

/-- The FILE buffer receives the remainder and musl copies its first byte
into the last byte of the caller's range. This is the success path of every
positive scalar read and of a vector read exceeding its first iovec. -/
theorem second_iovec (c : Call) (v : Regs) (m : KernelData) (buf : BitVec 64) (reg : Saved c v)
    (room : FrameReady c m) (h : BufferReady c v m buf) (pos : 0 < (word v 0).toInt)
    (read : Readable m (word v 4+8) 8)
    (more : (memLoad m (word v 4+8) 64).toNat < (word v 0).toNat) :
    let ending := word v 0 - memLoad m (word v 4+8) 64 + buf
    ∃ o, ExecWithin image 28 (block 5 Fn.__stdio_read.b5 v m) o ∧ c.Returns o ∧ word o.values 0 = word c.args 2 ∧
      o.store = filled c m buf ending ∧
      memLoad o.store (word c.args 7+8) 64 = buf+1 ∧ memLoad o.store (word c.args 7+16) 64 = ending ∧
      memLoad o.store (lastByte c) 8 = memLoad m buf 8 := by
  let p := word c.args 7
  let first := memLoad m (word v 4+8) 64
  let ending := word v 0-first+buf
  let pair := memStore m (p+8) (ending ++ buf)
  let taken := memStore pair (p+8) (buf+1)
  let final := filled c m buf ending
  have one : KeptBytes m pair [(p+8,16)] := KeptBytes.store _ _ _
  have two : KeptBytes pair taken [(p+8,8)] := KeptBytes.store _ _ _
  have three : KeptBytes taken final [(lastByte c,1)] := KeptBytes.store _ _ _
  have allWrites := (one.trans two).trans three
  have src (n : Nat) (hn : 8+n ≤ 232) (nz : 0 < n) := h.file.apartFrame h.srcApart 8 n hn nz
  have sameByte : memLoad taken buf 8 = memLoad m buf 8 := by
    apply (one.trans two).load h.source.1
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact src 16 (by decide) (by decide)
    · obtain rfl := List.mem_singleton.mp hr; exact src 8 (by decide) (by decide)
  obtain ⟨u,route,k,rcx,rax,_⟩ := selectIovec v m pos read
  rw [ite_eq_right (Nat.not_le.mpr more)] at route
  have su := reg.keep k
  have stage : ∃ w, (block 7 Fn.__stdio_read.b7 u m).blockStep image = .next (block 14 Fn.__stdio_read.b14 w pair) ∧
      Keep u w ∧ word w 2 = buf := by
    rw [Thread.blockStep_enter findRead,Fn.__stdio_read.b7_eval]
    dsimp only
    have bx : Value.get 64 u[3] = p := su.file
    unfold word at rcx rax
    rw [bx,rcx,rax,image_code]
    erw [ite_eq_left (h.file.readAt 88 8 (by decide) (by decide)),
      ite_eq_left (h.file.readAt 96 8 (by decide) (by decide)),ite_eq_left (h.file.writeAt 8 16 (by decide) (by decide))]
    have b : memLoad m (p+88) 64 = buf := h.buffer
    have size : memLoad m (p+96) 64 = 1024 := h.capacity
    rw [b,size,packPointers]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func findRead,Fn.__stdio_read.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,Keep.refl _,rfl⟩
  obtain ⟨w,stage,kw,dx⟩ := stage
  have sw := su.keep kw
  have regKeep := k.trans kw
  have count : Value.get 64 w[5] = word c.args 2 := (congrArg (Value.get 64) regKeep.2.2.1).trans h.count
  have dest : Value.get 64 w[12] = word c.args 6 := (congrArg (Value.get 64) regKeep.2.2.2.1).trans h.dest
  have copy : ∃ x, (block 14 Fn.__stdio_read.b14 w pair).blockStep image =
      .next (block 8 Fn.__stdio_read.b8 x final) ∧ Keep w x := by
    rw [Thread.blockStep_enter findRead,Fn.__stdio_read.b14_eval]
    dsimp only
    have bx : Value.get 64 w[3] = p := sw.file
    unfold word at dx
    rw [bx,dx,count,dest,image_code]
    erw [ite_eq_left (one.writable (h.file.writeAt 8 8 (by decide) (by decide))),
      ite_eq_left ((one.trans two).readable h.source),ite_eq_left ((one.trans two).writable h.destination)]
    change ∃ x, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func findRead,Fn.__stdio_read.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    change ∃ x, Thread.Outcome.next _ = _ ∧ _
    rw [show memLoad (memStore pair (p+8) (buf+1)) buf 8 = memLoad m buf 8 from sameByte]
    exact ⟨_,rfl,Keep.refl _⟩
  obtain ⟨x,copy,kx⟩ := copy
  have finish : ∃ y, (block 8 Fn.__stdio_read.b8 x final).blockStep image =
      .next (block 13 Fn.__stdio_read.b13 y final) ∧ Keep x y ∧ word y 2 = word c.args 2 := by
    rw [Thread.blockStep_enter findRead,Fn.__stdio_read.b8_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func findRead,Fn.__stdio_read.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,Keep.refl _,(congrArg (Value.get 64) kx.2.2.1).trans count⟩
  obtain ⟨y,finish,ky,rdx⟩ := finish
  have slots (i : Nat) (hi : i ∈ [0,8,16,24]) : ∀ r ∈ ([(p+8,16),(p+8,8),(lastByte c,1)] : List Range),
      Apart m (c.rsp-BitVec.ofNat 64 i) 8 r.1 r.2 := by
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact h.file.apartFrame (h.stackFile i hi) 8 16 (by decide) (by decide)
    · exact h.file.apartFrame (h.stackFile i hi) 8 8 (by decide) (by decide)
    · exact h.stackDst i hi
  obtain ⟨o,last,ret,value,mem⟩ := epilogue c y final ((sw.keep kx).keep ky) (room.kept allWrites slots)
  have steps := ((route.trans (StepsLe.blockAt findRead stage (by decide : max 1 (Fn.__stdio_read.counts 7).length ≤ 9))).trans
      (StepsLe.blockAt findRead copy (by decide : max 1 (Fn.__stdio_read.counts 14).length ≤ 5))).trans
      (StepsLe.blockAt findRead finish (by decide : max 1 (Fn.__stdio_read.counts 8).length ≤ 2))
  refine ⟨o,steps.exec last,ret,value.trans rdx,mem,?_,?_,?_⟩
  · rw [mem]
    have ap := (h.file.apartFrame h.dstApart 8 8 (by decide) (by decide)).symm
    rw [three.load (h.file.readAt 8 8 (by decide) (by decide)).1 (by simpa using Apart.of_space' (one.trans two).space ap)]
    exact memLoad_memStore_kernel code pair _ (by decide) (by decide) _ (one.writable (h.file.writeAt 8 8 (by decide) (by decide)))
  · rw [mem]
    have low := (h.file.readAt 16 8 (by decide) (by decide)).1
    have ap := (h.file.apartFrame h.dstApart 16 8 (by decide) (by decide)).symm
    apply (three.load (n := 64) low (by simpa using Apart.of_space' (one.trans two).space ap)).trans
    apply (two.load (n := 64) low (by simpa using Apart.of_space' one.space (h.file.apartAt 16 8 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)))).trans
    have wide : memLoad pair (p+8) 128 = ending ++ buf :=
      memLoad_memStore_kernel code m _ (by decide) (by decide) _ (h.file.writeAt 8 16 (by decide) (by decide))
    have slice := extractLsb'_memLoad pair (p+8) (n := 128) 64 64 (by decide) (by decide) (by decide)
    rw [wide,BitVec.extractLsb'_append_eq_left] at slice
    have add : p+8+BitVec.ofNat 64 (64/8) = p+16 := by bv_omega
    rw [add] at slice
    exact slice.symm
  · rw [mem]
    exact memLoad_memStore_kernel code taken _ (by decide) (by decide) _ ((one.trans two).writable h.destination)

/-- The normalized positive result from either syscall returns through the same
callback. The readiness hypotheses refer to the concrete post-spill store.
The common short-read case needs only the first iovec length and return frame. -/
theorem positive_reply (c : Call) (scalar : Bool) (v : Regs) (m : KernelData) (buf : BitVec 64)
    (pos : 0 < (word v 0).toInt) (reg : Saved c v)
    (rd : Readable m (word v 4-8) 8) (wr : Writable code m (word v 4-8) 8)
    (room : FrameReady c (spilled scalar v m)) (read : Readable (spilled scalar v m) (word v 4+8) 8)
    (buffer : (memLoad (spilled scalar v m) (word v 4+8) 64).toNat < (word v 0).toNat →
      BufferReady c v (spilled scalar v m) buf) :
    let stage := spilled scalar v m
    let first := memLoad stage (word v 4+8) 64
    let ending := word v 0 - first + buf
    ∃ o, ExecWithin image 46 (fromKernel scalar v m) o ∧ c.Returns o ∧
      if (word v 0).toNat ≤ first.toNat then word o.values 0 = word v 0 ∧ o.store = stage
      else word o.values 0 = word c.args 2 ∧ o.store = filled c stage buf ending ∧
        memLoad o.store (word c.args 7+8) 64 = buf+1 ∧ memLoad o.store (word c.args 7+16) 64 = ending ∧
        memLoad o.store (lastByte c) 8 = memLoad stage buf 8 := by
  dsimp only
  have ok : ¬Musl.ErrorResult (word v 0) := by
    have bound := BitVec.toInt_pos_iff.mp (Int.le_of_lt pos)
    unfold Musl.ErrorResult; bv_omega
  have ready : NormalizerReady scalar v m := ⟨rd,wr,fun h => (ok h).elim⟩
  obtain ⟨w,dst,path,k,sp,rc,_,_,unchanged⟩ := normalize scalar v m ready
  rw [ite_eq_right ok] at rc
  rcases unchanged ok with rfl
  have saved : Saved c w := ⟨sp.trans reg.sp,k.1.trans reg.file,k.2.2.2.1.trans reg.r13,
    k.2.2.2.2.1.trans reg.r14,k.2.2.2.2.2.1.trans reg.r15,k.2.2.2.2.2.2.trans reg.controls⟩
  have read' : Readable _ (word w 4+8) 8 := sp ▸ read
  have pos' : 0 < (word w 0).toInt := rc ▸ pos
  by_cases fits : (word v 0).toNat ≤ (memLoad (spilled scalar v m) (word v 4+8) 64).toNat
  · obtain ⟨o,last,ret,value,mem⟩ := first_iovec c w _ saved room pos' read' (by rwa [sp,rc])
    exact ⟨o,(path.exec last).mono (by decide),ret,by rw [ite_eq_left fits]; exact ⟨value.trans rc,mem⟩⟩
  · have more := Nat.lt_of_not_ge fits
    have enough := buffer more
    have h : BufferReady c w _ buf :=
      { enough with count := k.2.1.trans enough.count, dest := k.2.2.1.trans enough.dest }
    obtain ⟨o,last,ret,value,mem,rpos,rend,byte⟩ := second_iovec c w _ buf saved room h pos' read' (by rwa [sp,rc])
    rw [rc,sp] at mem rend
    exact ⟨o,path.exec last,ret,by rw [ite_eq_right fits]; exact ⟨value,mem,rpos,rend,byte⟩⟩

/-- A model result within the two iovec lengths puts the updated FILE window
inside the real 1,024-byte buffer, including the one-byte remainder case. -/
theorem refill_bounds (buf raw first : BitVec 64) (low : buf.toNat + 1024 ≤ Memory.userLimit)
    (more : first.toNat < raw.toNat) (maxRead : raw.toNat ≤ first.toNat + 1024) :
    (buf+1).toNat = buf.toNat+1 ∧ (raw-first+buf).toNat = buf.toNat+(raw.toNat-first.toNat) ∧
    (buf+1).toNat ≤ (raw-first+buf).toNat ∧ (raw-first+buf).toNat ≤ buf.toNat+1024 := by
  change buf.toNat + 1024 ≤ 0x800000000000 at low
  bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.ReadReply
