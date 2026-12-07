import ProvableZdr.Mallocng.Public.MapWrapper
import ProvableZdr.Mallocng.Public.SlotCaller
import ProvableZdr.Llama2c.Musl.Stdio.VectorLayout

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot (SavedWords)

/-- Public stack and thread-local ranges kept across the allocator wrappers. -/
structure CallerMemory (c : HeapCall) (m : KernelData) (H : HeapState) : Prop extends MemoryState c m H where
  read : Readable m (scratchBase c) stackScratch
  write : Writable image.code m (scratchBase c) stackScratch
  stackRegions : ∀ r∈H.regions, NumDisjoint r.range (scratchBase c,stackScratch+8)
  tlsRegions : ∀ r∈H.regions, NumDisjoint (c.tp,8) r.range
  errnoRegions : ∀ r∈H.regions, NumDisjoint (errnoAddr c.tp,4) r.range

def mapWrites (c : HeapCall) (offset : Nat) : List Range :=
  [(c.call.rsp-BitVec.ofNat 64 offset,64),(errnoAddr c.tp,4)]

/-- Public frame common to the two heap mmap sites. Bytes above the
64-byte wrapper frame include the malloc saves and any caller spills. -/
theorem mapped_caller {c H m z ax owner pages extra} (offset : Nat) (low : 112 ≤ offset) (high : offset ≤ stackScratch)
    (hp : HeapPre c c.call.args c.call.mem) (old : CallerMemory c m H)
    (eff : GroupEffect c.E H m z ax owner pages extra (mapWrites c offset)) :
    CallerMemory c z (mapHeap H extra) ∧ ∀ k n : Nat, k+64 ≤ offset → n/8 ≤ k+8 →
      memLoad z (c.call.rsp-BitVec.ofNat 64 k) n = memLoad m (c.call.rsp-BitVec.ofNat 64 k) n := by
  let J := mapHeap H extra
  have mem := old.toMemoryState
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have sub := stack_within (i:=offset) (n:=64) hp (by omega) high
  have ext {w : Range} (h : Within w (scratchBase c,stackScratch)) :
      Within w (scratchBase c,stackScratch+8) := ⟨h.1,by have := h.2;dsimp only at *;omega⟩
  have protectRange {w : Range} (pos : 0<w.2) (rd : Readable m w.1 w.2)
      (oldSep : ∀ r∈H.regions, NumDisjoint w r.range) : ∀ r∈J.regions, NumDisjoint w r.range := by
    intro r hr; rcases List.mem_append.mp hr with hr|hr
    · exact oldSep r hr
    · rcases eff.layout with ⟨_,e⟩|⟨place,e⟩
      · rw [e] at hr;cases hr
      · rw [e] at hr;obtain rfl := List.mem_singleton.mp hr;exact place.apart pos (AM.mapped_of_readable rd)
  have through {a : BitVec 64} {n : Nat} (rd : Readable m a n) : Readable z a n :=
    AM.cm_readable eff.frame rd (fun i hi => eff.layout.mapped (AM.mapped_of_readable rd i hi))
  have code {b} (hb : b∈image.code) : ¬mapChanged extra b.1.toNat := by
    rintro ⟨r,hr,hit⟩
    exact eff.inv.1.regionsCode r (List.mem_append_right _ hr) b (hp.code ▸ hb) hit
  have write {a : BitVec 64} {n : Nat} (rd : Readable m a n) (wr : Writable image.code m a n) :=
    AM.writable_through eff.frame wr (fun i hi => eff.layout.mapped (AM.mapped_of_readable rd i hi)) (@code)
  have xfer {a n} (rd : Readable m a (n/8)) (sep : ∀ w∈mapWrites c offset,NumDisjoint (a,n/8) w) :
      memLoad z a n=memLoad m a n := by
    apply AM.cm_load eff.frame rd.1 (fun i hi => eff.layout.mapped (AM.mapped_of_readable rd i hi))
    intro i hi w hw
    have h := sep w hw
    unfold NumDisjoint at h;dsimp only at *;omega
  have depth := hp.stack.1
  have floor : (scratchBase c).toNat=c.call.rsp.toNat-stackScratch := ProvableZdr.Llama2c.rsp_sub_toNat depth
  have full : Readable m (scratchBase c) (stackScratch+8) := ProvableZdr.Llama2c.Musl.Stdio.VectorLayout.joinRead old.read
    (show Readable m c.call.rsp 8 by simpa [slot] using mem.saves.rd 0) (by omega)
  have stack := protectRange (w:=(scratchBase c,stackScratch+8)) (by dsimp;omega) full (fun r hr => (old.stackRegions r hr).symm)
  have tls := protectRange (w:=(c.tp,8)) (by change 0<8;decide) mem.errno.1 old.tlsRegions
  have errno := protectRange (w:=(errnoAddr c.tp,4)) (by change 0<4;decide) mem.errno.2.2.1 old.errnoRegions
  have pOffset : (c.call.rsp-BitVec.ofNat 64 offset).toNat=c.call.rsp.toNat-offset := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans high depth)
  have stackLoad (k n : Nat) (hk : k+64≤offset) (hn : n/8≤k+8) :
      memLoad z (c.call.rsp-BitVec.ofNat 64 k) n=memLoad m (c.call.rsp-BitVec.ofNat 64 k) n := by
    have pos := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by omega : k≤stackScratch) depth)
    have fit : Within (c.call.rsp-BitVec.ofNat 64 k,n/8) (scratchBase c,stackScratch+8) := by
      constructor <;> dsimp only <;> rw [floor,pos] <;> unfold stackScratch at * <;> omega
    apply xfer (full.sub fit.1 fit.2)
    intro w hw;rcases List.mem_cons.mp hw with rfl|rest
    · exact .inr (by change (c.call.rsp-BitVec.ofNat 64 offset).toNat+64≤(c.call.rsp-BitVec.ofNat 64 k).toNat;rw [pOffset,pos];omega)
    · obtain rfl := List.mem_singleton.mp rest;exact NumDisjoint.within fit (same _) hp.tlsApart.2.symm
  have errKeep := xfer (n:=64) mem.errno.1 (by
    intro w hw;rcases List.mem_cons.mp hw with rfl|rest
    · exact NumDisjoint.within (same _) (ext sub) hp.tlsApart.1
    · obtain rfl := List.mem_singleton.mp rest;left
      change c.tp.toNat+8≤(c.tp+BitVec.ofNat 64 52).toNat
      have low := mem.errno.1.1;rw [toNat_add_small (by unfold Memory.userLimit at low;omega)];omega)
  have err : ErrnoOk c.E z c.tp := ⟨through mem.errno.1,errKeep.trans mem.errno.2.1,through mem.errno.2.2.1,
    hp.code ▸ write mem.errno.2.2.1 (hp.code ▸ mem.errno.2.2.2)⟩
  have frame : HeapFrameW c.H (ownWrites c) c.call.mem z J := mem.frame.then_call eff.frame (fun x ⟨r,hr,hit⟩ => ⟨r,List.mem_append_right _ (List.mem_append_right _ hr),hit⟩) (by
    intro w hw x hit;left
    rcases List.mem_cons.mp hw with rfl|last
    · exact ⟨(scratchBase c,stackScratch),by simp [ownWrites,scratch],Nat.le_trans sub.1 hit.1,Nat.lt_of_lt_of_le hit.2 sub.2⟩
    · obtain rfl := List.mem_singleton.mp last;exact ⟨_,by simp [ownWrites,scratch],hit⟩)
    (fun r hr x hit => ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),hit⟩)
  have byte {a : Range} (low : a.1.toNat+a.2≤Memory.userLimit)
      (mapped : ∀ i<a.2,(Memory.space m).mappingAt? (a.1.toNat+i)≠none)
      (sep : ∀ w∈mapWrites c offset,NumDisjoint a w) {i} (hi : i<a.2) :
      memByte z (a.1+BitVec.ofNat 64 i)=memByte m (a.1+BitVec.ofNat 64 i) := by
    have pos := ProvableZdr.Llama2c.Basic.Space.offset_toNat low hi
    apply eff.frame.bytes _ (by rw [pos];omega) (by rw [pos];exact eff.layout.mapped (mapped i hi))
    intro w hw
    have disj := sep w hw
    unfold NumDisjoint at disj;rw [pos];omega
  have kept : BytesKept m z c.keep := by
    intro a ha i hi
    have rd : Readable m a.1 a.2 := (mem.anchors a ha).2.sub (Nat.le_refl _) (by omega)
    apply byte rd.1 (AM.mapped_of_readable rd) _ hi
    intro w hw;rcases List.mem_cons.mp hw with rfl|rest
    · exact NumDisjoint.within (same _) sub ((hp.keepApart a ha).2.2 _ (by simp [scratch]))
    · obtain rfl := List.mem_singleton.mp rest;exact (hp.keepApart a ha).2.2 _ (by simp [scratch])
  have users : BytesKept m z H.allocs := by
    intro a ha i hi
    obtain ⟨r,hr,_,lo,hi'⟩ := mem.inv.1.allocsGroup a ha
    have within : Within a r.range := ⟨lo,hi'⟩
    apply byte (Nat.le_trans hi' (mem.inv.1.regionsLow r hr)) _ _ hi
    · intro j hj;exact mem.inv.regionMapped hr (by omega) (by omega)
    · intro w hw;rcases List.mem_cons.mp hw with rfl|rest
      · exact NumDisjoint.within within (ext sub) (old.stackRegions r hr)
      · obtain rfl := List.mem_singleton.mp rest;exact NumDisjoint.within within (same _) (old.errnoRegions r hr).symm
  have saves : SavedWords c.call z := ⟨fun i => through (mem.saves.rd i),fun i =>
    (stackLoad (8*i.val) 64 (by have := i.isLt;omega) (by omega)).trans (mem.saves.val i)⟩
  refine ⟨⟨⟨eff.inv,eff.inj,err,eff.sys,frame,fun a ha i hi => (kept a ha i hi).trans (mem.keep a ha i hi),
    fun a ha i hi => (users a (mem.allocs ▸ ha) i hi).trans (mem.users a ha i hi),mem.allocs,mem.base,
    fun a ha => ⟨protectRange (w:=keepRange a) (by change 0<max 1 _;omega) (mem.anchors a ha).2 (mem.anchors a ha).1,
      through (mem.anchors a ha).2⟩,saves⟩,
    through old.read,write old.read old.write,fun r hr => (stack r hr).symm,tls,errno⟩,stackLoad⟩

end ProvableZdr.Mallocng.Malloc.Public
