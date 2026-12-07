import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- FILE and stack at the fread entry. The destination is first accessed
    by memcpy or the read callback, after this common prefix. -/
structure FreadFileRoom (c : Call) (above : Nat) (kind : Musl.Stdio.FileKind) : Prop where
  window : Window c.mem c.rsp 2208 above
  top : 8≤above
  regular : kind=.checkpoint ∨ kind=.tokenizer
  rep : FileRep c.mem (Fread.fp c) kind
  allocated : Readable c.mem (Fread.fp c) allocationBytes
  offStack : NumDisjoint (Fread.fp c,allocationBytes) (windowRange c.rsp 2208 above)

namespace FreadFileRoom
variable {c : Call} {above : Nat} {kind : Musl.Stdio.FileKind} (h : FreadFileRoom c above kind)
include h

theorem entry (items : word c.args 2=1) (positive : Fread.size c ≠ 0) : Fread.Entry c := by
  have w := h.window
  have f := fileAccessOf h.rep w.injective
  have gap := h.offStack
  have apart {k n : Nat} (hk : k ≤ 2208) (hn : n ≤ k+above) :
      Apart c.mem (c.rsp-BitVec.ofNat 64 k) n (Fread.fp c) Musl.Stdio.fileBytes := by
    apply w.injective.apart (w.readAt hk hn).1 f.read.1
    have sub := HeapHere.within w (show InWindow c.rsp 2208 above (c.rsp-BitVec.ofNat 64 k,n)
      from ⟨k,hk,hn,rfl⟩)
    exact NumDisjoint.within sub (show Within (_,Musl.Stdio.fileBytes) (_,allocationBytes) from
      ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩) gap.symm
  refine ⟨f,h.rep.lock,w.room c rfl rfl (by decide) h.top,?_,
    w.writeAt (k:=68) (by decide) (by decide),apart (k:=68) (by decide) (by omega),items,positive⟩
  intro i
  exact apart (k:=8*i.val) (by have := i.isLt; omega) (by have := h.top; omega)

theorem prefixBounds :
    (Fread.first c=0 ∧ (Fread.takeCount c).toNat=0) ∨
    ((Fread.fp c).toNat+240 ≤ (Fread.first c).toNat ∧
      (Fread.first c).toNat+(Fread.takeCount c).toNat ≤ (Fread.fp c).toNat+1264) := by
  rcases h.rep.readBounds with ⟨first,last⟩ | ⟨base,order,limit⟩
  · change Fread.first c=0 at first
    change Fread.last c=0 at last
    exact .inl ⟨first,by rw [Fread.takeCount,Fread.clipped_length,first,last,BitVec.sub_self]; rfl⟩
  · have addr : ((Fread.fp c)+BitVec.ofNat 64 240).toNat = (Fread.fp c).toNat+240 :=
      toNat_add_ofNat h.allocated.1 (by decide : 240 < allocationBytes)
    have buffer : kind.buffer (Fread.fp c)=(Fread.fp c)+BitVec.ofNat 64 240 := by
      rcases h.regular with rfl|rfl <;> rfl
    have capacity : kind.capacity=1024 := by rcases h.regular with rfl|rfl <;> rfl
    rw [buffer] at base limit
    rw [capacity] at limit
    change ((Fread.fp c)+BitVec.ofNat 64 240).toNat ≤ (Fread.first c).toNat at base
    change (Fread.last c).toNat ≤ ((Fread.fp c)+BitVec.ofNat 64 240).toNat+1024 at limit
    change (Fread.first c).toNat ≤ (Fread.last c).toNat at order
    rw [addr] at base limit
    exact .inr ⟨base,by
      rw [Fread.takeCount,Fread.clipped_length,BitVec.toNat_sub_of_le (BitVec.le_def.mpr order)]
      omega⟩

theorem prefixRead : Readable c.mem (Fread.first c) (Fread.takeCount c).toNat := by
  rcases h.prefixBounds with ⟨first,count⟩ | ⟨lower,upper⟩
  · rw [first,count]
    exact ⟨by decide,by intro _ hi; omega⟩
  · exact h.allocated.sub (by omega) upper

theorem reads (dest : Readable c.mem (Fread.dst c) (Fread.takeCount c).toNat) (a : Fread.Region) : Readable c.mem (a.range c).1 (a.range c).2 := by
  have w := h.window
  have f := fileAccessOf h.rep w.injective
  cases a with
  | saved i => exact w.readAt (k:=8*i.val) (n:=8) (by have := i.isLt; omega) (by have := h.top; omega)
  | flag => exact w.readAt (k:=68) (n:=4) (by decide) (by omega)
  | count => exact w.readAt (k:=64) (n:=8) (by decide) (by omega)
  | call => exact w.readAt (k:=80) (n:=8) (by decide) (by omega)
  | mode => exact f.readAt 136 4 (by decide) (by decide)
  | pos => exact f.readAt 8 8 (by decide) (by decide)
  | endPos => exact f.readAt 16 8 (by decide) (by decide)
  | dst => exact dest
  | src => exact h.prefixRead

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem layout (rd : Readable c.mem (Fread.dst c) (Fread.takeCount c).toNat)
    (wr : Writable code c.mem (Fread.dst c) (Fread.takeCount c).toNat)
    (dstStack : NumDisjoint (Fread.dst c,(Fread.takeCount c).toNat) (windowRange c.rsp 2208 8))
    (dstFile : NumDisjoint (Fread.dst c,(Fread.takeCount c).toNat) (Fread.fp c,allocationBytes)) : Fread.Layout c c.mem := by
  have w := h.window
  have low := w.low
  have top := h.top
  change (Fread.dst c).toNat+(Fread.takeCount c).toNat≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+2216≤(Fread.dst c).toNat at dstStack
  rw [w.base] at dstStack
  change (Fread.dst c).toNat+(Fread.takeCount c).toNat≤(Fread.fp c).toNat ∨
    (Fread.fp c).toNat+1264≤(Fread.dst c).toNat at dstFile
  have fileLow := h.allocated.1
  have gap : (Fread.fp c).toNat+1264 ≤ c.rsp.toNat-2208 ∨
      c.rsp.toNat+above ≤ (Fread.fp c).toNat := by
    have gap := h.offStack
    change (Fread.fp c).toNat+1264 ≤ (c.rsp-BitVec.ofNat 64 2208).toNat ∨
      (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above) ≤ (Fread.fp c).toNat at gap
    rw [w.base] at gap; omega
  have count : (Fread.lengthSlot c).toNat=c.rsp.toNat-64 := w.at_ (k:=64) (by decide)
  have call_ : (Fread.callSlot c).toNat=c.rsp.toNat-80 := w.at_ (k:=80) (by decide)
  have flag : (Fread.flag c).toNat=c.rsp.toNat-68 := w.at_ (k:=68) (by decide)
  have saved (i : Fin 7) : (StackWords.slot c i).toNat=c.rsp.toNat-8*i.val :=
    w.at_ (k:=8*i.val) (by have := i.isLt; omega)
  have mode : (Fread.fp c+136).toNat=(Fread.fp c).toNat+136 := toNat_add_ofNat fileLow (by decide : 136<allocationBytes)
  have pos : (Fread.fp c+8).toNat=(Fread.fp c).toNat+8 := toNat_add_ofNat fileLow (by decide : 8<allocationBytes)
  have end_ : (Fread.fp c+16).toNat=(Fread.fp c).toNat+16 := toNat_add_ofNat fileLow (by decide : 16<allocationBytes)
  have span : ((Fread.first c).toNat=0 ∧ (Fread.takeCount c).toNat=0) ∨
      ((Fread.fp c).toNat+240 ≤ (Fread.first c).toNat ∧
      (Fread.first c).toNat+(Fread.takeCount c).toNat ≤ (Fread.fp c).toNat+1264) := by
    rcases h.prefixBounds with ⟨x,y⟩ | yes
    · exact .inl ⟨x ▸ rfl,y⟩
    · exact .inr yes
  refine ⟨w.injective,h.reads rd,wr,?_⟩
  intro a b ne
  cases a <;> cases b <;> first | exact (ne rfl).elim | skip
  all_goals simp only [NumDisjoint,Fread.Region.range,saved,flag,count,call_,mode,pos,end_]
  case saved.saved i j =>
    have diff : i.val≠j.val := fun e => ne (congrArg Fread.Region.saved (Fin.ext e))
    have := i.isLt; have := j.isLt; omega
  all_goals first | solve | omega | (rename_i i; have := i.isLt; omega)

/-- The FILE allocation is outside all the fread and callback stack slots. -/
theorem stackFile {k n : Nat} (depth : k ≤ 2208) (fit : n ≤ k+above) :
    Apart c.mem (c.rsp-BitVec.ofNat 64 k) n (Fread.fp c) Musl.Stdio.fileBytes := by
  have span := HeapHere.within h.window (show InWindow c.rsp 2208 above
    (c.rsp-BitVec.ofNat 64 k,n) from ⟨k,depth,fit,rfl⟩)
  exact h.window.injective.apart (h.window.readAt depth fit).1 h.rep.readable.1
    (NumDisjoint.within span (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from
      ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩) h.offStack.symm)

theorem modeRoom {m : KernelData} (view : Memory.space m=Memory.space c.mem) :
    Fread.ModeRoom c m := by
  have w := h.window.of_space view
  have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; bv_omega
  refine ⟨WriteRequest.fileAccessOfSpace (fileAccessOf h.rep h.window.injective) view,
    w.readAt (k:=80) (n:=8) (by decide) (by omega),w.writeAt (k:=80) (by decide) (by decide),
    link ▸ w.readAt (k:=88) (n:=8) (by decide) (by omega),link ▸ w.writeAt (k:=88) (by decide) (by decide),
    ?_,Apart.of_space' view (h.stackFile (k:=80) (by decide) (by omega)),?_⟩
  · rw [link]
    exact w.apartAt (k:=80) (k':=88) (by decide) (by decide) (by omega) (by omega) (.inr (by decide))
  · rw [link]
    exact Apart.of_space' view (h.stackFile (k:=88) (by decide) (by omega))

theorem modeFrame {m : KernelData} (view : Memory.space m=Memory.space c.mem) :
    Fread.ApartFrame c m (Fread.modeWrites c) := by
  have w := h.window.of_space view
  have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; bv_omega
  have outside {k n} (depth : k ≤ 68) (fit : n ≤ k+above) (gap : k+8 ≤ 80) :
      ∀ r ∈ Fread.modeWrites c, Apart m (c.rsp-BitVec.ofNat 64 k) n r.1 r.2 := by
    intro r member
    simp only [Fread.modeWrites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact w.apartAt (k':=80) (by omega) (by decide) fit (by omega) (.inr gap)
    · dsimp only; rw [link]
      exact w.apartAt (k':=88) (by omega) (by decide) fit (by omega) (.inr (by omega))
    · exact Apart.of_space' view (h.stackFile (by omega) fit)
  constructor
  · intro i hi
    exact outside (k:=8*i.val) (by omega) (by have := h.top; omega) (by omega)
  · exact outside (k:=68) (n:=4) (by decide) (by omega) (by decide)

end FreadFileRoom
end ProvableZdr.Llama2c.ReadCheckpoint
