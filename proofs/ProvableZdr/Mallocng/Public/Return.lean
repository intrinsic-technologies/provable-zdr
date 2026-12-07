import ProvableZdr.Mallocng.ScratchDepth.MappedOwner
import ProvableZdr.Mallocng.Malloc.TinyFast
import ProvableZdr.Mallocng.Malloc.OversizePost

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs Range word NumDisjoint KeptBytes AllInjective StepsLe ExecWithin savedControls)
open AllocSlot (SavedWords)
open ProvableZdr.Llama2c.StackWords (slot)

abbrev request (c : HeapCall) := (word c.call.args 7).toNat
abbrev Replies := List (KernelState × Decision)
abbrev Frames := List (Frame KernelData)

/-- Public frame accumulated before framing a user slot or taking the null return. -/
structure MemoryState (c : HeapCall) (m : KernelData) (H : HeapState) : Prop where
  inv : HeapInv c.E m H
  inj : AllInjective m
  errno : ErrnoOk c.E m c.tp
  sys : HeapSys m
  frame : HeapFrameW c.H (ownWrites c) c.call.mem m H
  keep : BytesKept c.call.mem m c.keep
  users : BytesKept c.call.mem m c.H.allocs
  allocs : H.allocs = c.H.allocs
  base : H.dataBase = c.H.dataBase
  anchors : ∀ k ∈ c.keep, (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧ Readable m k.1 (max 1 k.2)
  saves : SavedWords c.call m

/-- The measured growth and small-piece potential of the actual returned heap. -/
def PieceCharge (c : HeapCall) (H : HeapState) : Prop :=
  request c ≤ 28 → 15 * H.dataPages + 24 * Budget.vacancies c.H ≤
    15 * c.H.dataPages + 24 + 24 * Budget.vacancies H

structure ReturnBudget (c : HeapCall) (H : HeapState) : Prop where
  pages : H.dataPages ≤ c.H.dataPages + Budget.need (request c)
  cold : ColdReturn c.H H

structure ReturnState (c : HeapCall) (v : Regs) (m : KernelData) (H : HeapState) : Prop extends MemoryState c m H where
  rsp : word v 4 = c.call.rsp - 72
  controls : savedControls v = savedControls c.call.args
  df : v[22].get 1 = 0
  budget : ReturnBudget c H

/-- The extra facts used at block 48. The group can be classed or dedicated. -/
structure Selected (c : HeapCall) (v : Regs) (m : KernelData) (H : HeapState) (g : Meta) (i : Nat) : Prop
    extends ReturnState c v m H where
  piece : PieceCharge c H
  member : g ∈ H.metas
  layout : UserLayout g (request c)
  idx : i ≤ g.lastIdx
  avail : g.avail.getLsbD i = false
  freed : g.freed.getLsbD i = false
  fits : request c + 4 ≤ g.stride
  vacant : ∀ t ∈ H.slots, g.addr = t.owner → i ≠ t.idx
  lock : word v 14 = mallocLockAddr
  index : word v 13 = BitVec.ofNat 64 i
  req : word v 5 = word c.call.args 7
  group : word v 15 = g.addr
  lowIndex : (word v 12).setWidth 8 = BitVec.ofNat 8 i
  stackRegions : ∀ r ∈ H.regions, NumDisjoint r.range (scratchBase c, stackScratch + 8)
  threadRegions : ∀ r ∈ H.regions, NumDisjoint (c.tp,8) r.range
  pushRead : Readable m (word v 4-8) 8
  pushWrite : Writable image.code m (word v 4-8) 8

/-- A null return keeps the previously accumulated frame. -/
theorem null_owner_post {need : Prop} {depth : Nat} {c v m H Rule rs} (hp : HeapPre c c.call.args c.call.mem)
    (h : ReturnState c v m H)
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (trace : HeapTrace c.call.mem.current Rule rs) :
    ∃ o, ExecWithin image 16 (blk 23 Fn.__libc_malloc_impl.b23 v m []) o ∧ ScratchDepth.ownerPost depth need Rule c o rs := by
  obtain ⟨w,jump,z,sp,ctl,df⟩ := b23_null v m
  obtain ⟨o,run,ret,store,result,dir⟩ := malloc_return c.call w m h.saves (sp.trans h.rsp) hp.ret (ctl.trans h.controls)
  refine ⟨o,((StepsLe.blockAt (n:=4) func_malloc jump (by decide)).exec run),trace,H,?_,store ▸ h.users,.inl ⟨result.trans z,h.allocs⟩⟩
  exact ⟨ret,store ▸ h.inv,store ▸ h.inj,store ▸ h.errno,store ▸ h.keep,
    store ▸ ⟨prior.mappings,prior.bytes,prior.files,prior.kernel⟩,store ▸ h.sys,h.base,store ▸ h.anchors,(dir.trans df) ▸ h.df,(by rw [result.trans z]; exact Budget.nullReturn h.budget.pages),h.budget.cold⟩

theorem null_post_at_depth {depth : Nat} {c v m H Rule rs} (hp : HeapPre c c.call.args c.call.mem)
    (h : ReturnState c v m H)
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (trace : HeapTrace c.call.mem.current Rule rs) :
    ∃ o, ExecWithin image 16 (blk 23 Fn.__libc_malloc_impl.b23 v m []) o ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o rs := by
  obtain ⟨o,run,post⟩ := null_owner_post (need := False) hp h prior trace
  exact ⟨o,run,post.forget⟩

theorem null_post {c v m H Rule rs} (hp : HeapPre c c.call.args c.call.mem)
    (h : ReturnState c v m H) (trace : HeapTrace c.call.mem.current Rule rs) :
    ∃ o, ExecWithin image 16 (blk 23 Fn.__libc_malloc_impl.b23 v m []) o ∧ (mallocSpec Rule).post c o rs :=
  null_post_at_depth hp h h.frame trace

/-- The selected-slot stores and unlock CALL preserve a narrower incoming frame. -/
theorem selected_owner_post {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {c v m H g i Rule rs} (hp : HeapPre c c.call.args c.call.mem)
    (h : Selected c v m H g i)
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (trace : HeapTrace c.call.mem.current Rule rs) :
    ∃ o, ExecWithin image 272 (blk 48 Fn.__libc_malloc_impl.b48 v m []) o ∧ ScratchDepth.ownerPost depth (g.maplen ≠ 0) Rule c o rs := by
  have b : word v 4-8=c.call.rsp-80 := by rw [h.rsp]; bv_omega
  have sub : Within (word v 4-8,8) (scratchBase c,stackScratch) := b ▸ stack_within hp (by decide) (by decide)
  have ext : Within (word v 4-8,8) (scratchBase c,stackScratch+8) := ⟨sub.1,by have := sub.2; dsimp only at *; omega⟩
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have old := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have fields := h.inv.1.layout.apart_fields (fun f hf => NumDisjoint.within (same _) sub (old.2.2 f hf))
    (NumDisjoint.within (same _) sub old.1.symm)
    (fun r hr => NumDisjoint.within (same _) ext (h.stackRegions r hr))
  have users (a : Range) (ha : a ∈ H.allocs) : NumDisjoint a (word v 4-8,8) := by
    obtain ⟨r,hr,_,lo,hi⟩ := h.inv.1.allocsGroup a ha
    exact NumDisjoint.within (show Within a r.range from ⟨lo,hi⟩) ext (h.stackRegions r hr)
  obtain ⟨o,W,s,run,ret,owner,_,ptr,df,kb,sites,inv,alloc,bytes⟩ := unlock_return c.call v i (request c)
    h.inv h.member h.layout h.idx h.avail h.freed h.fits h.vacant h.inj hp.code h.lock h.index
    (by simpa using h.req) h.group h.lowIndex h.saves
    (fun r hr j => NumDisjoint.within (same _) (saved_within hp j) (h.stackRegions r hr))
    (Nat.le_trans (by decide : 80≤stackScratch) hp.stack.1) h.pushRead h.pushWrite fields users h.rsp hp.ret h.controls
  obtain ⟨root,_,_,hr,part⟩ := h.inv.1.groupRoot g h.member
  have inside (w : Range) (hw : w∈W) := interiorWithinRoot h.idx (sites w hw) part
  have rootRW := h.inv.2.1.rw _ hr rfl
  have writable (w) (hw : w∈(word v 4-8,8)::W) : Writable image.code m w.1 w.2 := by
    rcases List.mem_cons.mp hw with rfl | rest
    · exact h.pushWrite
    · rw [← hp.code]; exact rootRW.2.sub (inside w rest).1 (inside w rest).2
  have exactPush : Within (word v 4-8,8) (scratchBase c depth,depth) :=
    b ▸ stack_within (ScratchDepth.pre_at_depth hp upper) (by decide : 8 ≤ 80) lower
  have frame := prior.then_kept kb h.inj h.sys.files (h.sys.space.imp fun _ hz => hz.1) writable (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | rest
    · exact .inl ⟨_,by simp [ownWrites,scratch],exactPush⟩
    · exact .inr ⟨_,List.mem_append_right _ hr,inside w rest⟩)
  have err := h.errno.of_kept kb h.inj (fun w hw => by
    refine ⟨(writable w hw).1,?_⟩
    rcases List.mem_cons.mp hw with rfl | rest
    · exact NumDisjoint.within (same _) ext hp.tlsApart.1
    · exact NumDisjoint.within (same _) (inside w rest) (h.threadRegions _ hr))
  have keep := Free.bytes_of_disjoint kb h.inj (fun a ha => ((h.anchors a ha).2.sub (Nat.le_refl _) (by omega) : Readable m a.1 a.2).1)
    (fun a ha w hw => by
      refine ⟨(writable w hw).1,?_⟩
      rcases List.mem_cons.mp hw with rfl | rest
      · exact NumDisjoint.within (same _) sub ((hp.keepApart a ha).2.2 _ (by simp [scratch]))
      · exact NumDisjoint.within (same _) (inside w rest) (keepRange_apart ((h.anchors a ha).1 _ hr)))
  refine ⟨o,run,trace,H.addSlot s,⟨ret,inv,h.inj.of_space kb.space,err,?_,⟨frame.mappings,frame.bytes,frame.files,frame.kernel⟩,
    h.sys.of_kept kb,h.base,fun a ha => ⟨(h.anchors a ha).1,kb.readable (h.anchors a ha).2⟩,df ▸ h.df,⟨h.budget.pages,fun small _ => h.piece small⟩,
    fun zero => ⟨(h.budget.cold zero).1,(h.budget.cold zero).2⟩⟩,?_,.inr ?_⟩
  · exact fun a ha j hj => (keep a ha j hj).trans (h.keep a ha j hj)
  · exact fun a ha j hj => (bytes a (h.allocs ▸ ha) j hj).trans (h.users a ha j hj)
  · rw [ptr]
    exact ⟨⟨alloc.1,alloc.2.1.trans (by rw [h.allocs]),alloc.2.2⟩,
      ScratchDepth.mappedOwner_addSlot h.member owner inv.1 alloc⟩

theorem selected_post_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {c v m H g i Rule rs} (hp : HeapPre c c.call.args c.call.mem)
    (h : Selected c v m H g i)
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (trace : HeapTrace c.call.mem.current Rule rs) :
    ∃ o, ExecWithin image 272 (blk 48 Fn.__libc_malloc_impl.b48 v m []) o ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o rs := by
  obtain ⟨o,run,post⟩ := selected_owner_post lower upper hp h prior trace
  exact ⟨o,run,post.forget⟩

theorem selected_post {c v m H g i Rule rs} (hp : HeapPre c c.call.args c.call.mem)
    (h : Selected c v m H g i) (trace : HeapTrace c.call.mem.current Rule rs) :
    ∃ o, ExecWithin image 272 (blk 48 Fn.__libc_malloc_impl.b48 v m []) o ∧ (mallocSpec Rule).post c o rs :=
  selected_post_at_depth (by decide) (Nat.le_refl _) hp h h.frame trace

end ProvableZdr.Mallocng.Malloc.Public
