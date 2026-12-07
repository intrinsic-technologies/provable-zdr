import ProvableZdr.Mallocng.ScratchDepth.MappedCuts
import ProvableZdr.Mallocng.ScratchDepth.DedicatedMap
import ProvableZdr.Llama2c.Img.Evals197

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe savedControls)

private def resumeClass (v : Regs) (m : KernelData) := (memLoad m (word v 4+12) 32).signExtend 64

private theorem result_branch (v : Regs) (m : KernelData) (s : Frames)
    (read : Readable m (word v 4+12) 4) :
    ∃ w, (blk 19 Fn.__libc_malloc_impl.b19 v m s).blockStep image = .next
      (if ((word v 0).setWidth 32).msb then blk 53 Fn.__libc_malloc_impl.b53 w m s else blk 20 Fn.__libc_malloc_impl.b20 w m s) ∧
      word w 2=resumeClass v m ∧ word w 0=word v 0 ∧ (word w 12).setWidth 8=(word v 0).setWidth 8 ∧
      word w 13=word v 13 ∧ word w 14=word v 14 ∧ ClassKeeps v w := by
  unfold word at read
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b19_eval]
  simp only [read,Refine.testFlags_SF,BitVec.and_self,↓reduceIte]
  by_cases neg : ((word v 0).setWidth 32).msb=true
  all_goals
    simp only [word] at neg ⊢
    simp only [neg,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?classVal,?value,?low,?ctx,?lock,?keep⟩
    case jump => malloc_jump
    case classVal => rfl
    case value => rfl
    case ctx => rfl
    case lock => rfl
    case keep => exact ⟨rfl,rfl,rfl,rfl⟩
    case low => change (((v[0].get 64).setWidth 32).setWidth 64).setWidth 8=_; simp

private theorem selected_head {c H g i sc} (v : Regs) (m : KernelData) (s : Frames)
    (input : Slot19State c v m H sc) (positive : ((word v 0).setWidth 32).msb=false) (start : Regs) (cls : word start 2=resumeClass v m)
    (idx : word start 0=BitVec.ofNat 64 i) (low : (word start 12).setWidth 8=BitVec.ofNat 8 i)
    (context : word start 13=ctxAddr) (lock : word start 14=mallocLockAddr) (keep : ClassKeeps v start)
    (hg : g∈H.metas) (head : H.active sc=g.addr) (bound : i≤g.lastIdx)
    (avail : g.avail.getLsbD i=false) (freed : g.freed.getLsbD i=false)
    (vacant : ∀ t ∈ H.slots, g.addr=t.owner → i≠t.idx) (layout : UserLayout g (request c)) (fits : request c+4≤g.stride) :
    ∃ w, (blk 20 Fn.__libc_malloc_impl.b20 start m s).blockStep image=.next (blk 48 Fn.__libc_malloc_impl.b48 w m s) ∧
      Selected c w m H g i := by
  have cls' : word start 2=BitVec.ofNat 64 sc := by
    rw [cls,resumeClass,input.savedClass]
    simpa using (AllocSlot.active_index sc input.classOk).1
  have counter : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 93+6+
    (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 6).signExtend 64=ctxAddr+12 := by decide +kernel
  have off : ∀ k, k<48 → ctxAddr+(BitVec.ofNat 64 k <<< 3)+80=activeAddr k := by decide +kernel
  have active := active_fact input.inv.2.1 input.classOk
  have sub : Within (ctxAddr+12,4) (ctxAddr,ctxSize) := by unfold Within; decide +kernel
  have countRead := input.inv.2.1.ctxRW.1.sub sub.1 sub.2
  have small : i<32 := Nat.lt_of_le_of_lt bound (Nat.mod_lt _ (by decide))
  have index : ∀ k, k<32 → ((BitVec.ofNat 64 k).setWidth 32).signExtend 64=BitVec.ofNat 64 k := by decide +kernel
  unfold word at cls' context idx
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b20_eval]
  simp only [cls',context,off sc input.classOk,counter,countRead,active.1,active.2,↓reduceIte]
  refine ⟨?_,?jump,?ready⟩
  case jump => malloc_jump
  case ready =>
    refine ⟨⟨input.toMemoryState,keep.1.trans input.rsp,keep.2.2.2.trans input.controls,keep.2.2.1 ▸ input.df,input.budget⟩,
      input.piece positive,hg,layout,bound,avail,freed,fits,vacant,lock,?_,keep.2.1.trans input.req,head,low,
      input.stackRegions,input.threadRegions,keep.1 ▸ input.pushRead,keep.1 ▸ input.pushWrite⟩
    change ((start[0].get 64).setWidth 32).signExtend 64=_
    rw [idx]; exact index i small

/-- The negative result has reached the real malloc unlock call at block 53. -/
inductive Failed53 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m H sc w} (input : Slot19State c v m H sc) (negative : ((word v 0).setWidth 32).msb=true)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) (keep : ClassKeeps v w) (lock : word w 14=mallocLockAddr) :
    Failed53 c s rs (blk 53 Fn.__libc_malloc_impl.b53 w m s)

private theorem slot_handoff_where {depth c s rs v m H sc} {P : Meta → Prop}
    (input : Slot19State c v m H sc) (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H)
    (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r)
    (selected : ((word v 0).setWidth 32).msb ≠ true → ∀ g ∈ H.metas, H.active sc = g.addr → P g) :
    ∃ u, StepsLe image 16 (blk 19 Fn.__libc_malloc_impl.b19 v m s) u ∧
      EitherCut (ScratchDepth.Failed53At depth) (ScratchDepth.OwnerFooter depth P) c s rs u := by
    obtain ⟨a,j,cls,value,low,ctx,lock,keep⟩ := result_branch v m s input.readClass
    have jump := StepsLe.blockAt (n:=8) func_malloc j (by decide)
    by_cases neg : ((word v 0).setWidth 32).msb=true
    · rw [ite_eq_left neg] at jump
      exact ⟨_,jump.mono (by decide),.inl (.mk input frame neg reps keep (lock.trans input.lock))⟩
    obtain ⟨g,i,member,head,_,index,bound,avail,freed,vacant,layout,fits⟩ := input.result.resolve_left neg
    rw [ite_eq_right neg] at jump
    have low' : (word a 12).setWidth 8=BitVec.ofNat 8 i := by rw [low,index]; simp
    obtain ⟨w,k,ready⟩ := selected_head v m s input (by simpa using neg) a cls (value.trans index) low' (ctx.trans input.ctx)
      (lock.trans input.lock) keep member head bound avail freed vacant layout fits
    exact ⟨_,jump.trans (StepsLe.blockAt (n:=8) func_malloc k (by decide)),.inr (.selected ready frame reps (selected neg g member head))⟩

theorem slot_handoff_at_depth {depth} : PureEdge (ScratchDepth.Slot19At depth)
    (EitherCut (ScratchDepth.Failed53At depth) (FooterAt depth)) 16 := by
  intro c s rs t hp h
  cases h with
  | mk input frame reps =>
    obtain ⟨u,path,done⟩ := slot_handoff_where (s := s) input frame reps (P := fun _ => True) (fun _ _ _ _ => trivial)
    exact ⟨u,path,done.imp_right ScratchDepth.OwnerFooter.forget⟩

theorem slot_handoff_mapped : PureEdge ScratchDepth.Mapped19
    (EitherCut (ScratchDepth.Failed53At 720) (ScratchDepth.OwnerFooter 720 (fun g => g.maplen ≠ 0))) 16 := by
  intro c s rs t hp h
  cases h with
  | mk input frame reps owner => exact slot_handoff_where input frame reps owner

theorem slot_handoff : PureEdge Slot19 (EitherCut Failed53 Footer) 16 := by
  intro c s rs t hp h
  cases h with
  | mk state reps =>
    obtain ⟨u,path,done⟩ := slot_handoff_at_depth hp (.mk state state.frame reps)
    refine ⟨u,path,?_⟩
    rcases done with stop | finish
    · cases stop with
      | mk input _ neg answers keep lock => exact .inl (.mk input neg answers keep lock)
    · exact .inr (ScratchDepth.footer_forget finish)

end ProvableZdr.Mallocng.Malloc.Public
