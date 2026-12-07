import ProvableZdr.Mallocng.Public.Tails
import ProvableZdr.Mallocng.Public.Calls

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe Call ExecWithin NumDisjoint)

structure Slot19State (c : HeapCall) (v : Regs) (m : KernelData) (H : HeapState) (sc : Nat) : Prop
    extends ReturnState c v m H where
  piece : ((word v 0).setWidth 32).msb=false → PieceCharge c H
  classOk : sc<48
  savedClass : memLoad m (word v 4+12) 32=BitVec.ofNat 32 sc
  readClass : Readable m (word v 4+12) 4
  lock : word v 14=mallocLockAddr
  ctx : word v 13=ctxAddr
  req : word v 5=word c.call.args 7
  stackRegions : ∀ r ∈ H.regions, NumDisjoint r.range (scratchBase c,stackScratch+8)
  threadRegions : ∀ r ∈ H.regions, NumDisjoint (c.tp,8) r.range
  pushRead : Readable m (word v 4-8) 8
  pushWrite : Writable image.code m (word v 4-8) 8
  result : ((word v 0).setWidth 32).msb=true ∨
    ∃ (g : Meta) (i : Nat), g∈H.metas ∧ H.active sc=g.addr ∧ g.sc=sc ∧ word v 0=BitVec.ofNat 64 i ∧
      i≤g.lastIdx ∧ g.avail.getLsbD i=false ∧ g.freed.getLsbD i=false ∧
      (∀ t∈H.slots,g.addr=t.owner → i≠t.idx) ∧ UserLayout g (request c) ∧ request c+4≤g.stride

inductive Slot19 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m H sc} (state : Slot19State c v m H sc) (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    Slot19 c s rs (blk 19 Fn.__libc_malloc_impl.b19 v m s)

/-- Frame predicate discharged by `reuse_frame` for the four reusable-ring outcomes. -/
def ReuseFrame : Prop := ∀ {c sc d o}, HeapPre c c.call.args c.call.mem →
  SlotInput c sc d → d.Returns o → o.values[22]=d.args[22] → Reused c sc d o →
  ∃ H, Slot19State c o.values o.store H sc

theorem reuse_frame_edge (frame : ReuseFrame) : Edge ReuseSite Slot19 0 := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | returned input ret df taken =>
    obtain ⟨H,state⟩ := frame hp input ret df taken
    simpa only [Nat.zero_add] using next [] _ (.mk state (by simp))

/-- A prepared return path in alloc_slot. The evidence function only transports
the local run's output into the surrounding malloc frame. It sees the exact run
as well as the path theorem's heap and register guarantees. -/
inductive SlotTail (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | ready {sc d n start post} (input : SlotInput c sc d) (tail : Tail c.E d n start post)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r)
      (frame : ∀ o, ExecWithin image n (start []) o → d.Returns o → post o → ∃ H, Slot19State c o.values o.store H sc) :
    SlotTail c s rs (start (slotFrames s))

/-- Execute the physical alloc_slot epilogue and pop its frame back to block 19. -/
theorem slot_tail_path {c sc d n start post} (input : SlotInput c sc d) (tail : Tail c.E d n start post)
    (s : Frames) : ∃ o, ExecWithin image n (start []) o ∧ d.Returns o ∧ post o ∧
      StepsLe image 1406 (start (slotFrames s)) (blk 19 Fn.__libc_malloc_impl.b19 o.values o.store s) ∧
      (ExpiryLocalImage image → ExpiryLocal image.code (start (slotFrames s)).cursor.body) := by
  obtain ⟨o,run,ret,good⟩ := tail.run
  have stack : (start []).stack=[] := by cases tail <;> rfl
  obtain ⟨k,u,hk,path,last⟩ := run.under stack (slotFrames s)
  have startEq : (start []).withStack (slotFrames s) = start (slotFrames s) := by cases tail <;> rfl
  rw [startEq] at path
  have tag := ret.1.trans (congrArg (fun x : BitVec 64 => some (⟨64,x⟩ : Value)) input.pc)
  have back := ret_call_next image "__libc_malloc_impl" 19 (some ⟨64,slotPC⟩) s o _
    (Fn.__libc_malloc_impl.b19 place___libc_malloc_impl) (by rw [tag];rfl) func_malloc rfl
  have loc : ExpiryLocalImage image → ExpiryLocal image.code (start (slotFrames s)).cursor.body := by
    cases tail <;> intro hi
    all_goals first
      | exact hi "alloc_slot" _ 132 _ AllocSlot.func_alloc_slot rfl
      | exact hi "alloc_slot" _ 133 _ AllocSlot.func_alloc_slot rfl
      | exact hi "alloc_slot" _ 66 _ AllocSlot.func_alloc_slot rfl
      | exact hi "alloc_slot" _ 67 _ AllocSlot.func_alloc_slot rfl
      | exact hi "alloc_slot" _ 102 _ AllocSlot.func_alloc_slot rfl
  have bd : n≤1405 := by cases tail <;> decide
  exact ⟨o,run,ret,good,⟨k+1,by omega,path.trans (.succ (last.trans back) (.zero _))⟩,loc⟩

theorem slot_tail_edge : Edge SlotTail Slot19 1406 := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | ready input tail reps frame =>
    obtain ⟨o,run,ret,good,⟨k,bound,path⟩,loc⟩ := slot_tail_path input tail s
    obtain ⟨H,state⟩ := frame o run ret good
    exact (CallsInvariant.steps loc path (next rs _ (.mk state reps))).mono (by omega)

end ProvableZdr.Mallocng.Malloc.Public
