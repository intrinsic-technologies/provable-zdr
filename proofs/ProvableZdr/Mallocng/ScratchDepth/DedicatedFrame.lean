import ProvableZdr.Mallocng.ScratchDepth.MapEdges
import ProvableZdr.Mallocng.Free.SlowFrame

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range Regs word KeptBytes AllInjective)

/-- A dedicated allocation enters its metadata helper at offset 80. -/
abbrev dedicatedDepth := 80 + amDepth

theorem widen_frame {c : HeapCall} {small large m H}
    (prior : HeapFrameW c.H (ownWrites c small) c.call.mem m H)
    (room : large ≤ c.call.rsp.toNat) (fits : small ≤ large) :
    HeapFrameW c.H (ownWrites c large) c.call.mem m H := by
  refine ⟨prior.mappings,fun x lo off outside => prior.bytes x lo off ?_,prior.files,prior.kernel⟩
  intro w hw hit
  simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact outside _ List.mem_cons_self hit
  · exact outside _ (by simp [ownWrites,scratch]) hit
  · have sub := same_stack_within (c := c) room fits 0
    exact outside (scratchBase c large,large) (by simp [ownWrites,scratch])
      ⟨Nat.le_trans sub.1 hit.1,Nat.lt_of_lt_of_le hit.2 sub.2⟩

/-- Compose the real stores to context bytes, live metadata or the caller's
bounded scratch. Only their containing regions enter the final frame. -/
theorem bounded_stores {c : HeapCall} {depth m z I J W} (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m I)
    (stores : KeptBytes m z W) (inj : AllInjective m) (sys : HeapSys m)
    (inv : HeapInv c.E m I) (stack : Writable c.E.code m (scratchBase c depth) depth)
    (regions : J.regions = I.regions)
    (writes : ∀ w ∈ W, Within w (scratchBase c depth,depth) ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite I w) :
    HeapFrameW c.H (ownWrites c depth) c.call.mem z J := by
  have writable w (hw : w ∈ W) : Writable c.E.code m w.1 w.2 := by
    rcases writes w hw with stk | ctx | heap
    · exact stack.sub stk.1 stk.2
    · exact inv.2.1.ctxRW.2.sub ctx.1 ctx.2
    · obtain ⟨r,hr,rw,sub⟩ := heap.region
      exact (inv.2.1.rw r hr rw).2.sub sub.1 sub.2
  have after := prior.then_kept stores inj sys.files (sys.space.imp fun _ h => h.1) writable (by
    intro w hw
    rcases writes w hw with stk | ctx | heap
    · exact .inl ⟨_,by simp [ownWrites,scratch],stk⟩
    · exact .inl ⟨_,List.mem_cons_self,ctx⟩
    · obtain ⟨r,hr,_,sub⟩ := heap.region
      exact .inr ⟨r,List.mem_append_right _ hr,sub⟩)
  have off {x} (h : OffHeap c.H J x) : OffHeap c.H I x := by simpa only [OffHeap,regions] using h
  exact ⟨fun _ h => after.mappings _ (off h),fun _ l h n => after.bytes _ l (off h) n,after.files,after.kernel⟩

/-- Frame a dedicated return-PC push at entry RSP minus 80. -/
theorem dedicated_push {c : HeapCall} {H m v} (pc : BitVec 64)
    (hp : HeapPre c c.call.args c.call.mem) (prior : HeapFrameW c.H (ownWrites c dedicatedDepth) c.call.mem m H)
    (inj : AllInjective m) (sys : HeapSys m) (sp : word v 4 = c.call.rsp - 72)
    (wr : Writable image.code m (word v 4 - 8) 8) :
    HeapFrameW c.H (ownWrites c dedicatedDepth) c.call.mem (memStore m (word v 4 - 8) pc) H := by
  have narrow := pre_at_depth hp (by decide : dedicatedDepth ≤ stackScratch)
  have loc : word v 4 - 8 = c.call.rsp - 80 := by rw [sp]; bv_omega
  apply prior.then_kept (KeptBytes.store m (word v 4 - 8) pc) inj sys.files (sys.space.imp fun _ h => h.1)
    (code := image.code)
  · intro w hw; obtain rfl := List.mem_singleton.mp hw; exact wr
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    refine .inl ⟨(scratchBase c dedicatedDepth,dedicatedDepth),by simp [ownWrites,scratch],?_⟩
    rw [loc]; exact Malloc.stack_within (i := 80) narrow (by decide) (by decide)

end ProvableZdr.Mallocng.ScratchDepth
