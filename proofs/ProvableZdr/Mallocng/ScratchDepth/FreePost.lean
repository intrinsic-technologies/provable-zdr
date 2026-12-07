import ProvableZdr.Mallocng.ScratchDepth.FreeWrites
import ProvableZdr.Mallocng.ScratchDepth.RetiredPages
import ProvableZdr.Mallocng.Free.Errno

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs KeptBytes ExecWithin)

/-- The allocation witness supplied by a caller freeing a mapped object. -/
def MappedAllocation (c : HeapCall) (p : BitVec 64) : Prop :=
  ∃ g ∈ c.H.metas, ∃ s ∈ c.H.slots, ∃ n,
    s.owner = g.addr ∧ SlotGeom g s ∧ s.occ = .user n ∧ s.ptr = p ∧ g.maplen ≠ 0

/-- All writable allocator metadata is in the entry heap or in the three named
outer ranges. A freed region remains excluded even after a successful munmap. -/
def MappedFreeBytes (c : HeapCall) (m : KernelData) : Prop :=
  ∀ x : BitVec 64, x.toNat < Memory.userLimit → OffHeap c.H c.H x.toNat →
    OutsideAll (ownWrites c mappedFreeScratch) x.toNat → memByte m x = memByte c.call.mem x

def mappedFreeSpec (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m freeScratch none ∧
    (word args 7 = 0 ∨ MappedAllocation c (word args 7)) ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := (freeSpec Rule).post c o rs ∧ MappedFreeBytes c o.store

/-- Owners can consume the usual heap post with a 112-byte stack frame directly. -/
theorem mappedFreeSpec_scratch_le {c o rs Rule} (post : (mappedFreeSpec Rule).post c o rs) :
    ∃ H, HeapPost c o H mappedFreeScratch none ∧
      H.allocs = c.H.allocs.filter (·.1 != word c.call.args 7) ∧ BytesKept c.call.mem o.store H.allocs := by
  obtain ⟨⟨_,H,body,rest⟩,bytes⟩ := post
  refine ⟨H,{body with frame := ⟨body.frame.mappings,?_,body.frame.files,body.frame.kernel⟩},rest⟩
  intro x low off out
  exact bytes x low (fun r hr => off r (List.mem_append_left _ ((List.mem_append.mp hr).elim id id))) out

theorem mappedFree_expiry (Rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (mappedFreeSpec Rule).post c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨post,bytes⟩
  exact ⟨post_expiry Rule c rs o k file opened state deadline time hf ht hd post,bytes⟩

/-- The 112-byte contract and the address-wise kernel mapping effect at the same return. -/
def mappedFreePagesSpec (rule : KernelState × Decision → Prop) : CallsSpec :=
  { mappedFreeSpec rule with post := fun c o rs => (mappedFreeSpec rule).post c o rs ∧ RetiredPages c.call.mem o.store }

theorem mappedFreePages_expiry (rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (mappedFreePagesSpec rule).post c {o with store := k} rs) := by
  intro k file opened state deadline time hf ht hd h
  exact ⟨mappedFree_expiry rule c rs o k file opened state deadline time hf ht hd h.1,h.2⟩

theorem mapped_pure {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {w}
    (write : LocalWrite c mappedFreeScratch w) : PureWrite c w := by
  rcases write with inside | other
  · exact .inl (inside.trans (stack_within pre (k := mappedFreeScratch) (n := mappedFreeScratch)
      (by decide) (Nat.le_refl _)))
  · exact .inr other

theorem mapped_bytes_of_kept {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {m W}
    (kb : KeptBytes c.call.mem m W) (small : ∀ w ∈ W, LocalWrite c mappedFreeScratch w) : MappedFreeBytes c m := by
  apply (HeapFrameW.of_kept (H := c.H) (H' := c.H) (W := ownWrites c mappedFreeScratch)
    kb pre.inj pre.sys.files (pre.sys.space.imp fun _ h => h.1)
    (fun w hw => pure_writable pre (mapped_pure pre (small w hw))) ?_).bytes
  intro w hw
  rcases small w hw with stack | ctx | field
  · exact .inl ⟨_,by simp [ownWrites,scratch],stack⟩
  · exact .inl ⟨_,List.mem_cons_self,ctx⟩
  · obtain ⟨q,hq,_,fits⟩ := field.region
    exact .inr ⟨q,List.mem_append_left _ hq,fits⟩

end ProvableZdr.Mallocng.Free
