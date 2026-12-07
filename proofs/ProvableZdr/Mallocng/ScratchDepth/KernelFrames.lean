import ProvableZdr.Mallocng.ScratchDepth.MallocSpec
import ProvableZdr.Mallocng.AllocMeta.CallMem

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range)

/-- Compose a real metadata return with the incoming public frame. Coverage in
AmPost accounts for an old reserve that is split into several returned regions. -/
theorem meta_return_frame {c d : HeapCall} {o J offset depth}
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem d.call.mem d.H)
    (post : AmPost d o J) (tp : d.tp = c.tp)
    (sp : d.call.rsp = c.call.rsp - BitVec.ofNat 64 offset)
    (room : depth ≤ c.call.rsp.toNat) (fits : offset+amDepth ≤ depth) :
    HeapFrameW c.H (ownWrites c depth) c.call.mem o.store J := by
  let changed := fun x => ∃ r ∈ d.H.regions ++ J.regions, InRange r.range x
  have off {x} (no : ¬ changed x) : OffHeap d.H J x := fun r hr hit => no ⟨r,hr,hit⟩
  have cm : CallMem d.call.mem o.store changed (amWrites d) :=
    ⟨fun x h => post.frame.mappings x (off h),fun x lo h => post.frame.bytes x lo (off h),
     post.frame.files,post.frame.kernel⟩
  have cover (r) (hr : r ∈ d.H.regions) (x) (hit : InRange r.range x) :
      ∃ q ∈ c.H.regions ++ J.regions, InRange q.range x := by
    obtain ⟨q,hq,inside⟩ := post.coverage r hr x hit
    exact ⟨q,List.mem_append_right _ hq,inside⟩
  refine prior.then_call cm ?_ ?_ cover
  · rintro x ⟨r,hr,hit⟩
    rcases List.mem_append.mp hr with old | new
    · exact cover r old x hit
    · exact ⟨r,List.mem_append_right _ new,hit⟩
  · intro w hw x hit
    left
    simp only [amWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_,List.mem_cons_self,hit⟩
    · rw [tp] at hit
      exact ⟨_,by simp [ownWrites,scratch],hit⟩
    · have sub := stack_within sp room fits
      exact ⟨_,by simp [ownWrites,scratch],Nat.le_trans sub.1 hit.1,Nat.lt_of_lt_of_le hit.2 sub.2⟩

/-- Compose the caller's frame with a wrapper reply whose possible mapping
changes lie in `extra`. An empty list gives the same return heap regions. -/
theorem mmap_return_frame {c : HeapCall} {I : HeapState} {m z : KernelData} {depth offset : Nat}
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m I) (extra : List Region)
    (reply : CallMem m z (fun x => ∃ r ∈ extra, InRange r.range x)
      [(c.call.rsp-BitVec.ofNat 64 offset,64),(errnoAddr c.tp,4)])
    (room : depth ≤ c.call.rsp.toNat) (fits : offset ≤ depth) (width : 64 ≤ offset) :
    HeapFrameW c.H (ownWrites c depth) c.call.mem z {I with regions := I.regions++extra} := by
  have pos := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans fits room)
  have bottom := ProvableZdr.Llama2c.rsp_sub_toNat room
  have sub : Within (c.call.rsp - BitVec.ofNat 64 offset,64) (scratchBase c depth,depth) := by
    simp only [Within,scratchBase,pos,bottom]
    omega
  apply prior.then_call reply
  · rintro x ⟨r,hr,hit⟩
    exact ⟨r,List.mem_append_right _ (List.mem_append_right _ hr),hit⟩
  · intro w hw x hit
    left
    rcases List.mem_cons.mp hw with rfl | tail
    · exact ⟨_,by simp [ownWrites,scratch],Nat.le_trans sub.1 hit.1,Nat.lt_of_lt_of_le hit.2 sub.2⟩
    · obtain rfl := List.mem_singleton.mp tail
      exact ⟨_,by simp [ownWrites,scratch],hit⟩
  · intro r hr x hit
    exact ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),hit⟩

end ProvableZdr.Mallocng.ScratchDepth
