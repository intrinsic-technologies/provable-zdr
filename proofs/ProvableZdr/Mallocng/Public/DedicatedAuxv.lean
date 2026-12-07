import ProvableZdr.Mallocng.Public.DedicatedMeta
import ProvableZdr.Mallocng.AuxvFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (word Range NumDisjoint)

private theorem pending_external_reads {c v m} (hp : HeapPre c c.call.args c.call.mem) (h : PendingState c v m)
    {p : BitVec 64} {n : Nat} (read : Readable c.call.mem p n)
    (apart : ∀ w ∈ (scratchBase c,stackScratch+8)::(errnoAddr c.tp,4)::(ctxAddr,ctxSize)::c.H.regions.map Region.range,
      NumDisjoint (p,n) w) :
    Readable (dedicatedMetaMem v m) p n ∧ ∀ {a}, Within (a,8) (p,n) →
      memLoad (dedicatedMetaMem v m) a 64=memLoad c.call.mem a 64 := by
  let J := pendingHeap c (word v 3)
  obtain ⟨_,_,caller⟩ := dedicated_meta_push hp h
  have outside {x : Nat} (hit : InRange (p,n) x) : OffHeap c.H J x ∧ OutsideAll (ownWrites c) x := by
    have miss (w : Range) (sep : NumDisjoint (p,n) w) : ¬InRange w x := by
      unfold NumDisjoint at sep;unfold InRange at *;dsimp only at *;omega
    have existing (r : Region) (hr : r∈c.H.regions) := miss r.range (apart _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)))))
    have positive : 0<n := by obtain ⟨lo,hi⟩ := hit;dsimp only at *;omega
    have mapped := h.placement.apart positive (AM.mapped_of_readable read)
    constructor
    · intro r hr;rcases List.mem_append.mp hr with old|new
      · exact existing _ old
      · rcases List.mem_append.mp new with old|added
        · exact existing _ old
        · obtain rfl := List.mem_singleton.mp added;exact miss _ mapped
    · intro w hw
      simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · exact miss _ (apart _ (by simp))
      · exact miss _ (apart _ (by simp))
      · exact miss _ (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
          (show Within (scratchBase c,stackScratch) (scratchBase c,stackScratch+8) from ⟨Nat.le_refl _,by dsimp only;omega⟩)
          (apart _ List.mem_cons_self))
  constructor
  · refine ⟨read.1,fun i hi => ?_⟩
    rw [caller.frame.mappings _ (outside (x:=p.toNat+i) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩).1]
    exact read.2 i hi
  · intro a sub
    apply memLoad_congr
    intro i hi;change i<8 at hi
    have endAt : a.toNat+8≤p.toNat+n := sub.2
    have start : p.toNat≤a.toNat := sub.1
    have pos := toNat_add_ofNat (Nat.le_trans endAt read.1) hi
    have covered := outside (x:=(a+BitVec.ofNat 64 i).toNat) (by constructor <;> dsimp only <;> rw [pos] <;> omega)
    apply caller.frame.bytes _ _ covered.1 covered.2
    rw [pos];have := read.1;omega

/-- At the first dedicated metadata call, all three auxiliary-vector reads
are still valid in the actual memory after the guard push. -/
theorem dedicated_auxv : DedicatedAuxv := by
  intro c s rs v m hp ready first
  cases ready with
  | mk _ state _ =>
    let window : Range := (scratchBase c,stackScratch+8)
    -- A: HeapPre auxv apart from heap ctx. The entry witness excludes the whole (ctxAddr,ctxSize) range.
    have entryAuxv : AuxvOutside (auxvRanges window c.tp c.H) c.call.mem := hp.auxv first
    have pushed : AuxvOutside (auxvRanges window c.tp c.H) (dedicatedMetaMem v m) :=
      entryAuxv.transfer (fun read sep => (pending_external_reads hp state read sep).1)
        (fun read sep sub => (pending_external_reads hp state read sep).2 sub)
    have within := stack_within (i:=336) (n:=amDepth+8) hp (by decide) (by decide)
    have sub : Within (c.call.rsp-336,amDepth+8) window :=
      ⟨within.1,Nat.le_trans within.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    exact (pushed.window sub).single List.mem_cons_self

end ProvableZdr.Mallocng.Malloc.Public
