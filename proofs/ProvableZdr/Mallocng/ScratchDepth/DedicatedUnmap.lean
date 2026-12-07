import ProvableZdr.Mallocng.MappingSites
import ProvableZdr.Mallocng.Public.RoundedUnmap
import ProvableZdr.Mallocng.Free.UnmapEntry
import ProvableZdr.Mallocng.ScratchDepth.MallocSpec

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Range Regs word KeptBytes AllInjective)
open Free (InRegion changed UnmapResult)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap

/-- A region created and later removed within one malloc call belongs to
neither endpoint. Its addresses have the same absent mapping and zero byte at both. -/
theorem released_frame {c : HeapCall} {W : List Range} {H J r value} {d : Call} {o}
    (before : HeapFrameW c.H W c.call.mem d.mem H)
    (out : UnmapResult d r o value) (member : r∈H.regions)
    (cover : ∀ q∈H.regions, q∈J.regions ∨ (q=r ∧ value=0))
    (initial : ∀ x, InRegion r x → (Memory.space c.call.mem).mappingAt? x=none)
    (removed : value=0 → ∀ x, InRegion r x → (Memory.space o.store).mappingAt? x=none)
    (writes : ∀ w∈Free.wrapperWrites d, ∃ b∈W, Within w b) :
    HeapFrameW c.H W c.call.mem o.store J := by
  have intermediate := before.then_call (H₂:=H) out.cm
    (fun x h => ⟨r,List.mem_append_right _ member,h.2⟩)
    (by intro w hw x hx;obtain ⟨b,hb,lo,hi⟩ := writes w hw
        exact .inl ⟨b,hb,Nat.le_trans lo hx.1,Nat.lt_of_lt_of_le hx.2 hi⟩)
    (fun q h x hit => ⟨q,List.mem_append_right _ h,hit⟩)
  have previous {x} (off : OffHeap c.H J x) (same : ¬changed value r x) : OffHeap c.H H x := by
    intro q h hit;rcases List.mem_append.mp h with old|h
    · exact off q (List.mem_append_left _ old) hit
    · rcases cover q h with kept|⟨rfl,z⟩
      · exact off q (List.mem_append_right _ kept) hit
      · exact same ⟨z,hit⟩
  refine ⟨?_,?_,intermediate.files,intermediate.kernel⟩
  · intro x off; by_cases ch : changed value r x
    · exact (removed ch.1 _ ch.2).trans (initial _ ch.2).symm
    · exact intermediate.mappings x (previous off ch)
  · intro x low off outside; by_cases ch : changed value r x.toNat
    · rw [memByte_kernel _ _ low,memByte_kernel _ _ low]
      simp only [Memory.byte,Memory.location,AddressSpace.resolve,removed ch.1 _ ch.2,initial _ ch.2]
      rfl
    · exact intermediate.bytes x low (previous off ch) outside

/-- After a dedicated allocation fails to obtain metadata, block 38 passes the
byte length in R12 to munmap. Every wrapper return preserves the incoming
frame at depth ≥144, including when the last page is only partly used. -/
theorem dedicated_unmap_scratch_le {c : HeapCall} {H r depth} (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) (hp : HeapPre c c.call.args c.call.mem depth) (fits : 144 ≤ depth)
    (prior : HeapFrameW c.H (ownWrites c depth) c.call.mem m H) (member : r ∈ H.regions)
    (sp : word v 4 = c.call.rsp - 72) (fs : word v 53 = c.tp)
    (sys : HeapSys m) (inj : AllInjective m) (errno : ErrnoOk c.E m c.tp)
    (wr : Writable image.code m (word v 4 - 8) 8)
    (pages : ∀ x, ProvableZdr.Llama2c.Basic.Space.Outside ((word v 3).toNat / 4096)
      (LinuxUser.Syscalls.Memory.Range.pageCount (word v 12)) x ↔ ¬ InRegion r x)
    (initial : ∀ x, InRegion r x → (Memory.space c.call.mem).mappingAt? x = none) :
    let pc := place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 156
    let z := memStore m (word v 4 - 8) pc
    ∃ u, (MallocImpl.blk 38 Fn.__libc_malloc_impl.b38 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" u z (.call "__libc_malloc_impl" 39 (some ⟨64,pc⟩) :: s)) ∧
      let d : Call := ⟨u,z⟩
      munmapArgs u = ⟨word v 3, word v 12⟩ ∧ ∀ o rs,
        MunmapPre d d.args d.mem → munmapSpec.post d o rs →
        ∃ value, word o.values 0 = (if Musl.ErrorResult value then -1 else value) ∧
          UnmapResult d r o value ∧
          (word o.values 0 = 0 → ∀ x, InRegion r x → (Memory.space o.store).mappingAt? x = none) ∧
          HeapFrameW c.H (ownWrites c depth) c.call.mem o.store
          (if word o.values 0 = 0 then H.unmapGroup r else H) := by
  intro pc z
  have edge : ∃ u, (MallocImpl.blk 38 Fn.__libc_malloc_impl.b38 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" u z (.call "__libc_malloc_impl" 39 (some ⟨64,pc⟩) :: s)) ∧
      munmapArgs u = ⟨word v 3,word v 12⟩ ∧ word u 4 = word v 4 - 8 ∧ word u 53 = word v 53 := by
    rw [Thread.blockStep_enter MallocImpl.lookup,Fn.__libc_malloc_impl.b38_eval]
    simp only [word] at wr
    simp only [wr,↓reduceIte]
    exact ⟨_,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,step,args,usp,ufs⟩ := edge
  refine ⟨u,step,args,?_⟩
  intro o rs pre post
  let d : Call := ⟨u,z⟩
  have loc : word v 4 - 8 = c.call.rsp - 80 := by rw [sp]; bv_omega
  have site : Within (word v 4 - 8,8) (scratchBase c depth,depth) := by
    rw [loc]; exact Malloc.stack_within (i := 80) hp (by decide) (by omega)
  have wrapper := Malloc.stack_within (i := 144) (n := 64) hp (by decide) fits
  have push := KeptBytes.store m (word v 4 - 8) pc
  have frame : HeapFrameW c.H (ownWrites c depth) c.call.mem z H := by
    apply prior.then_kept push inj sys.files (sys.space.imp fun _ h => h.1) (code := image.code)
    · intro w hw; obtain rfl := List.mem_singleton.mp hw; exact wr
    · intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact .inl ⟨_,by simp [ownWrites,scratch],site⟩
  have savedErr := errno.of_kept push inj (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have sub : Within (word v 4 - 8,8) (scratchBase c depth,depth+8) :=
      ⟨site.1,Nat.le_trans site.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    exact ⟨wr.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub hp.tlsApart.1⟩)
  have retFrame : Musl.wrapperFrame u munmapDepth = (c.call.rsp - 144,64) := by
    refine Prod.ext ?_ rfl
    change word u 4 - 64 = _
    rw [usp,loc]; bv_omega
  have writes : Free.wrapperWrites d = [(c.call.rsp - 144,64),(errnoAddr c.tp,4)] := by
    change [Musl.wrapperFrame u munmapDepth,(Musl.errnoSlotOf u z,4)] = _
    rw [retFrame,Free.slot_at savedErr (ufs.trans fs)]
  obtain ⟨value,rax,out,removed⟩ := Malloc.Public.rounded_wrapper_effect_rax
    (d := d) (mi := (word v 3,word v 12)) pages args pre (sys.of_kept push) (inj.of_space push.space) post
  have zero : word o.values 0 = 0 ↔ value = 0 := by
    rw [rax]
    by_cases err : Musl.ErrorResult value
    · have ne : value ≠ 0 := fun eq => (by decide : ¬ Musl.ErrorResult 0) (eq ▸ err)
      rw [ite_eq_left err]
      exact ⟨fun h => False.elim ((by decide : (-1 : BitVec 64) ≠ 0) h),fun h => (ne h).elim⟩
    · simp [err]
  refine ⟨value,rax,out,fun h => removed (zero.mp h),released_frame frame out member ?_ initial removed ?_⟩
  · intro q hq
    split
    · rename_i ok
      by_cases eq : q = r
      · exact .inr ⟨eq,zero.mp ok⟩
      · exact .inl ((List.mem_erase_of_ne eq).mpr hq)
    · exact .inl hq
  · intro w hw
    rw [writes] at hw
    rcases List.mem_cons.mp hw with rfl | last
    · exact ⟨_,by simp [ownWrites,scratch],wrapper⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨(errnoAddr c.tp,4),by simp [ownWrites,scratch],Nat.le_refl _,Nat.le_refl _⟩

end ProvableZdr.Mallocng.ScratchDepth
