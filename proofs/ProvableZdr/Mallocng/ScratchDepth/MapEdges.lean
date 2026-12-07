import ProvableZdr.Mallocng.ScratchDepth.KernelFrames
import ProvableZdr.Mallocng.MappingSites

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes AllInjective)
open ProvableZdr.Llama2c.StackWords (save_kept)
open AllocSlot (saved spills frameBound)

/-- The prologue saves six registers before block 24 pushes its return PC at
RSP−80. The wrapper's CallMem allowance extends the resulting frame to RSP−144. -/
theorem dedicated_mmap_scratch_le {c : HeapCall} (v : Regs) (s : List (Frame KernelData))
    (hp : HeapPre c c.call.args c.call.mem) (sp : word v 4 = c.call.rsp - 72) :
    let pc := place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 108
    let m := memStore (saved c.call) (word v 4 - 8) pc
    ∃ u, (MallocImpl.blk 24 Fn.__libc_malloc_impl.b24 v (saved c.call) s).blockStep image =
      .ofOption (Thread.enterFn image "__mmap" u m (.call "__libc_malloc_impl" 25 (some ⟨64,pc⟩) :: s)) ∧
      ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = ⟨0,word v 7 + 20,3,0x22,-1,0⟩ ∧
      ∀ extra : List Region, ∀ z, CallMem m z (fun x => ∃ r ∈ extra, InRange r.range x)
        [(c.call.rsp - 144,64),(errnoAddr c.tp,4)] →
        HeapFrameW c.H (ownWrites c 144) c.call.mem z {c.H with regions := c.H.regions ++ extra} := by
  intro pc m
  have narrow := pre_at_depth hp (by decide : 144 ≤ stackScratch)
  have pushAddr : word v 4 - 8 = c.call.rsp - 80 := by rw [sp]; bv_omega
  have pushIn : Within (word v 4 - 8,8) (scratchBase c 144,144) := by
    rw [pushAddr]; exact Malloc.stack_within (i := 80) narrow (by decide) (by decide)
  have save := save_kept c.call (spills c.call) c.call.mem
  have push := narrow.stack.2.2.sub pushIn.1 pushIn.2
  obtain ⟨u,call,args⟩ := MallocImpl.b24_mmap v (saved c.call) s (hp.code ▸ save.writable push)
  refine ⟨u,call,args,?_⟩
  intro extra z reply
  have stores := save.trans (KeptBytes.store (saved c.call) (word v 4 - 8) pc)
  have inside w (hw : w ∈ ProvableZdr.Llama2c.StackWords.ranges c.call (spills c.call) ++ [(word v 4 - 8,8)]) : Within w (scratchBase c 144,144) := by
    rcases List.mem_append.mp hw with spill | addr
    · exact saved_sites_at_depth narrow (by decide) spill
    · obtain rfl := List.mem_singleton.mp addr
      exact pushIn
  have frame : HeapFrameW c.H (ownWrites c 144) c.call.mem m c.H :=
    HeapFrameW.of_kept stores hp.inj hp.sys.files (hp.sys.space.imp fun _ h => h.1)
      (fun w hw => narrow.stack.2.2.sub (inside w hw).1 (inside w hw).2)
      (fun w hw => .inl ⟨_,by simp [ownWrites,scratch],inside w hw⟩)
  exact mmap_return_frame (offset := 144) frame extra reply narrow.stack.1 (Nat.le_refl _) (by decide)

/-- At each recursive group-mapping site, compose the incoming frame and block
65's two stores with the wrapper reply's 64-byte CallMem allowance. -/
theorem group_mmap_scratch_le {c : HeapCall} {I sc depth} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (prior : HeapFrameW c.H (ownWrites c 720) c.call.mem m I)
    (levels : depth + frameBound sc ≤ 4) (hp : HeapPre c c.call.args c.call.mem)
    (sp : word v 4 = c.call.rsp - BitVec.ofNat 64 (80 + 96 * depth + 88))
    (sys : HeapSys m) (inj : AllInjective m)
    (ws : Writable image.code m (word v 4 + 16) 8) (wr : Writable image.code m (word v 4 - 8) 8) :
    let pc := place_alloc_slot.pc Fn.alloc_slot.code 272
    let entry := memStore (memStore m (word v 4 + 16) (word v 10)) (word v 4 - 8) pc
    ∃ u, (AllocSlot.blk 65 Fn.alloc_slot.b65 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__mmap" u entry (.call "alloc_slot" 66 (some ⟨64,pc⟩) :: s)) ∧
      ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = ⟨0,word v 10,3,0x22,-1,0⟩ ∧
      ∀ extra : List Region, ∀ z, CallMem entry z (fun x => ∃ r ∈ extra, InRange r.range x)
        [(c.call.rsp - BitVec.ofNat 64 (80 + 96 * depth + 96 + 64),64),(errnoAddr c.tp,4)] →
        HeapFrameW c.H (ownWrites c 720) c.call.mem z {I with regions := I.regions ++ extra} := by
  intro pc entry
  obtain ⟨u,call,args⟩ := AllocSlot.b65_mmap v m s ws wr
  refine ⟨u,call,args,?_⟩
  intro extra z reply
  have narrow := pre_at_depth hp (by decide : 720 ≤ stackScratch)
  let base := 80 + 96 * depth
  have fits : base + 96 + 256 ≤ 720 := malloc_meta_scratch_le levels
  have top : word v 4 = c.call.rsp - BitVec.ofNat 64 (base + 88) := sp
  have saveAddr : word v 4 + 16 = c.call.rsp - BitVec.ofNat 64 (base + 72) := by
    rw [top,BitVec.ofNat_add,BitVec.ofNat_add]; bv_omega
  have pushAddr : word v 4 - 8 = c.call.rsp - BitVec.ofNat 64 (base + 96) := by
    rw [top,BitVec.ofNat_add,BitVec.ofNat_add]; bv_omega
  have stores := (KeptBytes.store m (word v 4 + 16) (word v 10)).trans
    (KeptBytes.store (memStore m (word v 4 + 16) (word v 10)) (word v 4 - 8) pc)
  have frame : HeapFrameW c.H (ownWrites c 720) c.call.mem entry I := by
    apply prior.then_kept stores inj sys.files (sys.space.imp fun _ h => h.1) (code := image.code)
    · intro w hw
      rcases List.mem_append.mp hw with save | push
      · obtain rfl := List.mem_singleton.mp save; exact ws
      · obtain rfl := List.mem_singleton.mp push; exact wr
    · intro w hw
      refine .inl ⟨(scratchBase c 720,720),by simp [ownWrites,scratch],?_⟩
      rcases List.mem_append.mp hw with save | push
      · obtain rfl := List.mem_singleton.mp save
        rw [saveAddr]; exact Malloc.stack_within narrow (by omega) (by omega)
      · obtain rfl := List.mem_singleton.mp push
        rw [pushAddr]; exact Malloc.stack_within narrow (by omega) (by omega)
  exact mmap_return_frame (offset := base + 96 + 64) frame extra reply narrow.stack.1 (by omega) (by omega)

end ProvableZdr.Mallocng.ScratchDepth
