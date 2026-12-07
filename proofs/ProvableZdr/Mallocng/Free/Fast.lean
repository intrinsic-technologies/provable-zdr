import ProvableZdr.Mallocng.Free.Prepare
import ProvableZdr.Mallocng.Free.Dispatch
import ProvableZdr.Mallocng.Free.Restore
import ProvableZdr.Mallocng.Free.Footprint
import ProvableZdr.Mallocng.Free.Null

/-! The complete non-null fast path of the public free contract. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call StepsLe ExecWithin Range NumDisjoint KeptBytes AllInjective)

theorem meta_keeps_saved {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (bound : BoundaryApart c) {k w} (hk : k ∈ [0,8,16,24,32]) (hw : MetaWrite c.H w) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (stackWord c.call k,8) w := by
  obtain ⟨r,hr,kind,sub⟩ := hw.region
  refine ⟨Nat.le_trans sub.2 (pre.inv.1.regionsLow r hr), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | inStack
  · simp [stackWord]
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub (bound.returnRegions r hr)
  have inside : Within (stackWord c.call k,8) (scratchBase c freeScratch,freeScratch) := by
    rcases inStack with rfl | rfl | rfl | rfl <;> exact stack_within pre (by decide) (by decide)
  exact NumDisjoint.within inside sub ((pre.scratchApart _ (by simp [scratch])).2.1 r hr).symm

theorem fast_run {Rule} {c : HeapCall} {g s n} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (bound : BoundaryApart c)
    (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots) (owner : s.owner = g.addr)
    (geom : SlotGeom g s) (live : s.occ = .user n) (ptr : word c.call.args 7 = s.ptr)
    (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (fast : fastCase g s.idx) :
    ∃ o, ExecWithin image 231 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧
      (freeSpec Rule).post c o [] := by
  obtain ⟨v, start, inv, fv, mask, freed, self, all⟩ :=
    prepare pre code member slot owner geom live ptr nz exclusive
  have saves := push_footprint c.call.args c.call.mem
  have headers := header_footprint (pushed c.call.args c.call.mem) s.ptr
  have base := saves.trans headers
  have transit := dropUser_transit pre.inv.1 slot rfl (show s.occ.isUser = true by rw [live]; rfl)
  rw [owner] at transit
  have d := mask_dispatch v _ inv member geom (pre.inj.of_space base.space) code transit
    (congrArg Prod.fst fv) mask freed self all
  obtain ⟨_,w,path,fw,next⟩ := d.resolve_right (fun h => h.1 fast)
  have frame := fw.trans fv
  have stores := KeptBytes.store (headerMem c.call s.ptr) (g.addr + 28) (g.freed ||| selfMask s.idx)
  have tail := headers.trans stores
  have inHeap {a} (h : a ∈ headerWrites s.ptr ++ [(g.addr+28,4)]) : MetaWrite c.H a := by
    rcases List.mem_append.mp h with hd | ht
    · exact header_metaWrite pre.inv.1 slot hd
    · obtain rfl := List.mem_singleton.mp ht; exact mask_metaWrite pre.inv.1 member
  have restored := (pushed_restorable pre).of_kept tail (pre.inj.of_space saves.space)
    (fun k hk a ha => meta_keeps_saved pre bound hk (inHeap ha))
  obtain ⟨o, finish, back, store, df⟩ := restored_return restored pre.ret
    (sp := congrArg (fun q => q.2.1) frame) (frame := congrArg (fun q => q.2.2.2.2) frame)
  refine ⟨o, start.exec (path.exec finish), ?_⟩
  have kb := saves.trans tail
  have footprint : KeptBytes c.call.mem o.store
      (saveWrites c.call.rsp ++ (headerWrites s.ptr ++ [(g.addr+28,4)])) := store ▸ kb
  refine pure_post pre bound footprint (fun a ha => ?_) back df (store ▸ next) rfl
    (H' := (dropUser c.H s.ptr).updMetas (orMeta g s.idx)) rfl rfl rfl ?_
  · rcases List.mem_append.mp ha with hs | hm
    · exact .inl (save_inside pre hs)
    · exact .inr (.inr (inHeap hm))
  · rw [ptr]; exact allocs_dropUser

theorem fast_segment {Rule} {c : HeapCall} {g s n} {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (code : c.E.code = image.code)
    (bound : BoundaryApart c) (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots) (owner : s.owner = g.addr)
    (geom : SlotGeom g s) (live : s.occ = .user n) (ptr : word c.call.args 7 = s.ptr)
    (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (fast : fastCase g s.idx) :
    CallsSegment L tid obs (CallsEnd image (freeSpec Rule) c stack tid obs acc) 231 acc
      (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem stack) := by
  obtain ⟨o, run, post⟩ := fast_run (Rule := Rule) pre code bound member slot owner geom live ptr nz exclusive fast
  have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := freeSpec Rule) (rs := []) (s := stack)
    (acc := acc) (L := L) (tid := tid) (obs := obs) run rfl
    (fun loc => loc.enterFn (enter0 c.call.args c.call.mem [])) post (post_expiry Rule c [])
  simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
  exact seg

end ProvableZdr.Mallocng.Free
