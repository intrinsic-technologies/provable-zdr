import ProvableZdr.Mallocng.Public.DedicatedFields
import ProvableZdr.Mallocng.Public.WarmStores

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes)
open AllocSlot (consGroup emptySlotsOfFresh consGroup_mem HasBacking GroupApart GroupOrigin initContext_apart)

theorem attach_frame {c : HeapCall} {m H r owner W}
    (old : HeapFrameW c.H W c.call.mem m H) :
    HeapFrameW c.H W c.call.mem m (attachOwner H r owner) := by
  let J := attachOwner H r owner
  let t := {r with kind:=RegionKind.group owner}
  have off {x : Nat} (h : OffHeap c.H J x) : OffHeap c.H H x := by
    intro q hq hit
    rcases List.mem_append.mp hq with orig|curr
    · exact h _ (List.mem_append_left _ orig) hit
    · by_cases eq : q=r
      · subst q;exact h t (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) hit
      · exact h q (List.mem_append_right _ (List.mem_append_left _ ((List.mem_erase_of_ne eq).mpr curr))) hit
  exact ⟨fun x hx => old.mappings x (off hx),fun x lo hx wr => old.bytes x lo (off hx) wr,old.files,old.kernel⟩

/-- Giving a pending region its owner preserves every address in the public frame. -/
theorem caller_attach {c m H r owner} (old : CallerMemory c m H) (member : r∈H.regions)
    (inv : HeapInv c.E m (attachOwner H r owner)) : CallerMemory c m (attachOwner H r owner) := by
  let J := attachOwner H r owner
  let t := {r with kind:=RegionKind.group owner}
  have after {q : Region} (hq : q∈J.regions) : ∃ a∈H.regions, a.range=q.range := by
    rcases List.mem_append.mp hq with h|h
    · exact ⟨q,List.mem_of_mem_erase h,rfl⟩
    · obtain rfl := List.mem_singleton.mp h;exact ⟨r,member,rfl⟩
  refine ⟨⟨inv,old.inj,old.errno,old.sys,attach_frame old.frame,
    old.keep,old.users,old.allocs,old.base,?_,old.saves⟩,old.read,old.write,?_,?_,?_⟩
  · intro k hk;refine ⟨?_,(old.anchors k hk).2⟩
    intro q hq;obtain ⟨a,ha,e⟩ := after hq;exact e ▸ (old.anchors k hk).1 a ha
  · intro q hq;obtain ⟨a,ha,e⟩ := after hq;exact e ▸ old.stackRegions a ha
  · intro q hq;obtain ⟨a,ha,e⟩ := after hq;exact e ▸ old.tlsRegions a ha
  · intro q hq;obtain ⟨a,ha,e⟩ := after hq;exact e ▸ old.errnoRegions a ha

/-- Publish the initialized off-ring singleton while preserving the caller's live buffers. -/
theorem publication_memory_at_depth {c H m g}
    (hp : HeapPre c c.call.args c.call.mem) (caller : CallerMemory c m H)
    (origin : GroupOrigin H g) (apart : GroupApart H g)
    (shape : DedicatedShape g (request c) (dedicatedPages c))
    (zero : g.prev=0 ∧ g.next=0 ∧ g.avail=0 ∧ g.freed=0 ∧ g.activeByte=0)
    (slot : AreaSlot H g.addr) (issued : H.Issued g.addr) (fresh : g.addr∉H.metaAddrs++H.freeAddrs)
    (pair : memLoad m g.addr 128=0)
    (bytes : ∀ a : BitVec 64,InRange g.extent a.toNat → Field.Holds m ⟨a,1,0⟩) :
    CallerMemory c (publishMem m g) (consGroup H g) ∧
      (HeapFrameW c.H (ownWrites c ScratchDepth.dedicatedDepth) c.call.mem m H →
        HeapFrameW c.H (ownWrites c ScratchDepth.dedicatedDepth) c.call.mem (publishMem m g) (consGroup H g)) := by
  let z := storeFields m (dedicatedFields g)
  let J := consGroup H g
  have inv := caller.inv
  have back := origin.backing inv.1
  have area := back.initArea inv.1.layout inv.2.1 slot hp.code
  have fields := dedicated_fields inv area caller.inj back slot zero pair bytes
  have kept := storeFields_kept m (dedicatedFields g)
  have put := KeptBytes.store z (ctxAddr+12) (((memLoad z (ctxAddr+12) 32).setWidth 64+1).setWidth 32)
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have hh : Within (g.group,8) (g.group,9) := ⟨Nat.le_refl _,by dsimp only;omega⟩
  have ext : Within (g.group,8) g.extent := ⟨Nat.le_refl _,by dsimp only [Meta.extent];omega⟩
  have old : HeapMem c.E z H := by
    apply inv.2.1.frame caller.inj kept
    intro w hw;obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
    rcases dedicated_field_sites area hf with ⟨sub,_⟩|eq
    · exact ⟨Nat.le_trans sub.2 area.metaR.1,fun x hx => NumDisjoint.within (same _) sub (inv.1.layout.unused_apart issued fresh hx)⟩
    · rw [eq];exact ⟨Nat.le_trans hh.2 area.groupR.1,fun x hx => NumDisjoint.within (same _) hh (apart.header x hx)⟩
  have wf := dedicated_cons_wf inv.1 shape ⟨zero.2.2.1,zero.2.2.2.1,zero.1,zero.2.1⟩ origin apart issued fresh
  have newMem := consGroup_mem old (emptySlotsOfFresh inv.1 (fun h => fresh (List.mem_append_left _ h))) fields.1 fields.2
  have ctx := initContext_apart wf.layout 0 (by decide) (Or.inr rfl)
  have finalMem : HeapMem c.E (publishMem m g) J := by
    apply newMem.frame (caller.inj.of_space kept.space) put
    intro w hw;obtain rfl := List.mem_singleton.mp hw
    exact ⟨Nat.le_trans ctx.1.2 newMem.ctxRW.1.1,ctx.2⟩
  have space : HeapData c.E (publishMem m g) J := (inv.2.2.of_kept (kept.trans put)).congr rfl rfl rfl rfl
  have writes (w : Range) (hw : w ∈ (dedicatedFields g).map Field.range ++ [(ctxAddr+12,4)]) :
      Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w := by
    rcases List.mem_append.mp hw with h|h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      rcases dedicated_field_sites area hf with ⟨sub,_⟩|eq
      · exact .inr (issued_write inv.1 issued sub)
      · rw [eq];obtain ⟨r,hr,⟨a,kind⟩,inside⟩ := back
        exact .inr ⟨⟨r,hr,by rw [kind];rfl,ext.trans inside⟩,
          fun x hx => NumDisjoint.within (same _) ext (apart.users x hx)⟩
    · obtain rfl := List.mem_singleton.mp h;exact .inl ctx.1
  constructor
  · exact (caller_stores 72 (by decide) (by decide) hp caller (kept.trans put) (fun w hw => .inr (writes w hw))
      ⟨wf,finalMem,space⟩ rfl rfl rfl).1
  · intro prior
    exact ScratchDepth.bounded_stores prior (kept.trans put) caller.inj caller.sys caller.inv
      (ScratchDepth.dedicated_stack hp caller.write) rfl (fun w hw => .inr (writes w hw))

theorem publication_memory {c H m g}
    (hp : HeapPre c c.call.args c.call.mem) (caller : CallerMemory c m H)
    (origin : GroupOrigin H g) (apart : GroupApart H g)
    (shape : DedicatedShape g (request c) (dedicatedPages c))
    (zero : g.prev=0 ∧ g.next=0 ∧ g.avail=0 ∧ g.freed=0 ∧ g.activeByte=0)
    (slot : AreaSlot H g.addr) (issued : H.Issued g.addr) (fresh : g.addr∉H.metaAddrs++H.freeAddrs)
    (pair : memLoad m g.addr 128=0)
    (bytes : ∀ a : BitVec 64,InRange g.extent a.toNat → Field.Holds m ⟨a,1,0⟩) :
    CallerMemory c (publishMem m g) (consGroup H g) :=
  (publication_memory_at_depth hp caller origin apart shape zero slot issued fresh pair bytes).1


end ProvableZdr.Mallocng.Malloc.Public
