import ProvableZdr.Mallocng.Public.MapInput
import ProvableZdr.Mallocng.Public.MapFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Range NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

abbrev groupWritesAt (c : HeapCall) (offset : Nat) : List Range := [(c.call.rsp-BitVec.ofNat 64 (offset+64),64),(errnoAddr c.tp,4)]

abbrev groupWrites (c : HeapCall) : List Range := groupWritesAt c 176

theorem group_write_fields {c m H sc} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H sc) {w} (hw : w∈groupWrites c) :
    ∀ f∈H.fields, NumDisjoint f.range w := by
  rcases List.mem_cons.mp hw with rfl|rest
  · exact inner_fields hp mem caller (stack_within hp (by decide) (by decide))
  · obtain rfl := List.mem_singleton.mp rest
    have apart := hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
    exact mem.inv.1.layout.apart_fields apart.2.2 apart.1.symm (fun r hr => (caller.errnoRegions r hr).symm)

/-- The mapped-group wrapper preserves upper stack words at its actual depth, and every
previously issued metadata slot lies outside the new mapping. -/
theorem group_return_view {c sc H addr m z ax pages extra offset}
    (hp : HeapPre c c.call.args c.call.mem) (mem : MemoryState c m H) (caller : SlotCaller c m H sc)
    (low : 60≤offset) (cap : offset+64≤stackScratch)
    (eff : GroupEffect c.E H m z ax addr pages extra (groupWritesAt c offset)) :
    MetaReturnView c m z (mapHeap H extra) sc offset ∧
      ∀ a, H.Issued a → memLoad z a 128=memLoad m a 128 := by
  have base : CallerMemory c m H :=
    ⟨mem,caller.read,caller.write,caller.stackRegions,caller.tlsRegions,caller.errnoRegions⟩
  obtain ⟨now,load⟩ := mapped_caller (offset+64) (by omega) cap hp base eff
  have stackLoad {k n : Nat} (hk : k≤offset) (hn : n/8≤k+8) := load k n (by omega) hn
  refine ⟨⟨now.toMemoryState,⟨(stackLoad (n:=32) low (by decide)).trans caller.savedClass,
    now.read,now.write,now.stackRegions,now.tlsRegions,now.errnoRegions⟩,fun hk hn => stackLoad hk hn⟩,?_⟩
  intro held issued
  obtain ⟨A,hA,j,hj,e,_⟩ := issued
  obtain ⟨r,hr,kind,area,_⟩ := mem.inv.1.layout.slot_region (show AreaSlot H held from ⟨A,hA,j,hj,e⟩)
  have links : Within (held,16) r.range := (show Within (held,16) (held,metaBytes) from
    ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 16≤metaBytes) _⟩).trans area
  have read := (mem.inv.2.1.rw r hr (by rw [kind];rfl)).1.sub links.1 links.2
  have sub := stack_within (i:=offset+64) (n:=64) hp (by omega) cap
  have full : Within (c.call.rsp-BitVec.ofNat 64 (offset+64),64) (scratchBase c,stackScratch+8) :=
    ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  apply AM.cm_load eff.frame read.1 (fun i hi => eff.layout.mapped (AM.mapped_of_readable read i hi))
  intro i hi w hw
  have sep : NumDisjoint (held,16) w := by
    rcases List.mem_cons.mp hw with rfl|rest
    · exact NumDisjoint.within links full (caller.stackRegions r hr)
    · obtain rfl := List.mem_singleton.mp rest
      exact NumDisjoint.within links ⟨Nat.le_refl _,Nat.le_refl _⟩ (caller.errnoRegions r hr).symm
  unfold NumDisjoint at sep; dsimp only at *; omega

/-- The public caller of the first alloc_slot uses the 176-byte offset. -/
theorem group_memory_after {c sc d H addr m z ax pages extra}
    (hp : HeapPre c c.call.args c.call.mem) (input : SlotInput c sc d) (old : MapMemory c sc d H addr m)
    (issued : H.Issued addr) (eff : GroupEffect c.E H m z ax addr pages extra (groupWrites c)) :
    MapMemory c sc d (mapHeap H extra) addr z := by
  obtain ⟨view,links⟩ := group_return_view hp old.mem old.caller (by decide) (by decide) eff
  have frame := ScratchDepth.mmap_return_frame (offset:=240) old.frame extra eff.frame
    (Nat.le_trans (by decide : 720≤stackScratch) hp.stack.1) (by decide) (by decide)
  refine ⟨view.memory,frame,view.caller,⟨?_,?_⟩,(view.load (k:=168) (n:=128) (by decide) (by decide)).trans old.pair,
    (links _ issued).trans old.links⟩
  · intro i
    rw [inner_slot_addr input]
    have part := stack_within (i:=80+8*i.val) (n:=8) hp (by omega) (by have := i.isLt;unfold stackScratch;omega)
    exact view.caller.read.sub part.1 part.2
  · intro i
    apply Eq.trans _ (old.saves.val i);rw [inner_slot_addr input]
    exact view.load (by have := i.isLt;omega) (by omega)

end ProvableZdr.Mallocng.Malloc.Public
