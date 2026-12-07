import ProvableZdr.Mallocng.Malloc.Entry
import ProvableZdr.Mallocng.PureFrame

namespace ProvableZdr.Mallocng.Malloc
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open AllocSlot (saved spills)

/-- Each positive saved-register index falls inside malloc's scratch range. -/
theorem slotInside {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) (j : Fin 7) (nz : j ≠ 0) :
    Within (slot c.call j,8) (scratchBase c,stackScratch) := by
  have pos : j.val≠0 := fun h => nz (Fin.ext h)
  have hi := j.isLt
  exact stack_within hp (by omega) (by unfold stackScratch; omega)

theorem savedRegions {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) (r) (hr : r∈c.H.regions) (j : Fin 7) :
    NumDisjoint r.range (slot c.call j,8) := by
  by_cases z : j=0
  · subst j; simpa [slot] using (hp.scratchApart (c.call.rsp,8) (by simp)).2.1 r hr
  · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (slotInside hp j z) ((hp.scratchApart _ (by simp [scratch])).2.1 r hr)

theorem scratch_fields {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) {H} (wf : HeapWF c.E H)
    (regions : H.regions=c.H.regions) {w : Range} (sub : Within w (scratchBase c,stackScratch)) :
    ∀ f ∈ H.fields, NumDisjoint f.range w := by
  have off := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  intro f hf
  exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (wf.layout.apart_fields off.2.2 off.1.symm
    (fun r hr => off.2.1 r (regions ▸ hr)) f hf)

theorem saved_sites {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) {w}
    (hw : w∈ranges c.call (spills c.call)) : Within w (scratchBase c,stackScratch) := by
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hw
  exact slotInside hp p.1 (AllocSlot.spill_positive hp')

theorem saved_inv {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) : HeapInv c.E (saved c.call) c.H := by
  have kb := save_kept c.call (spills c.call) c.call.mem
  refine ⟨hp.inv.1,hp.inv.2.1.frame hp.inj kb (fun w hw => ?_),hp.inv.2.2.of_kept kb⟩
  have sub := saved_sites hp hw
  exact ⟨Nat.le_trans sub.2 hp.stack.2.1.1,scratch_fields hp hp.inv.1 rfl sub⟩

theorem availableWrite {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) : Free.MetaWrite H (g.addr+24,4) := by
  let f : Field := ⟨g.addr+24,4,g.avail.setWidth 64⟩
  have member : f ∈ HeapState.metaFieldsOf g := by simp [f,HeapState.metaFieldsOf]
  have a : g.addr ∈ H.metaAddrs++H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  obtain ⟨r,hr,kind,sub,_⟩ := wf.layout.struct_within a
  exact ⟨⟨r,hr,by rw [kind]; rfl,(metaField_within (wf.layout.struct_low a) member).trans sub⟩,
    fun x hx => wf.allocsApart x hx f (HeapState.mem_fields_meta hg member)⟩

end ProvableZdr.Mallocng.Malloc
