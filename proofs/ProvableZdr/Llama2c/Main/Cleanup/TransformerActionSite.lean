import ProvableZdr.Llama2c.Main.Cleanup.TransformerRetained
import ProvableZdr.Llama2c.Main.Cleanup.TransformerActionReturn

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- The effect of the explicit CALL push at blocks 10, 12 and 14,
    for every register bank allowed by the guard and the CALL. -/
structure ActionEntry (l : Launch) (s : KernelState) (base : BitVec 64) (keep : List Range)
    (pages : Nat) (fileOpen : Bool) (H : HeapState) (a : Free.Action) (w z : Regs) (m : KernelData) : Prop where
  before : Retained l s base keep pages fileOpen (a.pushed w m) H
  heap : HeapHere (heapEnv l) H 0x418078 (protectedRanges base false keep) (a.pushed w m) (base+968) 32712 56
  savedBytes : BytesKept m (a.pushed w m) (saved base false)
  sp : word z 4=base-24
  ret : memLoad (a.pushed w m) (word z 4) 64=a.pc
  ptr : word z 7=actionArgument a s.external base
  length : a=.mapping → word z 6=checkpointLength
  fs : word z 53=0x418078
  df : z[22].get 1=0

theorem actionEntry {l s base keep pages fileOpen H J a v m outer}
    (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (old : Retained l s base keep pages fileOpen m J) (main : (base,976)∈keep)
    (bank : OrdinalBank outer v m) (obj : word outer.args 7=base+80)
    (stack : outer.rsp=base-8) (fs : word outer.args 53=0x418078)
    (away : ∀ r∈keep, NumDisjoint r (base-24,8))
    {w : Regs} (test : Free.Action.Tested a v m w) :
    Writable Img.code m (word w 4-8) 8 ∧ (a=.mapping → Readable m (word w 3+280) 8) ∧
    ∀ z, Free.Action.Called a w m z → ActionEntry l s base keep pages fileOpen J a w z m := by
  have eq_ (i : Nat) (small : i<Reg.count) (different : i∉[7,19]) :=
    congrArg (Value.get 64) (test.kept.get i small different)
  have fields := actionGuard built old.heap main old.words (bank.object.trans obj) a
  have pos : word w 4-8=base-24 := by
    have hw : word w 4=word v 4 := eq_ 4 (by decide) (by decide)
    have hv := bank.footer.sp.trans stack
    rw [hw]; bv_omega
  have offset_ : word w 4-8=base+968-992 := pos.trans (by bv_omega)
  have frame : InWindow (base+968) 32712 56 (word w 4-8,8) :=
    ⟨992,by decide,by change 8≤992+56; decide,offset_⟩
  have space : Writable Img.code m (word w 4-8) 8 :=
    offset_ ▸ old.heap.window.writeAt (k:=992) (n:=8) (by decide) (by decide)
  have bx : word w 3=word v 3 := eq_ 3 (by decide) (by decide)
  refine ⟨space,fun _ => bx ▸ fields.2.2.2.1,?_⟩
  intro z called
  have edit := KeptBytes.store m (word w 4-8) a.pc
  have enlarged := bankHere res old.heap false
  have live := old.store res edit
    (fun r hr => List.mem_singleton.mp hr ▸ ⟨992,by decide,by change 8≤992; decide,offset_⟩)
    (fun r hr u hu => List.mem_singleton.mp hu ▸ pos ▸ away r hr)
  refine ⟨live,enlarged.kept edit (fun r hr => List.mem_singleton.mp hr ▸ frame),?_,
    called.sp.trans pos,?_,called.ptr.trans (test.value.trans fields.2.2.1),?_,
    (actionControls bank fs test called).1,(actionControls bank fs test called).2⟩
  · apply ByteFrame.keptApart edit old.heap.window.injective
    · intro r hr
      have h := (enlarged.keepMapped r (List.mem_append_left keep hr)).1
      omega
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact (HeapHere.offWindow old.heap.stackOff old.heap.window frame).low
    · intro r hr u hu
      obtain rfl := List.mem_singleton.mp hu
      have bottom : (word w 4-8).toNat=(base+968).toNat-992 := offset_ ▸ old.heap.window.at_ (k:=992) (by decide)
      have valid := old.heap.window.low
      have pair : r=(base-16,8) ∨ r=(base-8,8) := by simpa [saved] using hr
      rcases pair with rfl|rfl
      · have top : (base-16).toNat=(base+968).toNat-984 := by
          rw [show base-16=base+968-984 by bv_omega]; exact old.heap.window.at_ (k:=984) (by decide)
        exact Or.inr (by change (word w 4-8).toNat+8≤(base-16).toNat; omega)
      · have top : (base-8).toNat=(base+968).toNat-976 := by
          rw [show base-8=base+968-976 by bv_omega]; exact old.heap.window.at_ (k:=976) (by decide)
        exact Or.inr (by change (word w 4-8).toNat+8≤(base-8).toNat; omega)
  · rw [called.sp]; exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ space
  · intro mapping
    rw [called.size,ite_eq_left mapping,bx]; exact fields.2.2.2.2

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
