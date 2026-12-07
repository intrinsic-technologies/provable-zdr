import ProvableZdr.Llama2c.Main.Cleanup.TransformerMiddle
import ProvableZdr.Llama2c.Main.Cleanup.TransformerNativeSite

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

set_option maxRecDepth 8192

/-- Turn the caller's native register bank into the checked memory operands
    for each mandatory release, including the first RBX spill of each loop. -/
theorem ordinalOperands {l base m H keep v i} {s : KernelState} {k : Free.Owner} {outer : Call}
    (h : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56)
    (main : (base,976)∈keep) (words : BytesKept s.external m keep)
    (site : i<k.calls) (bank : BeforeOrdinal outer i v m)
    (stack : outer.rsp=base-8) (object_ : word outer.args 7=base+BitVec.ofNat 64 (objectOffset k)) :
    Free.Room k i v m ∧
    memLoad (Free.saved i v m) (k.addr i v) 64=transformerField s.external (base+80) (fieldIndex k i) ∧
    Free.object i v=word outer.args 7 ∧ (i=0 → word v 4-8=base-16) ∧ Free.pushSP i v=base-24 := by
  have first (zero : i=0) : v=outer.args := (show v=outer.args ∧ _ from by simpa [BeforeOrdinal,zero] using bank).1
  have later (nz : i≠0) : OrdinalBank outer v m := by simpa [BeforeOrdinal,nz] using bank
  have spill (zero : i=0) : word v 4-8=base-16 := by rw [first zero]; change outer.rsp-8=_; rw [stack]; bv_omega
  have push : Free.pushSP i v=base-24 := by
    by_cases z : i=0
    · rw [Free.pushSP,ite_eq_left z,first z]; change outer.rsp-16=_; rw [stack]; bv_omega
    · rw [Free.pushSP,ite_eq_right z]
      have at_ := (later z).footer.sp.trans stack
      bv_omega
  have obj : Free.object i v=word outer.args 7 := by
    by_cases z : i=0
    · rw [Free.object,ite_eq_left z,first z]
    · rw [Free.object,ite_eq_right z,(later z).object]
  let off := objectOffset k+k.offset i
  have addr : k.addr i v=base+BitVec.ofNat 64 off := by rw [Free.Owner.addr,obj,object_,BitVec.add_assoc,BitVec.ofNat_add]
  have limit := (h.keepMapped _ main).1
  have bounds := (fieldRoom k site).1
  have position := toNat_add_ofNat limit (show off<976 by dsimp only [off]; omega)
  have read : Readable m (k.addr i v) 8 := by
    rw [addr]; apply (h.keepMapped _ main).sub <;> rw [position] <;> dsimp only [off] at * <;> omega
  have savedSlot : base-16=(base+968)-984 := by bv_omega
  have callSlot : base-24=(base+968)-992 := by bv_omega
  have wr := h.window.writeAt (k:=984) (n:=8) (by decide) (by decide)
  have room : Free.Room k i v m := ⟨fun z => (spill z).trans savedSlot ▸ wr,read,
    push.trans callSlot ▸ h.window.writeAt (k:=992) (n:=8) (by decide) (by decide)⟩
  refine ⟨room,?_,obj,spill,push⟩
  have original : memLoad m (k.addr i v) 64=transformerField s.external (base+80) (fieldIndex k i) := by
    rw [addr,fieldAt k site]; exact ByteFrame.keptLoad words main bounds
  by_cases z : i=0
  · rw [Free.saved,ite_eq_left z]
    apply Eq.trans _ original
    apply memLoad_memStore_apart_kernel (n:=64) m (word v 3) read.1
    rw [spill z,savedSlot]
    apply h.window.injective.apart read.1 wr.1
    right
    change ((base+968)-984).toNat+8≤(k.addr i v).toNat
    rw [addr,position]
    have p984 : ((base+968)-984).toNat=(base+968).toNat-984 := h.window.at_ (k:=984) (by decide)
    have p968 : ((base+968)-968).toNat=(base+968).toNat-968 := h.window.at_ (k:=968) (by decide)
    rw [BitVec.add_sub_cancel] at p968
    rw [p984,p968]
    have := h.window.low
    omega
  · rw [Free.saved,ite_eq_right z]; exact original

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
