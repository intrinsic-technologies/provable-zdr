import ProvableZdr.Llama2c.Main.Cleanup.DestructorFrame
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPre
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng

theorem heapSysAtCut {l s} (h : KernelFacts l s) : HeapSys s.external :=
  ⟨⟨h.quiet.current,h.noKvm,h.noHandler⟩,h.space,⟨h.allocatedFiles,h.allocatedMappings⟩,h.filesApart,h.process⟩

/-- Admission to the public free row at its physical sampler entry. Its RDI
comes from the actual stack slot, and RET uses this decision prefix's word.
Both the heap and the allocation that rules out cold initialization belong to
this same cut. -/
theorem samplerFreeAdmission {l ds H} (atFree : At l .freeSampler (atPrefix l ds))
    (cut : CutState l .freeSampler ds H) :
    let s := atPrefix l ds
    let hc := freeCallAt l H s
    (freeSpec (HeapReply (some l.tid))).pre hc hc.call.args s.external := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  obtain ⟨⟨res,tr,t,sorted,tok⟩,live,_⟩ := cut.extra
  obtain ⟨entered,_,_,_,frm,whereSp,_,_⟩ := cut.saved
  have frameBase : base = reg (atPrefix l entered) .rsp-968 := whereSp
  have arg : reg s .rdi = memLoad s.external (base+56) 64 := by
    rw [frameBase]
    exact frm
  have sp : (base+968)-976 = reg s .rsp := by dsimp only [base]; bv_omega
  have read := res.window.readAt (k:=976) (n:=8) (by decide) (by decide)
  change Readable s.external ((base+968)-976) 8 at read
  rw [sp] at read
  have address : base-8=reg s .rsp := by dsimp only [base]; bv_omega
  have limit : (reg s .rsp).toNat+8≤AddressSpace.userAddressLimit := by rw [←address]; exact res.destructorReturnBound
  have retWord : Word s (reg s .rsp) 8 0x40129d := atFree.2.1
  have ret : memLoad s.external (reg s .rsp) 64 = 0x40129d :=
    BuildTokenizerSampler.loadOfWord read (by decide) limit retWord (by decide)
  apply res.nativeFree atFree.1.current cut.heap.inv (heapSysAtCut cut.kernel) cut.shutdown
    tr.mapping ⟨_,tok.records.scores⟩ (ret ▸ (by decide : (0x40129d#64).toNat < Memory.userLimit))
  rw [arg]
  exact live.imp_right (fun owns => ⟨_,owns⟩)

end ProvableZdr.Llama2c.Main.Cleanup
