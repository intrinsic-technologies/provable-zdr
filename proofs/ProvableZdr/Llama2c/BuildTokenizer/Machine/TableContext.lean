import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontSeams
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontKeep

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete Mallocng Musl.Stdio
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup

/-- Both tokenizer table requests protect the model mapping, main's original
    ranges, the tokenizer pathname, and the saved builder frame. -/
noncomputable def tableRanges (s : KernelState) : List Range :=
  let base := reg s .rsp+8
  let model := (modelBase s.external base,mappingLength)
  tableKeep (mainCaller s).rsp (word (entryCall s).args 6) (model :: samplerKeep s.external base)

noncomputable def tableCall (l : Launch) (H : HeapState) (s : KernelState) (w : Regs) (m : KernelData) : HeapCall :=
  ⟨⟨w,m⟩,heapEnv l,H,0x418078,tableRanges s⟩

theorem tableCall.mainKeep {l H s w m} {r : Range} (hr : r ∈ samplerKeep s.external (reg s .rsp+8)) :
    r ∈ (tableCall l H s w m).keep := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem tableCall.statics {l H s w m} {r : Range} (hr : r ∈ FileHeap.staticRanges) :
    r ∈ (tableCall l H s w m).keep :=
  tableCall.mainKeep (List.mem_append_right _ hr)

theorem tableCall.path {l H s w m} : (reg s .rsi,8) ∈ (tableCall l H s w m).keep := by
  change (reg s .rsi,8) ∈ _ :: (word (entryCall s).args 6,8) :: _
  have path : word (entryCall s).args 6 = reg s .rsi := by simp only [entryCall,word,argsOf_get]; rfl
  rw [path]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem tableCall.saves {l H s w m} : (reg s .rsp-80,1112) ∈ (tableCall l H s w m).keep := by
  change (reg s .rsp-80,1112) ∈ ((mainCaller s).rsp-1056,1112) :: _
  rw [mainCaller_rsp,show reg s .rsp+8+968-1056 = reg s .rsp-80 by bv_omega]
  exact List.mem_cons_self

/-- The stored checkpoint pointer lies at offset 352, inside main's first
    protected range even after block 1 has stored the vocabulary pointer. -/
theorem tableCall.model {l entry H₀ ds J s depth w} (frame : TokFrame l entry H₀ ds J s depth) :
    (modelBase s.external (reg (atPrefix l entry) .rsp+8),mappingLength) ∈
      (tableCall l J (atPrefix l entry) w s.external).keep := by
  let base := reg (atPrefix l entry) .rsp+8
  have bank : (base,368) ∈ frameKeep (atPrefix l entry) := List.mem_cons_self
  have ptr : modelBase s.external base = modelBase (atPrefix l entry).external base := by
    change memLoad s.external (base+80+272) 64 = memLoad (atPrefix l entry).external (base+80+272) 64
    rw [show base+80+272 = base+BitVec.ofNat 64 352 by bv_omega]
    exact FileHeap.fieldKept frame.kept bank (by decide : 352+64/8≤368)
  change (modelBase s.external base,mappingLength) ∈ _ :: _ :: (modelBase (atPrefix l entry).external base,mappingLength) :: _
  rw [ptr]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem TokenizerSlot.transformerMem {l H s} (slot : TokenizerSlot l H s) :
    TransformerMem l H s.external (reg s .rsp+8) :=
  ⟨slot.built.owns,slot.built.distinct,slot.built.classifier,slot.built.fd,slot.built.descriptor,
    slot.built.length,slot.built.mapping⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
