import ProvableZdr.Llama2c.RunState.Machine.Retained
import ProvableZdr.Llama2c.RunState.Plan

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main.Cleanup

set_option maxHeartbeats 600000

private theorem weightKept {s t : KernelState} {base ranges} (kept : BytesKept s.external t.external ranges)
    (head : (base,216) ∈ ranges) (i : Nat) (hi : i<10) :
    transformerField t.external (base+80) i = transformerField s.external (base+80) i := by
  let k := if i<2 then 32+8*i else if i<9 then 48+8*i else if i=9 then 128 else 136+8*(i-10)
  have fits : 80+k+64/8≤216 := by unfold k; split <;> (try split) <;> (try split) <;> omega
  have addr : base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) := by rw [BitVec.ofNat_add]; bv_omega
  change memLoad _ (base+80+BitVec.ofNat 64 k) 64=memLoad _ (base+80+BitVec.ofNat 64 k) 64
  rw [addr]
  exact FileHeap.fieldKept kept head fits

/-- The ten original weight pointers precede the new state cells. The mapper
    descriptor, mapping base, and file size follow them in the retained suffix. -/
theorem transformerAtReturn {l H J base s t g}
    (weights : WeightPrefix l H s base)
    (kept : BytesKept s.external t.external (retained s base))
    (read : Readable t.external (memLoad s.external (base+80+272) 64) 7160352768)
    (apart : ∀ r ∈ J.regions, NumDisjoint (memLoad s.external (base+80+272) 64,7160352768) r.range)
    (object : reg t .rbx=base+80) (fd : DescriptorIs t.external 3 (.file l.ports.model))
    (installed : Installed t.external (base+80+136) (pointers g)) (inv : HeapInv (heapEnv l) t.external J)
    (order : g.map Grant.field=Field.all) (allocs : J.allocs=allocated H.allocs g) :
    Transformer l J t base := by
  have head : (base,216)∈retained s base := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have tail : (base+344,632)∈retained s base := List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have field := weightKept kept head
  have fdWord := FileHeap.fieldKept kept tail (by decide : 0+32/8≤632)
  have ptrWord := FileHeap.fieldKept kept tail (by decide : 8+64/8≤632)
  have lenWord := FileHeap.fieldKept kept tail (by decide : 16+64/8≤632)
  have ptr : memLoad t.external (base+80+272) 64=memLoad s.external (base+80+272) 64 := by
    rw [show base+80+272=base+344+BitVec.ofNat 64 8 by bv_omega];exact ptrWord
  have preserved : WeightPrefix l H t base := by
    refine ⟨fun i hi => ?_,fun i hi j hj => ?_,?_,?_,?_,?_⟩
    · rw [field i hi]; exact weights.owns i hi
    · rw [field i hi,field j (by omega)]; exact weights.distinct i hi j hj
    · rw [field 9 (by decide)]; exact weights.classifier
    · calc
        _ = memLoad s.external (base+80+264) 32 := by
          rw [show base+80+264=base+344+BitVec.ofNat 64 0 by bv_omega];exact fdWord
        _ = 3 := weights.fd
    · calc
        _ = memLoad s.external (base+80+280) 64 := by
          rw [show base+80+280=base+344+BitVec.ofNat 64 16 by bv_omega];exact lenWord
        _ = _ := weights.length
    · rw [ptr]
      exact ⟨weights.mapping.1,weights.mapping.2.1,weights.mapping.2.2.1,weights.mapping.2.2.2.1,read⟩
  have grants := recordGrants (old:=H.allocs) (g:=g) (order ▸ (by decide : Field.all.Nodup))
  rw [order] at grants
  exact preserved.transformer object fd installed inv (allocs.trans grants) (fun r hr => by rw [ptr];exact apart r hr)

end ProvableZdr.Llama2c.RunState.Machine
