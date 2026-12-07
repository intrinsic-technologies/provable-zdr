import ProvableZdr.Llama2c.MapWeights.OrdinaryCursor
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition CallLegs Mallocng.ScratchDepth.Interior Observe Img

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem mapperDecode : table ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ = true := by
  check_decodes

private theorem requirements :
    (0 :: Linux.Decode.tableVals Fn.memory_map_weights.fn.code.offsets).all
      (fun k => requirement (place_memory_map_weights.base + BitVec.ofNat 64 k) == .ordinary) = true := by
  decide +kernel

/-- The mapper's fetched instruction is allowed, including when the native
    store traps and its run produces a nonempty event list. -/
theorem mapperRunObserved {l : Launch} {x : State image} {t}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (fn : t.fn = "memory_map_weights")
    (i : StepInputs) : Observed l x.machine (.run i) := by
  obtain ⟨e,found,pc⟩ := (running_relation ag run).boundary.rip
  rw [fn] at found
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have offset := List.mem_cons.mpr (Linux.Decode.get_mem_vals Fn.memory_map_weights.fn.code.offsets
    (Fn.memory_map_weights.fn.code.firsts.get t.label + t.index))
  have check : checkedPC x.machine.RIP = true := pc ▸ List.all_eq_true.mp mapperDecode _ offset
  have kind : requirement x.machine.RIP = .ordinary := pc ▸ (beq_iff_eq.mp (List.all_eq_true.mp requirements _ offset))
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  refine ⟨by simp [Composition.callAt],?_⟩
  intro q hq
  simp only [Composition.decodeAt,List.mem_singleton] at hq
  subst q
  exact decoded rfl (fetch ag run bounds.1 bounds.2) check (by rw [kind]; trivial)

end ProvableZdr.Llama2c.MapWeights
