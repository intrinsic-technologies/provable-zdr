import ProvableZdr.Llama2c.Main.Cleanup.Sites
import ProvableZdr.Llama2c.Free.Prefix
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs ProvableZdr.Llama2c.Free Mallocng.ScratchDepth.Interior Observe

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem decodeState : table ⟨Img.Fn.free_run_state.fn,Img.place_free_run_state⟩=true := by check_decodes
private theorem decodeTransformer : table ⟨Img.Fn.free_transformer.fn,Img.place_free_transformer⟩=true := by check_decodes

private def ordinaryPC (pc : BitVec 64) : Prop :=
  requirement pc=.ordinary ∧ pc≠0x40639d ∧ pc≠0x406040 ∧ pc≠0x406127 ∧ pc≠0x401040
private instance (pc : BitVec 64) : Decidable (ordinaryPC pc) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
private noncomputable def ordinaryTable (e : Entry KernelData) :=
  (0::Linux.Decode.tableVals e.fn.code.offsets).all fun off => decide (ordinaryPC (e.place.base+BitVec.ofNat 64 off))

private theorem tables {e} (k : Owner) (found : Img.image.entry k.symbol=some e) : table e=true ∧ ordinaryTable e=true := by
  cases k with
  | state =>
    cases Option.some.inj ((show Img.image.entry "free_run_state"=some ⟨Img.Fn.free_run_state.fn,Img.place_free_run_state⟩ from rfl).symm.trans found)
    exact ⟨decodeState,by decide +kernel⟩
  | transformer =>
    cases Option.some.inj ((show Img.image.entry "free_transformer"=some ⟨Img.Fn.free_transformer.fn,Img.place_free_transformer⟩ from rfl).symm.trans found)
    exact ⟨decodeTransformer,by decide +kernel⟩

/-- Every instruction cursor of either destructor is outside the allocator
    entries and exit, and the actual fetched instruction is permitted. -/
theorem cursorFacts {l : Launch} {x t now} (k : Owner) (fn : t.fn=k.symbol)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (state : atPrefix l now=x.machine) :
    (∀ input, Observed l x.machine (.run input)) ∧ publicRequest x.machine x.machine.RIP=none ∧ SiteFacts l now := by
  obtain ⟨e,found,rip⟩ := (running_relation ag run).boundary.rip
  let j := e.fn.code.firsts.get t.label+t.index
  change x.machine.RIP=e.place.pc e.fn.code j at rip
  have member := List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j)
  obtain ⟨valid,ordinary⟩ := tables k (fn ▸ found)
  have checked : checkedPC x.machine.RIP=true := rip ▸ List.all_eq_true.mp valid _ member
  have normal : ordinaryPC x.machine.RIP := rip ▸ of_decide_eq_true (List.all_eq_true.mp ordinary _ member)
  obtain ⟨guard,mal,cal,free,exit_⟩ := normal
  obtain ⟨lo,hi⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  refine ⟨fun _ => ⟨by simp [Composition.callAt],?_⟩,by unfold publicRequest; rw [ite_eq_right mal,ite_eq_right cal,ite_eq_right free],?_⟩
  · intro q h
    simp only [Composition.decodeAt,List.mem_singleton] at h
    subst q
    exact decoded rfl (fetch ag run lo hi) checked (by rw [guard]; trivial)
  · constructor
    · rintro _ pc (rfl|rfl)
      · exact (mal (state ▸ pc.rip)).elim
      · exact (cal (state ▸ pc.rip)).elim
    · intro pc
      exact (exit_ (state ▸ pc.rip)).elim

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
