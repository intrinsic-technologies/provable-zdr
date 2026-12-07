import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open NativeEncode Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Observe

noncomputable def ordinaryTable (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    let pc := e.place.base + BitVec.ofNat 64 off
    MallocReach.ordinaryPC pc && decide (requirement pc = .ordinary)

/-- Certificates indexed by the linked function and placement. -/
structure Rows (e : Entry KernelData) : Prop where
  writes : ∀ b body, e.func.blocks b = some body → BodyKeeps body
  decode : table e = true
  ordinary : ordinaryTable e = true

theorem Rows.observe {e} (rows : Rows e) {l : Launch} {x t}
    (found : Img.image.entry t.fn = some e)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) :
    MallocReach.ordinaryPC x.machine.RIP = true ∧ ChatDecode l x := by
  obtain ⟨entry,linked,rip⟩ := (running_relation ag run).boundary.rip
  cases Option.some.inj (linked.symm.trans found)
  let j := e.fn.code.firsts.get t.label + t.index
  change x.machine.RIP = e.place.pc e.fn.code j at rip
  have mem := List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j)
  have check : checkedPC x.machine.RIP = true := rip ▸ List.all_eq_true.mp rows.decode _ mem
  obtain ⟨ord,req⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows.ordinary _ mem)
  obtain ⟨lo,hi⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have req' : requirement x.machine.RIP = .ordinary := rip ▸ of_decide_eq_true req
  have allow := decoded rfl (fetch ag run lo hi) check (req' ▸ trivial)
  refine ⟨rip ▸ ord,?_⟩
  intro _ i _ _ _
  refine ⟨by simp [Composition.callAt],?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact allow

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode
