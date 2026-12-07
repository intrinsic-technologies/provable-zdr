import ProvableZdr.Llama2c.Main.Startup.InstructionMain
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerEnter
import ProvableZdr.Llama2c.CallLegs.Turn
import ProvableZdr.Llama2c.Game.SiteIntervals

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c Spec Concrete
open ProvableZdr.Llama2c.Main.Startup CallLegs

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private abbrev excluded : List (BitVec 64) := [Cut.checkpoint.pc,0x40639d,0x406040,0x406127,0x401040]

private noncomputable def misses (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    !(excluded.contains (e.place.base + BitVec.ofNat 64 off))

private theorem mainMisses : misses ⟨Img.Fn.main.fn,Img.place_main⟩ = true := by decide +kernel
private theorem builderMisses : misses ⟨Img.Fn.build_transformer.fn,Img.place_build_transformer⟩ = true := by decide +kernel

private theorem builderChecked : Instruction.checked ⟨Img.Fn.build_transformer.fn,Img.place_build_transformer⟩ = true := by
  delta Instruction.checked Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

private theorem missesAt {x : State Img.image} {tid t e} (agree : Agrees Img.instrs.lifting x)
    (run : Running x tid t) (entry : Img.image.entry t.fn = some e) (table : misses e) :
    ∀ p ∈ excluded, x.machine.RIP ≠ p := by
  let j := e.fn.code.firsts.get t.label + t.index
  have pos : Thread.pc Img.image t = some (e.place.pc e.fn.code j) := by
    simp only [Thread.pc,Thread.nextAddr,entry,Option.map_some]; rfl
  have rip := Option.some.inj ((Instruction.fetch agree run).1.symm.trans pos)
  have member : e.fn.code.offsets.get j ∈ 0 :: Linux.Decode.tableVals e.fn.code.offsets :=
    List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _)
  have found := List.all_eq_true.mp table _ member
  have no : e.place.pc e.fn.code j ∉ excluded := by
    intro yes
    change (!excluded.contains (e.place.pc e.fn.code j)) = true at found
    rw [show excluded.contains (e.place.pc e.fn.code j) = true from List.contains_iff_mem.mpr yes] at found
    contradiction
  intro p inside eq
  exact no ((rip.symm.trans eq).symm ▸ inside)

/-- The table excludes every forbidden form at the actual fetched address.
    This gives the ordinary branch of the decoder rule directly. -/
private theorem observedAt {l : Launch} {x t e}
    (agree : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (entry : Img.image.entry t.fn = some e) (checked : Instruction.checked e = true) :
    ∀ i, Observed l x.machine (.run i) := by
  let j := e.fn.code.firsts.get t.label + t.index
  let pc := e.place.pc e.fn.code j
  have pos : Thread.pc Img.image t = some pc := by
    simp only [Thread.pc,Thread.nextAddr,entry,Option.map_some]
    rfl
  obtain ⟨physical,fetch⟩ := Instruction.fetch agree run
  have rip := Option.some.inj (physical.symm.trans pos)
  rw [rip] at fetch
  have member : e.fn.code.offsets.get j ∈ 0 :: Linux.Decode.tableVals e.fn.code.offsets :=
    List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _)
  have ok := List.all_eq_true.mp checked _ member
  change (decide (0x401000 ≤ pc.toNat ∧ pc.toNat+15 ≤ 0x401000+69718) && Instruction.ordinary pc) = true at ok
  obtain ⟨bounds,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨low,high⟩ := of_decide_eq_true bounds
  change Instruction.cleanForm (X86.Decode.selectForm features64 (Instruction.window pc)) = true at good
  rw [← fetch low high] at good
  intro i
  refine ⟨by simp [callAt],?_⟩
  intro q hq
  have eq := List.mem_singleton.mp hq
  subst q
  cases form : X86.Decode.selectForm features64 (fetchBytes x.machine) with
  | error _ => rw [form] at good; contradiction
  | ok f =>
    rw [form] at good
    have ordinary : (!Forbidden f) = true := good
    exact ⟨f,rfl,by simp only [Llama2c.AllowedIn,Llama2c.allowedAt,ordinary,Bool.true_or]⟩

theorem wrapperObservations {l : Launch} {x t} (agree : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (name : t.fn ∈ ["main","build_transformer"]) :
    (∀ i, Observed l x.machine (.run i)) ∧ ∀ p ∈ excluded, x.machine.RIP ≠ p := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at name
  rcases name with main | builder
  · have entry : Img.image.entry t.fn = some ⟨Img.Fn.main.fn,Img.place_main⟩ := by rw [main]; rfl
    exact ⟨observedAt agree run entry Instruction.mainSites,missesAt agree run entry mainMisses⟩
  · have entry : Img.image.entry t.fn = some ⟨Img.Fn.build_transformer.fn,Img.place_build_transformer⟩ := by rw [builder]; rfl
    exact ⟨observedAt agree run entry builderChecked,missesAt agree run entry builderMisses⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter
