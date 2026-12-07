import ProvableZdr.Llama2c.Main.Cleanup.TransformerStatePlan
import ProvableZdr.Llama2c.Main.Cleanup.TransformerActionSite

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

/-- Block 11 retains the mapping. At block 13 musl has returned from
    munmap and the caller has dropped the mapping from its keep list. At
    block 15 the regular descriptor has closed. All three have paid the
    same ten frees and still carry the outer register bank. -/
structure AfterWeights (l : Launch) (s : KernelState) (base : BitVec 64) (d : Call) (H : HeapState)
    (label : Nat) (v : Regs) (m : KernelData) (J : HeapState) : Prop where
  retained : Retained l s base (if label=11 then freeKeep s.external base else mainKeep base)
    H.dataPages (decide (label≤13)) m J
  bank : OrdinalBank d v m
  allocs : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs 10

noncomputable def destructorPlan (l : Launch) (s : KernelState) (base : BitVec 64) (d : Call) (H : HeapState) :
    Free.Transformer.Plan where
  outer := d
  tid := l.tid
  env := heapEnv l
  initial := H
  fields := transformerField s.external (base+80)
  holds := fun i v m J _ => if i≤9 then
      OrdinalAt l s base (freeKeep s.external base) H.dataPages true d (transformerField s.external (base+80)) H i v m J
    else AfterWeights l s base d H i v m J
  frame := fun o _ => ∃ J, Retained l s base (mainKeep base) H.dataPages false o.store J ∧
    J.allocs = Free.remaining (transformerField s.external (base+80)) H.allocs 26
  classifier := transformerField s.external (base+80) 9
  mapping := modelBase s.external base
  length := checkpointLength
  fd := 3
  run := fun i => transformerField s.external (base+80) (10+i)

theorem scratchWithModel {l s H base} (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (tailCall : Bool) : ∀ r∈freeKeep s.external base,
      NumDisjoint r (base+968-BitVec.ofNat 64 (offset tailCall+freeScratch),freeScratch) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|main
  · exact scratchMapped res built.mapping tailCall
  · exact scratchMain res tailCall r main

theorem weightsPrefix {l s base H d} (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (initial : Retained l s base (freeKeep s.external base) H.dataPages true d.mem H)
    (sp : d.rsp=base-8) (obj : word d.args 7=base+80) (fs : word d.args 53=0x418078)
    (df : d.args[22].get 1=0) : Free.PrefixReady .transformer (destructorPlan l s base d H).toPlan := by
  apply prefixReady res initial rfl rfl (List.mem_cons_of_mem _ List.mem_cons_self) sp obj fs df (fun _ _ => rfl)
    (fun i hi => nextOwned built (by change i<9 at hi; omega)) (fun _ hr => spillsClear res built.mapping hr)
    (scratchWithModel res built false)
  intro i hi v m J rs
  change i≤9 at hi
  simp only [destructorPlan,ite_eq_left hi]
  rfl

theorem guardFields {l s base H d v m J keep pages fileOpen} (a : Free.Action)
    (built : Cleanup.Transformer l H s base) (current : Retained l s base keep pages fileOpen m J)
    (main : (base,976)∈keep) (bank : OrdinalBank d v m) (obj : word d.args 7=base+80) :
    a.GuardRoom v m ∧ Free.Transformer.Fields (destructorPlan l s base d H) a v m ∧ ¬a.Skip v m := by
  obtain ⟨room,taken,value,read,length⟩ := actionGuard built current.heap main current.words (bank.object.trans obj) a
  have actual : actionArgument a s.external base=(destructorPlan l s base d H).value a := by cases a <;> rfl
  have noSkip : ¬(destructorPlan l s base d H).omit a := by
    cases a with
    | classifier => exact built.distinct 9 (by decide) 0 (by decide) built.classifier
    | fd => exact (by decide : (3 : BitVec 32)≠0xffffffff)
    | mapping =>
      intro bad
      change modelBase s.external base=0xffffffffffffffff at bad
      have aligned := built.mapping.1
      rw [bad] at aligned
      exact (by decide : (0xffffffffffffffff : BitVec 64).toNat % 4096 ≠ 0) aligned
  exact ⟨room,⟨value.trans actual,⟨fun h => (taken h).elim,fun h => (noSkip h).elim⟩,fun _ _ => length⟩,taken⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
