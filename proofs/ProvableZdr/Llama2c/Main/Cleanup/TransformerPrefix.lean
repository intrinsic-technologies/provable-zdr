import ProvableZdr.Llama2c.Main.Cleanup.TransformerSiteData

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

/-- Filtering an initial prefix and then a shifted suffix gives precisely the
    single ordered release sequence, including null arguments. -/
theorem remainingFrom (f : Nat → BitVec 64) (xs : List Range) (first i : Nat) :
    Free.remaining (fun j => f (first+j)) (Free.remaining f xs first) i=Free.remaining f xs (first+i) := by
  induction i with
  | zero => rfl
  | succ j ih =>
    change (Free.remaining (fun i => f (first+i)) (Free.remaining f xs first) j).filter (·.1 != f (first+j)) =
      (Free.remaining f xs (first+j)).filter (·.1 != f (first+j))
    rw [ih]

/-- Retained bytes at two points with the same original cut give the
    embedded run-state destructor its own callee-relative byte post. -/
theorem bytesFrom {source m k : KernelData} {A B : List Range} (prior : BytesKept source m A)
    (latest : BytesKept source k B) (subset : ∀ r∈B, r∈A) : BytesKept m k B :=
  fun r hr i hi => (latest r hr i hi).trans (prior r (subset r hr) i hi).symm

structure OrdinalAt (l : Launch) (s : KernelState) (base : BitVec 64) (keep : List Range) (pages : Nat)
    (fileOpen : Bool) (outer : Call) (fields : Nat → BitVec 64) (initial : HeapState)
    (i : Nat) (v : Regs) (m : KernelData) (H : HeapState) : Prop where
  retained : Retained l s base keep pages fileOpen m H
  bank : BeforeOrdinal outer i v m
  balance : H.allocs=Free.remaining fields initial.allocs i

/-- The native plan's mandatory CALLs all admit from their actual transformed
    heaps. Its next block keeps the paid heap and register bank at every index. -/
theorem prefixReady {l s base keep pages fileOpen} {k : Free.Owner} {p : Free.Plan}
    (res : Resources l s base) (start : Retained l s base keep pages fileOpen p.outer.mem p.initial)
    (tid : p.tid=l.tid) (env : p.env=heapEnv l) (main : (base,976)∈keep)
    (stack : p.outer.rsp=base-8) (obj : word p.outer.args 7=base+BitVec.ofNat 64 (objectOffset k))
    (fs : word p.outer.args 53=0x418078) (df : p.outer.args[22].get 1=0)
    (field : ∀ i<k.calls, p.fields i=transformerField s.external (base+80) (fieldIndex k i))
    (owns : ∀ i<k.calls, p.fields i=0 ∨ ∃ n, (p.fields i,n)∈Free.remaining p.fields p.initial.allocs i)
    (away : ∀ r∈keep, NumDisjoint r (base-16,8) ∧ NumDisjoint r (base-24,8))
    (scratch : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (992+freeScratch),freeScratch))
    (holds : ∀ i≤k.calls, ∀ v m H rs, p.holds i v m H rs ↔
      OrdinalAt l s base keep pages fileOpen p.outer p.fields p.initial i v m H) : Free.PrefixReady k p := by
  refine ⟨tid ▸ start.current,(holds 0 (Nat.zero_le _) ..).mpr ⟨start,.first (.refl _),rfl⟩,?_⟩
  intro i bound v m H rs actual
  obtain ⟨old,bank,balance⟩ := (holds i (Nat.le_of_lt bound) v m H rs).mp actual
  obtain ⟨room,val,object_,spill,push⟩ := ordinalOperands old.heap main old.words bound bank stack obj
  have ownership := owns i bound
  rw [←balance] at ownership
  have controls : word v 53=0x418078 ∧ v[22].get 1=0 := by
    by_cases z : i=0
    · have at_ := (show v=p.outer.args ∧ _ from by simpa [BeforeOrdinal,z] using bank).1
      rw [at_]; exact ⟨fs,df⟩
    · have later : OrdinalBank p.outer v m := by simpa [BeforeOrdinal,z] using bank
      exact ⟨(congrArg Prod.fst later.footer.controls).trans fs,later.df⟩
  apply nativeSite res old env bound room (val.trans (field i bound).symm) ownership balance bank
    stack object_ spill push controls.1 controls.2 away scratch
  intro o replies J retained next balanced
  apply (holds (i+1) bound o.values o.store J (rs++replies)).mpr
  exact ⟨retained,by simpa [BeforeOrdinal] using next,balanced⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
