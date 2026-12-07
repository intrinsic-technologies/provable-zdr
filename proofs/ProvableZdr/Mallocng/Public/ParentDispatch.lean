import ProvableZdr.Mallocng.Public.ColdEntry
import ProvableZdr.Mallocng.Public.Reuse

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call ExecWithin StepsLe word)
open AllocSlot hiding blk

/-- The exhausted and empty parent rings enter the real metadata call site in their own frame. -/
def ParentNeedsMeta (E : HeapEnv) (d : Call) (H : HeapState) (sc : Nat) : Prop :=
  ∃ old, NeedsGroup H sc old ∧ ∀ s : Frames, ∃ u,
    StepsLe image 120 (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem s)
      (AllocSlot.blk 131 Fn.alloc_slot.b131 u (freshMem d old) s) ∧
    (freshHeap H old).rings sc=[] ∧ DequeuedRegs d sc u ∧ HeapInv E (freshMem d old) (freshHeap H old) ∧
      ProvableZdr.Llama2c.AllInjective (freshMem d old) ∧ SavedWords d (freshMem d old)

/-- A reusable parent returns before any new metadata call. Its class is outside the two tokenizer classes. -/
structure ParentReused (E : HeapEnv) (d : Call) (H : HeapState) (sc n : Nat) (o : Output) (J : HeapState) : Prop where
  run : ExecWithin image 4528 (AllocSlot.blk 0 Fn.alloc_slot.b0 d.args d.mem []) o
  returns : d.Returns o
  df : o.values[22]=d.args[22]
  inv : HeapInv E o.store J
  pages : J.dataPages=H.dataPages
  vacancies : Budget.vacancies J=Budget.vacancies H
  regions : J.regions=H.regions
  allocs : J.allocs=H.allocs
  base : J.dataBase=H.dataBase
  state : RingState sc H J
  edits : HeapStores H (saved d) o.store
  chosen : ChosenSlot J sc n o.values

theorem parent_dispatch {c : HeapCall} {d H cls n} (wf : HeapInv c.E d.mem H) (inj : ProvableZdr.Llama2c.AllInjective d.mem)
    (large : 1<cls) (bound : cls<48) (small : n<mmapThreshold) (classOf : ChosenClass n cls)
    (arg : word d.args 7=BitVec.ofNat 64 cls) (stack : SlotStack d H) (ret : d.Returnable)
    (code : c.E.code=image.code) :
    ParentNeedsMeta c.E d H cls ∨ ∃ o J, ParentReused c.E d H cls n o J := by
  let current := {c with H:=H}
  rcases slot_dispatch (c:=current) bound wf inj arg stack ret code with ⟨old,needs⟩|⟨o,run,back,flag,used⟩
  · exact .inl ⟨old,needs,fun s => newGroup_entry d s cls bound wf inj needs arg code stack⟩
  · obtain ⟨J,inv,pages,_,regions,users,base,state,vacancy,stores,chosen⟩ :=
      taken_of_reused wf.1 classOf small used
    exact .inr ⟨o,J,run,back,flag,inv,pages,vacancy large,regions,users,base,state,stores,chosen⟩

end ProvableZdr.Mallocng.Malloc.Public
