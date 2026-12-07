import ProvableZdr.Llama2c.Main.Cleanup.SamplerAdmission
import ProvableZdr.Llama2c.Free.TransformerPlan

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng Llama2c.RunState

/-- Filtering at the public frees removes precisely the bases visited by the
    linked release sequence, including repeated null arguments. -/
theorem remainingMem (fields : Nat → BitVec 64) (initial : List Range) (i : Nat) (r : Range) :
    r∈Free.remaining fields initial i ↔ r∈initial ∧ ∀ j<i, r.1≠fields j := by
  induction i with
  | zero => simp [Free.remaining]
  | succ i ih =>
    rw [Free.remaining,List.mem_filter,ih,bne_iff_ne]
    constructor
    · rintro ⟨⟨present,earlier⟩,last⟩
      refine ⟨present,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact earlier j lt
      · exact last
    · rintro ⟨present,all⟩
      exact ⟨⟨present,fun j hj => all j (by omega)⟩,all i (by omega)⟩

/-- At ordinal i, discharge free's pointer precondition from the allocation
    history and the constructor identities at this transformer cut. -/
theorem nextOwned {l H s base i} (start : Cleanup.Transformer l H s base) (hi : i<26) :
    let fields := transformerField s.external (base+80)
    fields i=0 ∨ ∃ size, (fields i,size)∈Free.remaining fields H.allocs i := by
  dsimp only
  rcases start.owns i hi with zero|⟨size,live⟩
  · exact .inl zero
  · by_cases zero : transformerField s.external (base+80) i=0
    · exact .inl zero
    · exact .inr ⟨size,(remainingMem ..).mpr ⟨live,fun j hj => start.distinct i hi j hj zero⟩⟩

theorem layout {m : KernelData} {obj : BitVec 64} :
    (∀ i<9, transformerField m obj i=memLoad m (obj+BitVec.ofNat 64 (Free.Owner.transformer.offset i)) 64) ∧
    transformerField m obj 9=memLoad m (obj+128) 64 ∧
    ∀ j<16, transformerField m obj (10+j)=memLoad m (obj+136+BitVec.ofNat 64 (Free.Owner.state.offset j)) 64 := by
  refine ⟨?_,rfl,?_⟩
  · intro i hi
    simp only [transformerField,Free.Owner.offset,ite_eq_left hi]
    split <;> rfl
  · intro j bound
    have h2 : ¬10+j<2 := by omega
    have h9 : ¬10+j<9 := by omega
    have ne : 10+j≠9 := by omega
    rw [transformerField,ite_eq_right h2,ite_eq_right h9,ite_eq_right ne,show 10+j-10=j by omega,
      show BitVec.ofNat 64 (136+8*j)=(136 : BitVec 64)+BitVec.ofNat 64 (8*j) from BitVec.ofNat_add .. ,←BitVec.add_assoc]
    rfl

/-- The physical arguments of free_transformer and its tail include the
    checkpoint mapping, the model fd and a live separate classifier. -/
theorem atEntry {l ds H} (cut : CutState l .freeTransformer ds H) :
    let s := atPrefix l ds
    let base := reg s .rsp+8
    let obj := reg s .rdi
    let fields := transformerField s.external obj
    obj=base+80 ∧ (∀ i<26, fields i=0 ∨ ∃ n, (fields i,n)∈Free.remaining fields H.allocs i) ∧
    fields 9≠fields 0 ∧ memLoad s.external (obj+264) 32=3 ∧
    Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model) ∧
    memLoad s.external (obj+280) 64=BitVec.ofNat 64 Spec.Llama2c.ckptLen ∧
    MappedModel l H s.external (memLoad s.external (obj+272) 64) ∧
    ProvableZdr.Llama2c.Free.ReturnTimers s.external l.tid := by
  dsimp only
  obtain ⟨_,tr⟩ := cut.extra
  obtain ⟨_,_,_,_,obj,sp,_,_⟩ := cut.saved
  change reg (atPrefix l ds) .rsp+8=_ at sp
  have arg : reg (atPrefix l ds) .rdi=(reg (atPrefix l ds) .rsp+8)+80 := by rw [sp]; exact obj
  rw [arg]
  exact ⟨rfl,fun i hi => nextOwned tr hi,tr.distinct 9 (by decide) 0 (by decide) tr.classifier,
    tr.fd,tr.descriptor,tr.length,tr.mapping,.ofState cut.kernel.timers⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
