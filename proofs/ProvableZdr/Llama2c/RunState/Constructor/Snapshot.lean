import ProvableZdr.Llama2c.RunState.Constructor.Inputs

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Call Regs word AllInjective KeptBytes)

set_option maxRecDepth 12000

theorem object_slots {c v m ptr} (obj : word v 3=word c.args 7)
    (facts : CellFacts c ptr (atLabel 17).cells m) :
    ∀ f : Field, f≠.valueCache → memLoad m (word v 3+BitVec.ofNat 64 f.offset) 64=ptr f := by
  rw [obj]
  intro f earlier
  have indexed : (atLabel 17).cells (.object f)=some (.pointer f) := by
    cases f <;> first | rfl | exact (earlier rfl).elim
  exact facts _ _ indexed

/-- The last store does not disturb the seven local copies tested by the ELF. -/
theorem snapshot {c v m ptr} (geo : Geometry c) (sp : word v 4=c.rsp-120) (obj : word v 3=word c.args 7)
    (wr : WritableCells c m) (rd : ReadableCells c m) (inj : AllInjective m)
    (regs : RegisterFacts c ptr (atLabel 17) v) (cells : CellFacts c ptr (atLabel 17).cells m) :
    Guard.Snapshot ptr v m := by
  let last : Cell × Source := (.object .valueCache,.reg .rax)
  have stored : store c v m last=Guard.finalStore v m := by
    rw [Guard.finalStore,obj];rfl
  have endCells := store_correct geo regs cells wr inj last
  rw [stored] at endCells
  have prev (i : Fin 8) (f : Field) (h : (atLabel 17).cells (.localWord i)=some (.pointer f)) :
      memLoad m (word v 4+BitVec.ofNat 64 (8*i.val)) 64=ptr f := by
    rw [sp]; exact cells _ _ h
  have after_ (i : Fin 8) (f : Field) (h : (atLabel 17).cells (.localWord i)=some (.pointer f)) :
      memLoad (Guard.finalStore v m) (word v 4+BitVec.ofNat 64 (8*i.val)) 64=ptr f := by
    rw [sp]; exact endCells (.localWord i) (.pointer f) h
  have readable (i : Fin 8) : Readable m (word v 4+BitVec.ofNat 64 (8*i.val)) 8 := sp ▸ rd (.localWord i)
  refine ⟨obj ▸ wr (.object .valueCache),?_,?_,prev 7 .x rfl,prev 6 .xb rfl,prev 5 .xb2 rfl,
    after_ 4 .hb rfl,regs .r15 (.pointer .hb2) rfl,after_ 3 .q rfl,after_ 2 .k rfl,
    regs .r14 (.pointer .v) rfl,regs .r13 (.pointer .att) rfl,?_,regs .r12 (.pointer .keyCache) rfl,
    regs .rax (.pointer .valueCache) rfl⟩
  · intro n member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact readable 2 | exact readable 3 | exact readable 4 | exact readable 5
                    | exact readable 6 | exact readable 7
  · have rd0 : Readable m (word v 4) 8 := by simpa using readable 0
    exact (KeptBytes.store m (word v 3+120) (word v 0)).readable rd0
  · simpa using after_ 0 .logits rfl

end ProvableZdr.Llama2c.RunState.Constructor
