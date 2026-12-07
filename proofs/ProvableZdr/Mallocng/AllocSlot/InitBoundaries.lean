import ProvableZdr.Mallocng.AllocSlot.InitFields

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range)

/-- Every initialization write is in the usage counter, the fresh meta or the
nine bytes of the group header. This applies to both backing paths. -/
theorem initWrites_sites {m g} (a : InitArea m g) {w : Range} (write : w∈initWrites g) :
    w=(usageAddr g.sc,8) ∨ Within w (g.addr,40) ∨ Within w (g.group,9) := by
  have ml := a.metaR.1
  have gl := a.groupR.1
  have mo (off width : Nat) (ok : off+width≤40) :
      Within (g.addr+BitVec.ofNat 64 off,width) (g.addr,40) := by
    have n : (g.addr+BitVec.ofNat 64 off).toNat=g.addr.toNat+off := toNat_add_small (by unfold Memory.userLimit at ml; omega)
    exact ⟨by dsimp only; omega,by dsimp only; omega⟩
  have gt : (g.group+8).toNat=g.group.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at gl; omega)
  simp only [initWrites,List.mem_cons,List.not_mem_nil,or_false] at write
  rcases write with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl (mo 16 8 (by decide)))
  · exact .inr (.inl (mo 24 4 (by decide)))
  · exact .inr (.inl (mo 28 4 (by decide)))
  · exact .inr (.inr ⟨by dsimp only; omega,by dsimp only; omega⟩)
  · exact .inr (.inr ⟨by dsimp only; omega,by dsimp only; omega⟩)
  · exact .inr (.inl (mo 32 2 (by decide)))
  · exact .inr (.inl (mo 24 4 (by decide)))

/-- The common stores install both header fields and preserve all slot
boundary bytes, including the trailing boundary of the last slot. -/
theorem groupInit_groupFields {m g} (a : InitArea m g) (reads : InitReads m g) (inj : AllInjective m)
    (extent : g.group.toNat+(16+g.stride*(g.lastIdx+1))≤Memory.userLimit)
    (usageLow : (usageAddr g.sc).toNat+8≤Memory.userLimit)
    (usage : NumDisjoint g.extent (usageAddr g.sc,8)) (metaApart : NumDisjoint g.extent (g.addr,40))
    (boundaries : ∀ i, i ≤ g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩) :
    ∀ f ∈ HeapState.groupFieldsOf {g with avail:=g.avail-1}, f.Holds (groupInitOutput m g) := by
  have kept := groupInit_kept m g
  have result := a.kept kept
  intro f hf
  change f∈HeapState.groupFieldsOf g at hf
  simp only [HeapState.groupFieldsOf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hf
  rcases hf with (rfl|rfl)|⟨i,idx,rfl⟩
  · have rd : Readable (groupInitOutput m g) g.group 8 := result.groupR.sub (Nat.le_refl _) (by omega)
    exact ⟨rd,reads.back.trans (BitVec.setWidth_eq _).symm⟩
  · refine ⟨(result.groupRW 8 1 (by decide)).1,?_⟩
    simpa using reads.active
  · have le : i ≤ g.lastIdx+1 := by omega
    have size := Nat.mul_le_mul_left g.stride le
    have gl : g.storage.toNat=g.group.toNat+16 := toNat_add_small (c:=16) (by unfold Memory.userLimit at extent; omega)
    have start : (g.slotStart i).toNat=g.group.toNat+16+g.stride*i := by
      rw [Meta.slotStart,toNat_add_small (by rw [gl]; unfold Memory.userLimit at extent; omega),gl]
    have off : (g.slotStart i-4).toNat=(g.slotStart i).toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4≤(g.slotStart i).toNat)
    have win : Within (g.slotStart i-4,1) g.extent :=
      ⟨by dsimp only [Meta.extent]; omega,by dsimp only [Meta.extent]; omega⟩
    apply (boundaries i le).of_kept inj kept
    intro w hw
    change w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint (g.slotStart i-4,1) w
    rcases initWrites_sites a hw with rfl|wk|wk
    · exact ⟨usageLow,NumDisjoint.within win ⟨Nat.le_refl _,Nat.le_refl _⟩ usage⟩
    · exact ⟨Nat.le_trans wk.2 a.metaR.1,NumDisjoint.within win wk metaApart⟩
    · have sep : NumDisjoint (g.slotStart i-4,1) (g.group,9) := .inr (by dsimp only; omega)
      exact ⟨Nat.le_trans wk.2 a.groupR.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ wk sep⟩

end ProvableZdr.Mallocng.AllocSlot
