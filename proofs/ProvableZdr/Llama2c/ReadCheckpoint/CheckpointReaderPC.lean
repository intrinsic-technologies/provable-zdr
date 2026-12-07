import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterFree
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete Img

private def nonAllocating (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun k =>
    let pc := e.place.base + BitVec.ofNat 64 k
    pc != 0x40639d && pc != 0x406040

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem nonAllocatingImage : entries.all
    (fun e => e.fn.name == "malloc" || e.fn.name == "calloc" || nonAllocating e) = true := by decide +kernel

/-- Any physical user prefix inside another linked function excludes an
    allocating receipt, including instructions inside the FILE free. -/
theorem checkpointReaderPC {l ds t} (rel : ThreadRel instrs 0 t (atPrefix l ds))
    (malloc : t.fn ≠ "malloc") (calloc : t.fn ≠ "calloc") {pc}
    (at_ : AtPC l (atPrefix l ds) pc) : pc ≠ 0x40639d ∧ pc ≠ 0x406040 := by
  obtain ⟨e,found,rip⟩ := rel.boundary.rip
  obtain ⟨member,name⟩ := Image.ofList_entry_eq_some found
  have safe := List.all_eq_true.mp nonAllocatingImage _ member
  simp only [Bool.or_eq_true,beq_iff_eq,name] at safe
  rcases safe with (yes | yes) | ok
  · exact (malloc yes).elim
  · exact (calloc yes).elim
  · have one := List.all_eq_true.mp ok _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ (e.fn.code.firsts.get t.label + t.index)))
    simp only [Bool.and_eq_true,bne_iff_ne] at one
    rw [←at_.rip]; change (atPrefix l ds).RIP ≠ _ ∧ (atPrefix l ds).RIP ≠ _; rw [rip]
    exact one

/-- At a physical user prefix, the sole task owns the lifted position.
    Agreement excludes a kernel position for that task. -/
theorem checkpointReaderThread {l ds pc} {x : State image}
    (same : atPrefix l ds = x.machine) (at_ : AtPC l (atPrefix l ds) pc)
    (ag : Agrees instrs.lifting x) (only : OnlyTask x.machine l.tid)
    (live : Lifted x.positions) :
    ∃ t, Running x l.tid t ∧ ThreadRel instrs 0 t (atPrefix l ds) := by
  rw [same] at at_ ⊢
  obtain ⟨tid,pos,found⟩ := live
  obtain ⟨_,_,space⟩ := (ag.machine ⟨tid,pos,found⟩).1
  obtain ⟨task,hit,_⟩ := space tid pos found
  obtain rfl := only tid task hit
  cases pos with
  | user t =>
    have run : Running x _ t := ⟨at_.current,found,at_.user⟩
    exact ⟨t,run,Mallocng.ScratchDepth.Interior.running_relation ag run⟩
  | kernel r =>
    obtain ⟨other,h,none,_⟩ := ag.tasks _ _ found
    obtain ⟨u,hu,phase⟩ := at_.user
    have eq := Option.some.inj (h.symm.trans hu)
    subst other
    simp [userContext?,phase,at_.current] at none

end ProvableZdr.Llama2c.ReadCheckpoint
