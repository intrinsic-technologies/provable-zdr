import ProvableZdr.Gate.CryptoBridge.AesGcm.BlockCursor

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Discharge the lifted return transfer on the post-instruction CPU. The
outermost return matches the selected caller's saved RIP and RSP. A nested
return resumes the continuation whose guard accepted that exact output tag. -/
theorem BlockCursor.afterReturn {origin state : lifted.State} {b : ReturnBoundary}
    {out result : Output Value Ram Reg.count} {r : RamState} {k : KernelState} {map : RegMap}
    (run : program.Exec (dialect Extracted.programImage) origin out) (finish : OutputBoundary b out)
    (path : (program.sem (dialect Extracted.programImage)).Reaches origin state)
    (frames : ∀ f ∈ state.stack, lifted.FrameOk f)
    (returned : program.runBlock (dialect Extracted.programImage) state.location = .returned result)
    (tag : result.tag = some ⟨64,r.RIP⟩)
    (values : ∀ i (hi : i < Reg.count), retLive.testBit i = true → result.values[i] = (Reg.ofIndex i).read r)
    (flags : SameFlags (mappedFlag map) r k) (mask : maskLe retLive map.mask = true)
    (ext : ExtendsStore result.store r.external) :
    (r.RIP = b.rip ∧ r.regValue .rsp = b.rsp) ∨ Nonempty (BlockCursor origin r k) := by
  have suffixRun := exec_suffix path run
  cases stack : state.stack with
  | nil =>
    have done : program.step (dialect Extracted.programImage) state = .done result := by
      simp only [Program.step, returned, stack, Transfer.next]
    obtain rfl := suffixRun.deterministic (.done done)
    have equalTag := Option.some.inj (tag.symm.trans finish.1)
    have sp := (values 4 (by decide) (by decide +kernel)).symm.trans finish.2
    exact .inl ⟨Value.eq_bits equalTag, Value.eq_bits sp⟩
  | cons f rest =>
    have good := frames f (stack ▸ List.mem_cons_self)
    have accepted : f.Accepts (dialect Extracted.programImage) result.tag = true := by
      apply Classical.byContradiction
      intro bad
      have stuck : program.step (dialect Extracted.programImage) state = .stuck := by
        simp only [Program.step,returned,stack,Transfer.next]
        exact ite_eq_right bad
      cases suffixRun with
      | next h _ => cases stuck.symm.trans h
      | done h => cases stuck.symm.trans h
    have edge : program.step (dialect Extracted.programImage) state = .next ⟨f.resume result,rest⟩ := by
      simp only [Program.step,returned,stack,Transfer.next]
      exact ite_eq_left accepted
    have ip : r.RIP = address f.target := by
      simp only [StackFrame.Accepts, good.2.1, tag, dialect, decide_eq_true_eq] at accepted
      exact (Value.eq_bits accepted).symm
    apply Or.inr
    apply BlockCursor.atBlock run (path.trans (.single edge)) _ ip _ _ ext
    · intro fr member
      exact frames fr (stack ▸ List.mem_cons_of_mem _ member)
    · intro i j hit
      obtain ⟨rfl,hi,used⟩ := mem_entryMap hit
      refine ⟨hi,?_⟩
      show ((result.values ++ f.kept).cast f.arity)[j] = _
      rw [Vector.getElem_cast, Vector.getElem_append_left hi]
      exact values j hi (good.2.2 j hi used)
    · rintro flag ⟨i,j,hit,eq⟩
      obtain ⟨_,hi,used⟩ := mem_entryMap hit
      obtain ⟨ix, old⟩ := RegMap.testBit_mask (maskLe_spec mask i (good.2.2 i hi used))
      exact flags flag ⟨i,ix,old,eq⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
