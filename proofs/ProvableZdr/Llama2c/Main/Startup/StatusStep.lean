import ProvableZdr.Llama2c.Main.Startup.StatusLookup

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem suffix {M : InstrMachine KernelData} {code bc reach n} {is : InstrsOn KernelData Target Target.sig n}
    (lock : BlockLockstep M code reach bc is) (k : Nat) :
    BlockLockstep M code reach bc (is.drop k).2 := by
  induction lock generalizing k with
  | last last bytes user => cases k <;> exact .last last bytes user
  | kernel target end_ bytes => cases k <;> exact .kernel target end_ bytes
  | cons step bytes tail ih =>
    cases k with
    | zero => exact .cons step bytes tail
    | succ k => exact ih k

/-- Every ordinary run decision in a certified startup function preserves the
    architectural exception summary and TOP, including at an interior instruction. -/
theorem ordinary {base : Nat} {t : Thread KernelData} {s : KernelState}
    (rel : ThreadRel Img.instrs base t s) (fr : Frames t.fn)
    (hstuck : t.step Img.image ≠ .stuck)
    (hkernel : ∀ args m r, t.step Img.image ≠ .kernel args m r) (inputs : StepInputs) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      u.FP87_Status = s.FP87_Status := by
  obtain ⟨⟨e, he, _, is, bc, hfrom, hbody, hcounts, _, hrip, hat, hbytes, hblock, _⟩,
    hstore, hready, hcode⟩ := rel
  have lock := suffix (fr e he t.label bc) t.index
  rw [hfrom] at lock
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  have hf := Image.func_of_entry he
  dsimp only at hbody hcounts lock hat hstore hf
  have start : InstrStart machine Img.code bc is.map is.address is.code scope store s :=
    ⟨hrip, hat, hstore, hready, hcode, hbytes, hblock⟩
  cases lock with
  | @last _ map address bytes left tail last nonempty user =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlen := congrArg List.length hcounts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
    have hlast : ¬ index + 1 < (e.func.counts label).length := by omega
    rw [Thread.step_last (t := ⟨fn, label, index, ⟨scope, tail, store⟩, stack⟩) hf hlast] at hstuck
    change Thread.transfer Img.image fn label stack (tail.eval (dialect Img.image.code) scope store) ≠ .stuck at hstuck
    have tr : tail.eval (dialect Img.image.code) scope store ≠ .stuck := fun bad =>
      hstuck (by rw [bad]; rfl)
    obtain ⟨u, step, _, _, status, _⟩ := last.run scope store s start tr inputs
    exact ⟨u, step, status⟩
  | @kernel _ map address bytes left tail target hk _ =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlen := congrArg List.length hcounts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
    have hlast : ¬ index + 1 < (e.func.counts label).length := by omega
    rw [Thread.step_last (t := ⟨fn, label, index, ⟨scope, tail, store⟩, stack⟩) hf hlast] at hstuck hkernel
    obtain ⟨noNext,noDone⟩ := Target.kernelEnd_transfer (img := Img.image) hk Img.code fn label stack scope store
    cases hout : Thread.transfer Img.image fn label stack (tail.eval (dialect Img.image.code) scope store) with
    | next t' => exact False.elim (noNext t' hout)
    | done o => exact False.elim (noDone o hout)
    | kernel args m r => exact False.elim (hkernel args m r hout)
    | stuck => exact False.elim (hstuck hout)
  | @cons _ m map address bytes ops rest step _ _ =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlen := congrArg List.length hcounts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons] at hlen
    have hpos := List.length_pos_iff.mpr rest.counts_ne_nil
    have hlt : index + 1 < (e.func.counts label).length := by omega
    have hcount : (e.func.counts label)[index] = ops.length := by
      have head := congrArg List.head? hcounts
      simp only [List.head?_drop, InstrsOn.counts, List.head?_cons] at head
      rw [List.getElem?_eq_getElem (by omega)] at head
      exact Option.some.inj head
    rw [Thread.step_inside (t := ⟨fn, label, index, ⟨scope, ops.append rest.block, store⟩, stack⟩) hf hlt] at hstuck
    cases eval : ops.eval (dialect Img.image.code) scope store with
    | none =>
      exfalso
      apply hstuck
      simp [CFG.Cursor.advance, hcount, CFG.Block.advance_append, eval]
    | some result =>
      obtain ⟨regs,mem⟩ := result
      obtain ⟨u, run, _, _, status, _⟩ := step.run rest.code scope store s start regs mem eval inputs
      exact ⟨u, run, status⟩

end ProvableZdr.Llama2c.Main.Startup.Status
