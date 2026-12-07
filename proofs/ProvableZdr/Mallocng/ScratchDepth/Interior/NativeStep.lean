import ProvableZdr.Mallocng.ScratchDepth.Interior.TerminalStep
import ProvableZdr.Mallocng.ScratchDepth.Interior.WithinBlock

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {layout : AllocatorLayout G}

/-- One accepted native user instruction before the outer RET preserves the
    entry-anchored depth across live-RSP, `DeadRspNeutral`, and
    `EpilogueFpBlock` modes (using caller-supplied `fpOk : EpilogueFpAt` at
    instruction 0 of any frame-pointer epilogue). -/
theorem nativeNextWithFp {entry outer t t' s s' root input}
    (known : Permits layout t') (code : img.code = ProvableZdr.Llama2c.Img.code)
    (active : Active layout entry outer t s) (callers : Callers layout.member outer t.stack)
    (fpOk : EpilogueFpAt layout entry outer t s)
    (rel : ThreadRel G root t s) (after : ThreadAt G root t' s')
    (inside : ∀ out, ¬ ReturnThread img outer out t)
    (next : t.step img = .next t') (go : Engine.step Machine.Profile.platform s (.run input) = .next s' []) :
    Active layout entry outer t' s' ∧ Callers layout.member outer t'.stack := by
  obtain ⟨fn,label,index,⟨v,body,k⟩,stack⟩ := t
  obtain ⟨⟨e,found,_,is,blockCode,loc,bodyEq,counts,lock,pc,atRegs,bytes,inCode,_⟩,store,ready,codeIn⟩ := rel
  dsimp only at *
  have func := Image.func_of_entry found
  have start : InstrStart engineMachine img.code blockCode is.map is.address is.code v k s :=
    ⟨pc,atRegs,store,ready,codeIn,bytes,inCode⟩
  cases lock with
  | @cons _ _ map addr enc ops tail native _ _ =>
    simp only [InstrsOn.block] at bodyEq
    rw [bodyEq] at active fpOk next inside
    have len := congrArg List.length counts
    simp only [List.length_drop,InstrsOn.counts,List.length_cons] at len
    have positive := List.length_pos_iff.mpr tail.counts_ne_nil
    have more : index+1 < (e.func.counts label).length := by omega
    have count : (e.func.counts label)[index] = ops.length := by
      have head := congrArg List.head? counts
      simp only [List.head?_drop,InstrsOn.counts,List.head?_cons] at head
      rw [List.getElem?_eq_getElem (by omega)] at head
      exact Option.some.inj head
    rw [Thread.step_inside (t := ⟨fn,label,index,⟨v,ops.append tail.block,k⟩,stack⟩) func more] at next
    simp only [Cursor.advance] at next
    rw [count,Block.advance_append] at next
    cases ran : ops.eval (dialect img.code) v k with
    | none => rw [ran] at next; contradiction
    | some pair =>
      obtain ⟨w,u⟩ := pair
      rw [ran] at next
      cases next
      exact ⟨active.advanceWithFp fpOk found loc native start ran go,callers⟩
  | @last _ map addr enc count tail native _ user =>
    simp only [InstrsOn.block] at bodyEq
    rw [bodyEq] at active next inside
    have len := congrArg List.length counts
    simp only [List.length_drop,InstrsOn.counts,List.length_cons,List.length_nil] at len
    have last : ¬index+1 < (e.func.counts label).length := by omega
    rw [Thread.step_last (t := ⟨fn,label,index,⟨v,tail,k⟩,stack⟩) func last] at next
    obtain ⟨base,ds,member,frames,floor,_,reachBody,fReach,mode⟩ := active.atResidual found loc
    dsimp only at member frames reachBody fReach mode
    cases mode with
    | live tab term dj short dep =>
      cases tab with
      | last d =>
        have geometry : ExitGeometry layout.depthAt layout.member fn img.code s.external (rsp s) d
            (tail.eval (dialect img.code) v k) := by
          rw [←store]
          exact term.actual k atRegs
        exact terminalNext (fn := fn) (label := label) (map := map) (addr := addr) (enc := enc) (count := count)
          known code found member frames callers fReach reachBody dj floor dep
          (short d (by simp)) native start geometry
          (fun out ret same => inside out ⟨_,func,last,same,ret⟩) next after go
    | neutral _ neut _ dep =>
      exact neutralTerminalNext (fn := fn) (label := label)
        known member frames callers fReach reachBody floor neut dep start next go
    | epilogue _ same _ block _ =>
      cases same
      cases block
  | @kernel _ map addr enc count tail target checked _ =>
    simp only [InstrsOn.block] at bodyEq
    rw [bodyEq] at next
    have len := congrArg List.length counts
    simp only [List.length_drop,InstrsOn.counts,List.length_cons,List.length_nil] at len
    have last : ¬index+1 < (e.func.counts label).length := by omega
    rw [Thread.step_last (t := ⟨fn,label,index,⟨v,tail,k⟩,stack⟩) func last] at next
    exact False.elim ((Target.kernelEnd_transfer (img := img) checked img.code fn label stack v k).1 _ next)

/-- Backwards-compatible wrapper for closures with no frame-pointer epilogues. -/
theorem nativeNext {entry outer t t' s s' root input}
    (known : Permits layout t') (code : img.code = ProvableZdr.Llama2c.Img.code)
    (active : Active layout entry outer t s) (callers : Callers layout.member outer t.stack)
    (rel : ThreadRel G root t s) (after : ThreadAt G root t' s')
    (inside : ∀ out, ¬ ReturnThread img outer out t)
    (next : t.step img = .next t') (go : Engine.step Machine.Profile.platform s (.run input) = .next s' [])
    (noEp : ∀ f b fpOff fpDelta, ¬ layout.isEpilogue f b fpOff fpDelta := by intro _ _ _ _ h; exact h) :
    Active layout entry outer t' s' ∧ Callers layout.member outer t'.stack :=
  nativeNextWithFp known code active callers (EpilogueFpAt.vacuous noEp) rel after inside next go

end ProvableZdr.Mallocng.ScratchDepth.Interior
