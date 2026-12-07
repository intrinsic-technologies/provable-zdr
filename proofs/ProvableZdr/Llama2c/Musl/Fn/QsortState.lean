import ProvableZdr.Llama2c.Musl.Fn.QsortResume

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- At each outer-loop boundary the vocabulary, all sixteen record bytes, and
the source-index permutation refer back to the same entry array. -/
structure ArrayState (c : Call) (keys : Nat → List UInt8) (L : Nat)
    (m : KernelData) (src : Nat → Nat) : Prop where
  frame : KeptBytes c.mem m (sortWrites c)
  locals : Locals c m
  vocab : Vocab c m (keys ∘ src) L
  copies : Copies c c.mem m src
  inside : ∀ i < 32000, src i < 32000
  inverse : ∃ inv : Nat → Nat, ∀ i, inv (src i)=i ∧ src (inv i)=i

theorem initialState {c keys L} (s : Stack c) (d : Vocab c c.mem keys L) :
    ArrayState c keys L (loopMem c) id := by
  have frame := initialFrame c s
  have within (r : Range) (hr : r ∈ [(bottom c,2288)]) : scratchWrite c r := by
    rw [List.mem_singleton] at hr; subst r; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  have moves := rotationCopies (p:=[]) s d s.injective (by simp) (by simp) frame
    (fun r hr => Or.inl (within r hr)) (by simp)
  exact ⟨rotationFrame (p:=[]) s d (by simp) frame (fun r hr => Or.inl (within r hr)),
    initialLocals c s,initialVocab d s,fun i hi b hb => by simpa only [id_eq,sourceOutside (List.not_mem_nil (a:=i))] using moves i hi b hb,
    fun _ hi => hi,⟨id,fun _ => ⟨rfl,rfl⟩⟩⟩

theorem ArrayState.afterRotation {c keys L m out src p} (st : ArrayState c keys L m src)
    (stk : Stack c) (unique : p.Nodup) (valid : ∀ i ∈ p, i<32000)
    (whole : KeptBytes m out (sortWrites c)) (changed : KeptBytes m out (loopWrites c))
    (moves : Copies c m out (sourceIndex p)) (vocab : Vocab c out ((keys ∘ src) ∘ sourceIndex p) L) :
    ArrayState c keys L out (src ∘ sourceIndex p) := by
  have cap : ∀ r ∈ sortWrites c, r.1.toNat+r.2 ≤ Memory.userLimit := by
    intro r hr; simp only [sortWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact stk.write.1
    · exact st.vocab.read.1
  have bound : ∀ i < 32000, sourceIndex p i < 32000 := fun _ => sourceBound valid
  obtain ⟨inv,inverse⟩ := st.inverse
  have inv' (i : Nat) :
      (inverseIndex p ∘ inv) ((src ∘ sourceIndex p) i)=i ∧
      (src ∘ sourceIndex p) ((inverseIndex p ∘ inv) i)=i := by
    simp only [Function.comp_apply,(inverse _).1,(rotationInverses unique _).2]
    exact ⟨(rotationInverses unique _).1,(inverse _).2⟩
  exact ⟨st.frame.absorb whole (fun r hr => ⟨r,hr,Nat.le_refl _,Nat.le_refl _,cap r hr⟩),
    st.locals.keep stk st.vocab (AllInjective.of_space st.frame.space stk.injective) changed,vocab,
    st.copies.trans moves bound,fun i hi => st.inside _ (bound i hi),⟨inverseIndex p ∘ inv,inv'⟩⟩

/-- Execute either build-loop sift and carry its cumulative permutation, exact
comparison descent, and reloaded caller inputs to the checked continuation. -/
theorem siftState {c keys L m src u earlier mask v} (pair : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (st : ArrayState c keys L m src) (sh : Shape u earlier mask)
    (bound : u.endIdx ≤ 32000) (live : Live (header c) u mask v) (df : v[22].get 1=0) :
    ∃ w last p out z,
      StepsLe image (26395+462*L) (siftSite pair v m s) (afterSiftSite pair w out s) ∧
      ArrayState c keys L out (src ∘ sourceIndex p) ∧ Path u last p ∧
      Sift.Descent (siftChild (header c) u (keys ∘ src) z (siftMem (header c) u m pair)).table u last ∧
      BuildRegs (header c) mask w ∧ Spills (header c) u out ∧
      word w 12=word v 12 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  obtain ⟨z,o,last,p,steps,args,ret,dir,tree,walk,changed,rot⟩ :=
    runSift pair s stk st.frame st.locals.fixed st.vocab st.locals.sizes sh bound live df
  obtain ⟨whole,moves,vocab⟩ := siftEffects stk st.frame st.vocab bound tree args changed rot
  have ranges := siftLoopFrame stk st.vocab bound tree args changed
  have valid : ∀ j ∈ p, j<32000 := by
    intro j hj; have := (tree.bounds.2.1 j hj).2; have := u.root_inside; omega
  obtain ⟨regs,r12,ctrl⟩ := siftReturnRegs live args ret
  exact ⟨o.values,last,p,o.store,z,steps,st.afterRotation stk tree.bounds.1 valid whole ranges moves vocab,tree,
    walk,regs,afterSiftSpills stk st.frame st.vocab bound tree args changed,r12,dir,ctrl⟩

end ProvableZdr.Llama2c.Qsort
