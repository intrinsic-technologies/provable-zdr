import P256.Proofs.PublicPoint.Normalize.Finish.Selected
import P256.Proofs.PublicPoint.Normalize.Finish.SelectSetup
import P256.Proofs.PublicPoint.Normalize.OutputSelect

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize.Finish

open P256.Spec.Program P256.Spec.Program.Routines P256.Spec.Operations Standards.SECG.ECC Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame Field

def firstSite : OutputSelect.Site :=
  ⟨0xeac1,0x58ba,by decide,by decide +kernel,by decide,
    912,by decide,by decide,1680,by decide,by decide,0,by decide⟩

def secondSite : OutputSelect.Site :=
  ⟨0xeadc,0x589f,by decide,by decide +kernel,by decide,
    880,by decide,by decide,1648,by decide,by decide,32,by decide⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem select_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {point : Projective} (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : Prepared s t boundary point) {atStep : Nat → RamState → Prop}
    (first : ∀ a, Advances boundary 3 t a → a.RIP = 0x10eac1 → atStep 3 a)
    (second : ∀ elapsed b c, Advances boundary elapsed t b → atStep elapsed b → b.RIP = 0x10eac6 →
      Advances boundary 4 b c → c.RIP = 0x10eadc → atStep (elapsed+4) c)
    (choose : ∀ (lastSite : Bool) (elapsed : Nat) (a : RamState) (x y : Nat) (flag : Bool),
      let site := if lastSite then secondSite else firstSite
      Advances boundary elapsed t a → atStep elapsed a →
      a.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset →
      stackPtr a = stackPtr s-1944 →
      OutputSelect.CalleeContinuation s a boundary site x y flag (fun n u => atStep (elapsed+n) u)) :
    ∃ fuel u, Advances boundary fuel t u ∧ Selected s u boundary point ∧ atStep fuel u := by
  obtain ⟨a,runA,readyA,_,eA,_⟩ := select_first_setup_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore selectFirstRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xeab9 selectFirstBytes
      (by decide) (by decide +kernel)) state.rip
  have frameA := state.toFrameState.after_registers readyA eA.agrees
    (by simp [selectFirstEffect,Effect.components,Component.Covers])
    (by simp [selectFirstEffect,Effect.components])
  have memA : a.external = t.external := eA.agrees.external
    (by simp [selectFirstEffect,Effect.components,Component.Covers])
  have inputA : a.regValue .rsi = stackPtr s-912 := by
    have h : a.regValue .rsi = t.regValue .rax := eA.writes.2.1
    rw [h,state.rax]
    simp only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have rightA : a.regValue .rdx = stackPtr s-1680 := by
    have h : a.regValue .rdx = t.regValue .rdx :=
      eA.agrees.read (n := 64) (r := 2) (by simp [selectFirstEffect,Effect.components])
    rw [h,state.rdx]
    simp only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have outputA : a.regValue .rdi = s.regValue .rdi := eA.writes.1.trans state.output
  have xA : MontgomeryAt a (stackPtr s-1680)
      (point.x * Curve.inverse domain.p point.z % domain.p) := by
    have h := state.x.of_bytes_eq (t := a) (fun _ _ => congrArg (fun m => m[_]?) memA)
    simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using h
  have zeroA : MontgomeryAt a (stackPtr s-912) 0 := by
    have h := state.zeroX.of_bytes_eq (t := a) (fun _ _ => congrArg (fun m => m[_]?) memA)
    simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using h
  have choiceA : (a.regValue .rcx).setWidth 8 = if decide (point.z ≠ 0) then 1 else 0 := by
    have h := select_flag state.choice eA.writes.2.2
    by_cases hz : point.z=0 <;> simpa [hz] using h
  obtain ⟨m,b,runB,markB,frameB,ripB,xB,savedB,stackB,_⟩ := OutputSelect.select_call_tracked pre frameA firstSite
    eA.rip inputA rightA (by simpa only [firstSite,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using outputA)
    zeroA xA choiceA (choose false 3 a _ _ _ runA (first a runA eA.rip) eA.rip frameA.rsp)
  obtain ⟨c,runC,readyC,_,eC,_⟩ := select_second_setup_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore selectSecondRows).checked b
    (readyToStep frameB.machine frameB.bindingsSupported)
    (programText_slice (programLoaded_codeIn frameB.loaded) 0xeac6 selectSecondBytes
      (by decide) (by decide +kernel)) ripB
  have frameC := frameB.after_registers readyC eC.agrees
    (by simp [selectSecondEffect,Effect.components,Component.Covers])
    (by simp [selectSecondEffect,Effect.components])
  have memC : c.external = b.external := eC.agrees.external
    (by simp [selectSecondEffect,Effect.components,Component.Covers])
  have outB : b.regValue .rbx = s.regValue .rdi :=
    (savedB .rbx (by simp)).trans
      ((eA.agrees.read (n := 64) (r := 3) (by simp [selectFirstEffect,Effect.components])).trans state.output)
  have choiceB : (b.regValue .rbp).setWidth 8 = if point.z=0 then 0 else 1 :=
    (congrArg (BitVec.setWidth 8) (savedB .rbp (by simp))).trans
      ((eA.agrees.read (n := 8) (r := 5) (by simp [selectFirstEffect,Effect.components])).trans state.choice)
  have inputC : c.regValue .rsi = stackPtr s-880 := by
    have h : c.regValue .rsi = stackPtr b+1064 := eC.writes.1
    rw [h,frameB.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have rightC : c.regValue .rdx = stackPtr s-1648 := by
    have h : c.regValue .rdx = stackPtr b+296 := eC.writes.2.1
    rw [h,frameB.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have outputC : c.regValue .rdi = s.regValue .rdi+32 := by
    have h : c.regValue .rdi = b.regValue .rbx+32 := eC.writes.2.2.1
    rw [h,outB]
  have yT : MontgomeryAt t (stackPtr s-1648)
      (point.y * Curve.inverse domain.p point.z % domain.p) := by
    simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using state.y
  have zeroT : MontgomeryAt t (stackPtr s-880) 0 := by
    simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using state.zeroY
  have yC := yT.of_bytes_eq (t := c) (fun i hi => by
    rw [memC,stackB 1648 32 (by decide) (by decide) i hi,memA]
    rfl)
  have zeroC := zeroT.of_bytes_eq (t := c) (fun i hi => by
    rw [memC,stackB 880 32 (by decide) (by decide) i hi,memA]
    rfl)
  have choiceC : (c.regValue .rcx).setWidth 8 = if decide (point.z ≠ 0) then 1 else 0 := by
    have h := select_flag choiceB eC.writes.2.2.2
    by_cases hz : point.z=0 <;> simpa [hz] using h
  obtain ⟨l,u,runU,markU,frameU,ripU,yU,savedU,stackU,outputU⟩ := OutputSelect.select_call_tracked pre frameC secondSite
    eC.rip inputC rightC outputC zeroC yC choiceC
    (choose true (3+m+4) c _ _ _ ((runA.trans runB).trans runC)
      (second (3+m) b c (runA.trans runB) markB ripB runC eC.rip) eC.rip frameC.rsp)
  have xU : MontgomeryAt u (s.regValue .rdi)
      (if point.z=0 then 0 else point.x * Curve.inverse domain.p point.z % domain.p) := by
    have h : MontgomeryAt b (s.regValue .rdi)
        (if point.z=0 then 0 else point.x * Curve.inverse domain.p point.z % domain.p) := by
      by_cases hz : point.z=0 <;> simpa [hz,firstSite] using xB
    apply h.of_bytes_eq
    intro i hi
    rw [outputU i (by omega) (.inl hi),memC]
  have yU' : MontgomeryAt u (s.regValue .rdi+32)
      (if point.z=0 then 0 else point.y * Curve.inverse domain.p point.z % domain.p) := by
    by_cases hz : point.z=0 <;> simpa [hz,secondSite] using yU
  refine ⟨3+m+4+l,u,((runA.trans runB).trans runC).trans runU,?_,markU⟩
  refine ⟨frameU,?_,ripU,?_,xU,yU',?_,?_⟩
  · obtain ⟨fuel,run⟩ := state.execution
    exact ⟨fuel+3+m+4+l,(((run.trans runA).trans runB).trans runC).trans runU⟩
  · exact (savedU .rbx (by simp)).trans
      ((eC.agrees.read (n := 64) (r := 3) (by simp [selectSecondEffect,Effect.components])).trans outB)
  · have tagT : t.external[stackPtr s-1616]? = some 0 := by
      simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using state.tag
    have h := stackU 1616 1 (by decide) (by decide) 0 (by decide)
    simp only [BitVec.add_zero] at h
    rw [memC] at h
    have hB := stackB 1616 1 (by decide) (by decide) 0 (by decide)
    simp only [BitVec.add_zero] at hB
    rw [hB,memA] at h
    have ht : u.external[stackPtr s-1616]? = some 0 := h.trans tagT
    simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ht
  · exact (congrArg (BitVec.setWidth 8) (savedU .rbp (by simp))).trans
      ((eC.agrees.read (n := 8) (r := 5) (by simp [selectSecondEffect,Effect.components])).trans choiceB)

theorem select [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {point : Projective} (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : Prepared s t boundary point) : ∃ u, Selected s u boundary point := by
  obtain ⟨_,u,_,result,_⟩ := select_tracked (atStep := fun _ _ => True) pre state
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) (by
      intro lastSite elapsed a x y flag
      dsimp only
      intro _ _ _ _ c _ _ _ _ _ _ valid left right choice
      obtain ⟨u,result,value⟩ := Projective.Multiply.Machine.Lookup.Select.field_select_low8_correct valid left right choice
      obtain ⟨count,steps⟩ := result.execution
      exact ⟨count,u,steps,result,value,trivial⟩)
  exact ⟨u,result⟩

end P256.Proofs.PublicPoint.Normalize.Finish
