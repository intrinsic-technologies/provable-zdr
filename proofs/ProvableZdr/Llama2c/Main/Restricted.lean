import ProvableZdr.Llama2c.Main.ScopedSteps

namespace ProvableZdr.Llama2c.Main.Restricted
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Keep the real addresses and write guard. Only the named functions can be entered. -/
noncomputable def image (names : List Sym) : Image KernelData :=
  {Img.image with entry := fun f => if f∈names then Img.image.entry f else none}

private def Extends (a b : Thread.Outcome KernelData) : Prop := a=.stuck ∨ a=b

private theorem kept {names f} (hf : f∈names) : (image names).func f=Img.image.func f := by
  simp only [Image.func,image,ite_eq_left hf]

private theorem missing {names f} (hf : f∉names) : (image names).func f=none := by
  simp only [Image.func,image,ite_eq_right hf,Option.map_none]

theorem enterFnEq {names f v m frames} (member : f∈names) :
    Thread.enterFn (image names) f v m frames=Thread.enterFn Img.image f v m frames := by
  simp only [Thread.enterFn,Thread.enter,kept member]

private theorem enter {names f b v m frames} :
    Extends (.ofOption (Thread.enter (image names) f b v m frames)) (.ofOption (Thread.enter Img.image f b v m frames)) := by
  by_cases hf : f∈names
  · exact .inr (by simp only [Thread.enter,kept hf])
  · exact .inl (by simp only [Thread.enter_of_func_none (missing hf)]; rfl)

private theorem enterFn {names f v m frames} :
    Extends (.ofOption (Thread.enterFn (image names) f v m frames)) (.ofOption (Thread.enterFn Img.image f v m frames)) := by
  by_cases hf : f∈names
  · exact .inr (by simp only [Thread.enterFn,Thread.enter,kept hf])
  · exact .inl (by simp only [Thread.enterFn,missing hf]; rfl)

private theorem enterAt {names addr v m frames} :
    Extends (.ofOption (Thread.enterAt (image names) addr v m frames)) (.ofOption (Thread.enterAt Img.image addr v m frames)) := by
  have target : (image names).fnAt addr=Img.image.fnAt addr := rfl
  cases pick : Img.image.fnAt addr with
  | none => exact .inr (by simp only [Thread.enterAt,target,pick])
  | some f =>
    simpa only [Thread.enterAt,target,pick] using (enterFn (names:=names) (f:=f) (v:=v) (m:=m) (frames:=frames))

private theorem ret {names frames o} : Extends (Thread.ret (image names) frames o) (Thread.ret Img.image frames o) := by
  cases frames with
  | nil => exact .inr rfl
  | cons fr rest =>
    cases fr with
    | call f k guard =>
      simp only [Thread.ret]
      split
      · exact enter
      · exact .inr rfl
    | restorer =>
      simp only [Thread.ret]
      split
      · exact enterAt
      · exact .inr rfl
    | signal => exact .inr rfl

private theorem transfer {names f b frames x} :
    Extends (Thread.transfer (image names) f b frames x) (Thread.transfer Img.image f b frames x) := by
  cases x with
  | jump site =>
    obtain ⟨dst,v,m⟩ := site
    cases dst <;> first | exact .inr rfl | exact enter | exact enterFn | exact enterAt
  | call site frame =>
    obtain ⟨dst,v,m⟩ := site
    obtain ⟨link,k,n,guard⟩ := frame
    cases dst <;> cases link <;> first | exact .inr rfl | exact enter | exact enterFn | exact enterAt
  | returned => exact ret
  | stuck => exact .inr rfl

private theorem successful {names} {t : Thread KernelData} {outcome} (hs : t.step (image names)=outcome) (live : outcome≠.stuck) :
    t.fn∈names ∧ t.step Img.image=outcome := by
  obtain ⟨F,lookup⟩ := Thread.step_func hs live
  have fn : t.fn∈names := by
    by_cases ok : t.fn∈names
    · exact ok
    · rw [missing ok] at lookup; contradiction
  refine ⟨fn,?_⟩
  have full := (kept fn).symm.trans lookup
  by_cases mid : t.index+1<(F.counts t.label).length
  · rw [Thread.step_inside full mid]
    rw [Thread.step_inside lookup mid] at hs
    exact hs
  · rw [Thread.step_last full mid]
    rw [Thread.step_last lookup mid] at hs
    rcases transfer (names:=names) (f:=t.fn) (b:=t.label) (frames:=t.stack) (x:=t.cursor.finish (dialect Img.code)) with stuck|same
    · exact (live (hs.symm.trans stuck)).elim
    · exact same.symm.trans hs

/-- A returning syscall at the end of a restricted block has the exact
    same registers, continuation stack and memory on the release image. -/
theorem blockStep {names} {t : Thread KernelData} {outcome}
    (hs : t.blockStep (image names)=outcome) (live : outcome≠.stuck) : t.blockStep Img.image=outcome := by
  obtain ⟨F,lookup⟩ := Thread.blockStep_func hs live
  have name : t.fn∈names := by
    by_cases yes : t.fn∈names
    · exact yes
    · rw [missing yes] at lookup; contradiction
  rw [Thread.blockStep_of_func ((kept name).symm.trans lookup)]
  rw [Thread.blockStep_of_func lookup] at hs
  rcases transfer (names:=names) (f:=t.fn) (b:=t.label) (frames:=t.stack) (x:=t.cursor.finish (dialect Img.code)) with stopped|same
  · exact (live (hs.symm.trans stopped)).elim
  · exact same.symm.trans hs

theorem steps {names n t u} (p : StepsN (image names) n t u) : ScopedSteps Img.image names n t u := by
  induction p with
  | zero => exact .zero _
  | succ move _ ih =>
    obtain ⟨name,step⟩ := successful move (by simp)
    exact .next name step ih

/-- Reattach the caller stack to an ordinary callee execution, including the
    physical RET instruction and its checked continuation. -/
theorem exec {names bound t o} (h : ExecWithin (image names) bound t o) :
    ExecWithin Img.image bound t o ∧ ∀ frames u, Thread.ret Img.image frames o=.next u →
      ScopedLe Img.image names (bound+1) (t.withStack (t.stack++frames)) u := by
  obtain ⟨n,last,cap,walk,done_⟩ := h
  obtain ⟨name,full⟩ := successful done_ (by simp)
  have kept := steps walk
  refine ⟨⟨n,last,cap,kept.steps,full⟩,?_⟩
  intro frames u back
  obtain ⟨empty,ret⟩ := step_done_withStack full frames
  have path := kept.append frames
  rw [empty,List.nil_append] at path
  exact ⟨n+1,by omega,path.trans (.next name (ret.trans back) (.zero _))⟩

/-- A contract proved with a restricted symbol table executes the same instructions
    between the caller's CALL and its return in the release image. -/
theorem call {names g S B F t k guard} {c : S.Ctx} {args : Regs} {m}
    (contract : SatisfiesWithin (image names) g S B) (src : t.fn∈names) (dst : g∈names)
    (lookup : Img.image.func t.fn=some F)
    (callStep : t.blockStep Img.image=.ofOption (Thread.enterFn Img.image g args m (.call t.fn k guard::t.stack)))
    (pre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∀ target, Frame.accepts guard o.tag=true → Thread.enter Img.image t.fn k o.values o.store t.stack=some target →
      ScopedLe Img.image names (max 1 ((F.counts t.label).length-t.index)+(B c+1)) t target := by
  obtain ⟨first,o,hit,⟨n,last,bound,path,done_⟩,post⟩ := contract c args m pre
  have full : Thread.enterFn Img.image g args m []=some first := by
    simpa only [Thread.enterFn,Thread.enter,kept dst] using hit
  let frames := .call t.fn k guard::t.stack
  obtain ⟨name,doneFull⟩ := successful done_ (by simp)
  obtain ⟨empty,back⟩ := step_done_withStack doneFull frames
  have start : t.blockStep Img.image=.next (first.withStack frames) := by
    rw [callStep,Thread.enterFn_stack (stack:=[]) frames,full]; rfl
  have front := ScopedSteps.ofCount (StepsN.of_blockStep lookup start) lookup (Nat.le_refl _) src
  have run := (steps path).append frames
  rw [Thread.enterFn_stack_eq full,empty,List.nil_append] at run
  refine ⟨o,post,fun target accept atTarget => ?_⟩
  have exit_ : (last.withStack frames).step Img.image=.next target := by
    rw [back,Thread.ret_call_of_accepts accept,atTarget]; rfl
  exact ⟨_,by omega,front.trans (run.trans (.next name exit_ (.zero _)))⟩

end ProvableZdr.Llama2c.Main.Restricted
