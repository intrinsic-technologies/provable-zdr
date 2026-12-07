import ProvableZdr.Llama2c.Basic.Common
import X86Proofs.VM.Preserve

namespace ProvableZdr.Llama2c.Basic.Direction
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Every lifted block passes the direction flag from its input registers to
    its target registers. This property can be checked on the block tables. -/
def ImagePasses (img : Image KernelData) : Prop :=
  ∀ f F b body, img.func f=some F → F.blocks b=some body → Body.passes (2^22) body=true

private def transferValue (d : Value) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump l | .call l _ => ∀ h : 22<Target.sig l.label, l.arguments[22]=d
  | .returned o => o.values[22]=d
  | .stuck => True

private def Holds (d : Value) (img : Image KernelData) (t : Thread KernelData) : Prop :=
  (t.index=0 → ∀ h : 22<t.cursor.size, t.cursor.scope[22]=d) ∧
  transferValue d (t.cursor.finish (dialect img.code))

private def nextHolds (d : Value) (img : Image KernelData) : Thread.Outcome KernelData → Prop
  | .next t => Holds d img t
  | _ => True

private theorem atEntry {img : Image KernelData} (cert : ImagePasses img) {f F b body args m stack d}
    (found : img.func f=some F) (block : F.blocks b=some body) (df : args[22]=d) :
    Holds d img ⟨f,b,0,⟨(args : Regs),body,m⟩,stack⟩ := by
  refine ⟨fun _ _ => df,?_⟩
  change transferValue d (body.eval (dialect img.code) args m)
  have h := Body.passes_eval img.code body (cert _ _ _ _ found block) args m
  cases eq : body.eval (dialect img.code) args m with
  | stuck => trivial
  | returned o => rw [eq] at h; exact (h 22 (by decide) (by decide) (by decide)).trans df
  | jump l => rw [eq] at h; exact fun hr => (h 22 hr (by decide) (by decide) (by decide)).trans df
  | call l fr => rw [eq] at h; exact fun hr => (h 22 hr (by decide) (by decide) (by decide)).trans df

private theorem enter {img : Image KernelData} (cert : ImagePasses img) {d} (f b) (v : Regs) (m stack) (df : v[22]=d) :
    nextHolds d img (.ofOption (Thread.enter img f b v m stack)) := by
  cases eq : Thread.enter img f b v m stack with
  | none => trivial
  | some t => obtain ⟨F,body,lookup,block,rfl⟩ := Thread.enter_eq_some eq; exact atEntry cert lookup block df

private theorem enterFn {img : Image KernelData} (cert : ImagePasses img) {d} (f) (v : Regs) (m stack) (df : v[22]=d) :
    nextHolds d img (.ofOption (Thread.enterFn img f v m stack)) := by
  cases eq : Thread.enterFn img f v m stack with
  | none => trivial
  | some t => obtain ⟨F,body,lookup,block,rfl⟩ := Thread.enterFn_eq_some eq; exact atEntry cert lookup block df

private theorem enterAt {img : Image KernelData} (cert : ImagePasses img) {d} (pc) (v : Regs) (m stack) (df : v[22]=d) :
    nextHolds d img (.ofOption (Thread.enterAt img pc v m stack)) := by
  cases eq : img.fnAt pc with
  | none => rw [Thread.enterAt_of_fnAt_none eq]; trivial
  | some f => rw [Thread.enterAt_of_fnAt eq]; exact enterFn cert _ _ _ _ df

private theorem returned {img : Image KernelData} (cert : ImagePasses img) {d} (stack) (o : Output Value KernelData Reg.count)
    (df : o.values[22]=d) : nextHolds d img (Thread.ret img stack o) := by
  cases stack with
  | nil => trivial
  | cons fr rest =>
    cases fr with
    | call f b guard =>
      simp only [Thread.ret]
      split
      · exact enter cert _ _ _ _ _ df
      · trivial
    | restorer =>
      simp only [Thread.ret]
      split
      · exact enterAt cert _ _ _ _ df
      · trivial
    | signal => trivial

private theorem dynFlag (v : Values Value (Reg.count+1)) {d : Value} (df : v[22]=d) :
    (dynArgs v)[22]=d := by simpa [dynArgs] using df

private theorem transfer {img : Image KernelData} (cert : ImagePasses img) {d : Value} (f b stack) (x)
    (df : transferValue d x) : nextHolds d img (Thread.transfer img f b stack x) := by
  cases x with
  | stuck => trivial
  | returned o => exact returned cert _ _ df
  | jump l =>
    obtain ⟨l,v,m⟩ := l
    cases l with
    | «local» k => exact enter cert _ _ _ _ _ (df (by first | exact (by decide : 22<Reg.count) | exact (by decide : 22<Reg.count+1)))
    | fn g => exact enterFn cert _ _ _ _ (df (by first | exact (by decide : 22<Reg.count) | exact (by decide : 22<Reg.count+1)))
    | dyn => exact enterAt cert _ _ _ _ (dynFlag _ (df (by decide : 22<Reg.count+1)))
    | sigreturn => simp only [Thread.transfer]; split <;> trivial
    | sys | trap => trivial
  | call l fr =>
    obtain ⟨l,v,m⟩ := l
    obtain ⟨cont,kept,arity,guard⟩ := fr
    cases cont <;> cases l <;> first
      | exact enter cert _ _ _ _ _ (df (by first | exact (by decide : 22<Reg.count) | exact (by decide : 22<Reg.count+1)))
      | exact enterFn cert _ _ _ _ (df (by first | exact (by decide : 22<Reg.count) | exact (by decide : 22<Reg.count+1)))
      | exact enterAt cert _ _ _ _ (dynFlag _ (df (by decide : 22<Reg.count+1)))
      | trivial

private theorem step {img : Image KernelData} (cert : ImagePasses img) {d : Value} {t u : Thread KernelData}
    (h : Holds d img t) (go : t.step img = .next u) : Holds d img u := by
  cases found : img.func t.fn with
  | none => rw [Thread.step_of_func_none found] at go; contradiction
  | some F =>
    by_cases inside : t.index+1<(F.counts t.label).length
    · rw [Thread.step_inside found inside] at go
      split at go
      · rename_i c hc
        cases go
        exact ⟨fun eq => by change t.index+1=0 at eq; omega,by
          change transferValue d (c.finish (dialect img.code))
          rw [Cursor.finish_of_advance hc]; exact h.2⟩
      · contradiction
    · rw [Thread.step_last found inside] at go
      have ok := transfer cert t.fn t.label t.stack _ h.2
      rw [go] at ok
      exact ok

/-- An instruction-counted run between block entries carries the same DF
    value, including across ordinary hardware calls and returns. -/
theorem steps {img : Image KernelData} (cert : ImagePasses img) {f F b body v m stack fuel}
    {g l body' w n stack'} (found : img.func f=some F) (block : F.blocks b=some body)
    (run : StepsLe img fuel ⟨f,b,0,⟨(v : Regs),body,m⟩,stack⟩ ⟨g,l,0,⟨(w : Regs),body',n⟩,stack'⟩) :
    w[22]=v[22] := by
  have trace {k t u} (r : StepsN img k t u) (h : Holds v[22] img t) : Holds v[22] img u := by
    induction r with
    | zero => exact h
    | succ go _ ih => exact ih (step cert h go)
  obtain ⟨_,_,r⟩ := run
  exact (trace r (atEntry cert found block rfl)).1 rfl (by decide : 22<Reg.count)

end ProvableZdr.Llama2c.Basic.Direction
