import ProvableZdr.Llama2c.Main.Exit.TraceEdges

namespace ProvableZdr.Llama2c.Main.Exit.Trace

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private def Follows (qs : List (Option Point)) (u : Thread KernelData) : Prop :=
  none ∈ qs ∨ some (point u) ∈ qs ∧ Origin u

private theorem followBlock {f b v m s u} (en : Thread.enter image f b v m s = some u) :
    Follows [some (.atBlock f b (s.map returnSite))] u := by
  obtain ⟨orig,pt⟩ := originOfEnter en
  exact .inr ⟨pt ▸ List.mem_singleton_self _,orig⟩

private theorem followFunction {g f v m s u} (en : Thread.enterFn image g v m s = some u) :
    Follows (branch f (s.map returnSite) (.fn g)) u := by
  obtain ⟨F,found,orig,pt⟩ := originOfFunction en
  exact .inr ⟨by simp only [branch,found,pt,List.mem_singleton],orig⟩

private theorem followTransfer {t u} (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (go : Thread.transfer image t.fn t.label t.stack tr = .next u) :
    ∃ a, taken tr = some a ∧ Follows (destinations (point t) a) u := by
  obtain ⟨f,b,i,c,stack⟩ := t
  cases tr with
  | stuck => contradiction
  | returned o =>
    refine ⟨.ret,rfl,?_⟩
    cases stack with
    | nil => contradiction
    | cons fr rest =>
      cases fr with
      | call caller label guard =>
        simp only [Thread.transfer_returned,Thread.ret_call] at go
        split at go
        · exact followBlock (Thread.Outcome.ofOption_eq_next.mp go)
        · contradiction
      | restorer | signal => exact .inl List.mem_cons_self
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    refine ⟨.jump target,rfl,?_⟩
    cases target with
    | «local» _ => exact followBlock (Thread.Outcome.ofOption_eq_next.mp go)
    | fn g => exact followFunction (f:=f) (Thread.Outcome.ofOption_eq_next.mp go)
    | dyn | sigreturn => exact .inl List.mem_cons_self
    | sys | trap => contradiction
  | call loc back =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := back
    refine ⟨.call target dest,rfl,?_⟩
    cases dest with
    | «local» r =>
      cases target with
      | «local» _ => exact followBlock (Thread.Outcome.ofOption_eq_next.mp go)
      | fn g => exact followFunction (f:=f) (Thread.Outcome.ofOption_eq_next.mp go)
      | dyn | sigreturn => exact .inl List.mem_cons_self
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

/-- Every real ordinary step follows an enumerated edge. An unresolved dynamic
    jump has an explicit unknown successor, which prevents certifying that path. -/
theorem follow {t u} (origin : Origin t) (go : t.step image = .next u) :
    none ∈ successors (point t) ∨ some (point u) ∈ successors (point t) ∧ Origin u := by
  obtain ⟨⟨F,body,found,block,control,guard,locality⟩⟩ := origin
  change _ ∈ (successors ⟨t.fn,t.label,t.index,_⟩) ∨ _
  simp only [successors,point,found,block,Id.run,pure]
  by_cases inner : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · rename_i cur advance
      cases go
      apply Or.inr
      refine ⟨by simp [inner],⟨⟨F,body,found,block,(advance_actions advance).trans control,
        fun guarded => ((guard guarded).advance advance).1,fun loc =>
          ((locality loc).advance advance 0 {} ⟨.monotonic,0⟩ default).2.1⟩⟩⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    obtain ⟨a,action,after_⟩ := followTransfer _ go
    have inside := control ▸ taken_mem _ _ _ action
    rcases after_ with any | ⟨chosen,orig⟩
    · exact .inl (by simp only [inner,ite_false]; exact List.mem_flatMap.mpr ⟨a,inside,any⟩)
    · exact .inr ⟨by simp only [inner,ite_false]; exact List.mem_flatMap.mpr ⟨a,inside,chosen⟩,orig⟩

end ProvableZdr.Llama2c.Main.Exit.Trace
