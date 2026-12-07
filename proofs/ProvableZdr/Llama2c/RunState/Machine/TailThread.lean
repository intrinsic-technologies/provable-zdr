import ProvableZdr.Llama2c.RunState.Machine.TailEdges

namespace ProvableZdr.Llama2c.RunState.Machine.AfterMalloc
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img

inductive FramesAfter (outer : List (Frame KernelData)) : List (Frame KernelData) → Prop where
  | root : FramesAfter outer outer
  | push {f b guard rest} (next : permitted f b=true) (frames : FramesAfter outer rest) :
      FramesAfter outer (.call f b guard::rest)

structure ThreadAfter (outer : List (Frame KernelData)) (t : Thread KernelData) : Prop where
  pc : permitted t.fn t.label=true
  frames : FramesAfter outer t.stack

private theorem atBlock {outer f b v m stack u} (en : Thread.enter image f b v m stack=some u)
    (pc : permitted f b=true) (fr : FramesAfter outer stack) : ThreadAfter outer u := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
  exact ⟨pc,fr⟩

private theorem atFn {outer f v m stack u} (en : Thread.enterFn image f v m stack=some u)
    (pc : f="__malloc_allzerop" ∨ f="memset") (fr : FramesAfter outer stack) : ThreadAfter outer u := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some en
  rcases pc with rfl|rfl <;> exact ⟨by rfl,fr⟩

private theorem destFn {f g} (ok : target f (.fn g)=true) : g="__malloc_allzerop" ∨ g="memset" := by
  by_cases c : g="calloc"
  · subst g;contradiction
  simpa [target,permitted,c] using ok

private theorem transfer {f b outer frames u} (fr : FramesAfter outer frames)
    (tr : Transfer Value KernelData Target Target.sig Reg.count) (ok : valid f tr)
    (inner : ∀ o, tr=.returned o → frames≠outer)
    (go : Thread.transfer image f b frames tr = .next u) : ThreadAfter outer u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases fr with
    | root => exact (inner o rfl rfl).elim
    | push pc rest =>
      simp only [Thread.transfer_returned,Thread.ret_call] at go
      split at go
      · exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) pc rest
      · contradiction
  | jump loc =>
    obtain ⟨dest,args,k⟩ := loc
    cases dest with
    | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) ok fr
    | fn g => exact atFn (Thread.Outcome.ofOption_eq_next.mp go) (destFn (f:=f) ok) fr
    | dyn | sigreturn | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨dest,args,k⟩ := loc
    rcases ret with @⟨_,back,kept,arity,pc⟩
    cases back with
    | «local» r =>
      obtain ⟨callee,cont⟩ := ok
      cases dest with
      | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) callee (.push cont fr)
      | fn g => exact atFn (Thread.Outcome.ofOption_eq_next.mp go) (destFn (f:=f) callee) (.push cont fr)
      | dyn | sigreturn | sys | trap => contradiction
    | _ => cases dest <;> contradiction

/-- Every subsequent user instruction remains in calloc's tail until the
    outer hardware RET. This includes calls into the byte-clearing loop. -/
theorem ThreadAfter.step {outer t u root s} (h : ThreadAfter outer t) (hat : ThreadAt instrs root t s)
    (inner : ∀ o, ¬ReturnThread image outer o t) (go : t.step image=.next u) : ThreadAfter outer u := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inside : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found inside] at go
    split at go
    · cases go;exact ⟨h.pc,h.frames⟩
    · contradiction
  · rw [Thread.step_last found inside] at go
    exact transfer h.frames _ (control hat h.pc) (fun o ret eq => inner o ⟨F,found,inside,eq,ret⟩) go

theorem ThreadAfter.noMalloc {outer t} (h : ThreadAfter outer t) : t.fn ≠ "malloc" := by
  intro name
  have pc := h.pc
  rw [name] at pc
  contradiction

end ProvableZdr.Llama2c.RunState.Machine.AfterMalloc
