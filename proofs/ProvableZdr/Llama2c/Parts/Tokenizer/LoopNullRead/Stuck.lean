import LinuxUserProofs.VM.Engine

/-! A stuck instruction stays stuck under more frames without a signal frame.

A transfer reads only the frames it pops, except `rt_sigreturn`, which looks
for the innermost signal frame anywhere in the stack. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem innermostSignal_append_none {σ : Type} {stack s : List (Frame σ)}
    (h : Frame.innermostSignal stack = none) (hs : Frame.innermostSignal s = none) :
    Frame.innermostSignal (stack ++ s) = none := by
  induction stack with
  | nil => simpa using hs
  | cons fr rest ih =>
    cases fr with
    | call g k guard => simp only [Frame.innermostSignal_call, List.cons_append] at h ⊢; exact ih h
    | restorer => simp only [Frame.innermostSignal_restorer, List.cons_append] at h ⊢; exact ih h
    | signal r => simp at h

theorem transfer_append_stuck {img : Image KernelData} {f : Sym} {b : Nat}
    {stack : List (Frame KernelData)}
    {tr : CFG.Transfer Value KernelData Target Target.sig Reg.count}
    (h : Thread.transfer img f b stack tr = .stuck) (s : List (Frame KernelData))
    (hs : Frame.innermostSignal s = none) :
    Thread.transfer img f b (stack ++ s) tr = .stuck := by
  have key : ∀ {o o' : Option (Thread KernelData)} (g : Thread KernelData → Thread KernelData),
      o' = o.map g → Thread.Outcome.ofOption o = .stuck → Thread.Outcome.ofOption o' = .stuck := by
    intro o o' g ho' hu
    cases o with
    | none => rw [ho']; rfl
    | some t => exact nomatch hu
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h => exact key _ (Thread.enter_stack _) h
  | .jump ⟨.fn g, args, m⟩, h => exact key _ (Thread.enterFn_stack _) h
  | .jump ⟨.dyn, args, m⟩, h => exact key _ (Thread.enterAt_stack _) h
  | .jump ⟨.sys, args, m⟩, _ => rfl
  | .jump ⟨.trap, args, m⟩, _ => rfl
  | .jump ⟨.sigreturn, args, m⟩, h =>
    rw [Thread.transfer_jump_sigreturn] at h ⊢
    cases hsig : Frame.innermostSignal stack with
    | some r => rw [hsig] at h; exact nomatch h
    | none => rw [innermostSignal_append_none hsig hs]
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' => exact key _ (Thread.enter_stack _) h
      | fn g => exact key _ (Thread.enterFn_stack _) h
      | dyn => exact key _ (Thread.enterAt_stack _) h
      | sys => simp [Thread.transfer] at h
      | trap => simp [Thread.transfer] at h
      | sigreturn => rfl
    | _ => cases label <;> rfl
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h ⊢
    match stack, h with
    | [], h => exact nomatch h
    | .call g k guard :: rest, h =>
      simp only [List.cons_append, Thread.ret_call] at h ⊢
      split at h
      · rename_i hacc
        simp only [hacc, ↓reduceIte]
        exact key _ (Thread.enter_stack _) h
      · rename_i hacc
        simp only [hacc]
        rfl
    | .restorer :: rest, h =>
      simp only [List.cons_append, Thread.ret_restorer] at h ⊢
      split at h
      · exact key _ (Thread.enterAt_stack _) h
      · rfl
    | .signal _ :: rest, _ => rfl
  | .stuck, _ => rfl

/-- A stuck instruction is stuck under more frames without a signal frame. -/
theorem step_append_stuck {img : Image KernelData} {t : Thread KernelData}
    (h : t.step img = .stuck) (s : List (Frame KernelData)) (hs : Frame.innermostSignal s = none) :
    (t.withStack (t.stack ++ s)).step img = .stuck := by
  cases found : img.func t.fn with
  | none => exact Thread.step_of_func_none (t := t.withStack (t.stack ++ s)) found
  | some F =>
    by_cases inside : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside found inside] at h
      rw [Thread.step_inside (t := t.withStack (t.stack ++ s)) found inside]
      cases advanced : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | none =>
        simp only [Thread.withStack_cursor, Thread.withStack_label, Thread.withStack_index, advanced]
      | some c => simp only [advanced] at h; cases h
    · rw [Thread.step_last found inside] at h
      rw [Thread.step_last (t := t.withStack (t.stack ++ s)) found inside]
      exact transfer_append_stuck h s hs

/-- Two instruction runs from one thread to stuck threads end at the same thread. -/
theorem stepsN_stuck_unique {img : Image KernelData} {a b c : Thread KernelData} {n m : Nat}
    (h₁ : StepsN img n a b) (h₂ : StepsN img m a c)
    (sb : b.step img = .stuck) (sc : c.step img = .stuck) : b = c := by
  induction h₁ generalizing m with
  | zero =>
    cases h₂ with
    | zero => rfl
    | succ s _ => rw [sb] at s; cases s
  | succ s rest ih =>
    cases h₂ with
    | zero => rw [sc] at s; cases s
    | succ s' rest' =>
      rw [s] at s'
      cases s'
      exact ih rest' sb

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
