import X86Proofs.VM.Preserve
import ProvableZdr.Mallocng.Common

/-! DF across the pure helper executions of `free`, including recursion in
`nontrivial_free`. The checker inspects the actual block tables and direct call targets.
A pure execution cannot cross a kernel transition. -/

namespace ProvableZdr.Mallocng.Free.Direction

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img ProvableZdr.Llama2c

private def helpers := ["get_meta", "nontrivial_free", "__unlock", "__errno_location", "__malloc_allzerop"]

private def routes : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => routes next
  | _, .terminate (.br ⟨.local _, _⟩) => true
  | _, .terminate (.condBr _ ⟨.local _, _⟩ ⟨.local _, _⟩) => true
  | _, .terminate (.call ⟨.fn g, _⟩ ⟨.local _, _, _, _⟩) => helpers.contains g
  | _, .terminate (.call ⟨.sys, _⟩ ⟨.local _, _, _, _⟩) => true
  | _, .terminate (.call ⟨.trap, _⟩ ⟨.local _, _, _, _⟩) => true
  | _, .terminate (.ret _ _) => true
  | _, .terminate _ => false

private def Route : CFG.Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => ∃ b, loc.label = .local b
  | .call loc fr => (∃ b, fr.target = .local b) ∧
      ((∃ g ∈ helpers, loc.label = .fn g) ∨ loc.label = .sys ∨ loc.label = .trap)
  | _ => True

private theorem route_eval : ∀ {n} (body : Body KernelData n), routes body = true →
    ∀ (v : CFG.Values Value n) (m : KernelData), Route (body.eval (dialect image.code) v m)
  | _, .letOp op args next, ok, v, m => by
    simp only [Block.eval]
    split
    · exact route_eval next ok _ _
    · trivial
  | _, .terminate t, ok, v, m => by
    simp only [Block.eval]
    match t, ok with
    | .br ⟨.local b, _⟩, _ => exact ⟨b, rfl⟩
    | .condBr _ ⟨.local b, _⟩ ⟨.local k, _⟩, _ =>
      simp only [Terminator.eval]; split
      · exact ⟨b, rfl⟩
      · exact ⟨k, rfl⟩
    | .call ⟨.fn g, _⟩ ⟨.local k, _, _, _⟩, h =>
      exact ⟨⟨k, rfl⟩, .inl ⟨g, List.contains_iff_mem.mp h, rfl⟩⟩
    | .call ⟨.sys, _⟩ ⟨.local k, _, _, _⟩, _ => exact ⟨⟨k, rfl⟩, .inr (.inl rfl)⟩
    | .call ⟨.trap, _⟩ ⟨.local k, _, _, _⟩, _ => exact ⟨⟨k, rfl⟩, .inr (.inr rfl)⟩
    | .ret _ _, _ => trivial

private def checked (body : Body KernelData) := Body.passes (2 ^ 22) body && routes body

set_option maxRecDepth 8192
private theorem blocks {f F} (inSet : f ∈ helpers) (lookup : image.func f = some F)
    {b body} (found : F.blocks b = some body) : checked body = true := by
  simp only [helpers, List.mem_cons, List.not_mem_nil, or_false] at inSet
  rcases inSet with rfl | rfl | rfl | rfl | rfl
  · rw [func_get_meta] at lookup; cases lookup
    exact Table.all_get? (t := Fn.get_meta.blockTable place_get_meta) (by decide +kernel) found
  · rw [func_nontrivial_free] at lookup; cases lookup
    exact Table.all_get? (t := Fn.nontrivial_free.blockTable place_nontrivial_free) (by decide +kernel) found
  · have eq := Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__unlock.fn, place___unlock⟩)
      (i := entries.findIdx (fun e => e.fn.name == "__unlock")) rfl
    have look : image.func "__unlock" = some (Fn.__unlock.ir place___unlock) := eq
    rw [look] at lookup; cases lookup
    exact Table.all_get? (t := Fn.__unlock.blockTable place___unlock) (by decide +kernel) found
  · have eq := Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__errno_location.fn, place___errno_location⟩)
      (i := entries.findIdx (fun e => e.fn.name == "__errno_location")) rfl
    have look : image.func "__errno_location" = some (Fn.__errno_location.ir place___errno_location) := eq
    rw [look] at lookup; cases lookup
    exact Table.all_get? (t := Fn.__errno_location.blockTable place___errno_location) (by decide +kernel) found
  · rw [func_allzerop] at lookup; cases lookup
    exact Table.all_get? (t := Fn.__malloc_allzerop.blockTable place___malloc_allzerop) (by decide +kernel) found

private def Frames (stack : List (Frame KernelData)) : Prop :=
  ∀ frame ∈ stack, ∃ f ∈ helpers, ∃ k tag, frame = .call f k tag

private inductive At (x : Value) : Thread KernelData → Prop where
  | block {f F b body v m stack} : f ∈ helpers → image.func f = some F → F.blocks b = some body →
    v[22] = x → Frames stack → At x ⟨f, b, 0, ⟨v, body, m⟩, stack⟩

private theorem at_enter {f b v m stack t x} (member : f ∈ helpers) (value : v[22] = x) (frames : Frames stack)
    (h : Thread.enter image f b v m stack = some t) : At x t := by
  obtain ⟨_, _, lookup, found, rfl⟩ := Thread.enter_eq_some h
  exact .block member lookup found value frames

private theorem at_entry {f v m stack t x} (member : f ∈ helpers) (value : v[22] = x) (frames : Frames stack)
    (h : Thread.enterFn image f v m stack = some t) : At x t := by
  obtain ⟨_, _, lookup, found, rfl⟩ := Thread.enterFn_eq_some h
  exact .block member lookup found value frames

private theorem after {f b stack tr u x} {v : Regs} (inSet : f ∈ helpers) (stk : Frames stack)
    (value : v[22] = x) (pass : TransferPasses (2^22) v tr) (route : Route tr)
    (step : Thread.transfer image f b stack tr = .next u) : At x u := by
  have bit : (2^22 : Nat).testBit 22 = true := by decide
  have hr : 22 < Reg.count := by decide
  cases tr with
  | stuck => cases step
  | jump loc =>
    obtain ⟨k, label⟩ := route
    obtain ⟨l, args, m⟩ := loc
    cases label
    exact at_enter inSet ((pass 22 hr hr hr bit).trans value) stk
      (Thread.Outcome.ofOption_eq_next.mp step)
  | call loc fr =>
    obtain ⟨⟨k, ck⟩, whereTo⟩ := route
    obtain ⟨l, args, m⟩ := loc
    obtain ⟨target, kept, arity, tag⟩ := fr
    cases ck
    rcases whereTo with ⟨g, mem, label⟩ | label | label
    · cases label
      refine at_entry mem ((pass 22 hr hr hr bit).trans value) ?_
        (Thread.Outcome.ofOption_eq_next.mp step)
      intro frame hf
      rcases List.mem_cons.mp hf with rfl | held
      · exact ⟨f, inSet, k, tag, rfl⟩
      · exact stk frame held
    · cases label; cases step
    · cases label; cases step
  | returned o =>
    cases stack with
    | nil => cases step
    | cons frame rest =>
      obtain ⟨g, mem, k, tag, rfl⟩ := stk frame List.mem_cons_self
      rw [Thread.transfer_returned, Thread.ret_call] at step
      split at step
      · exact at_enter mem ((pass 22 hr hr bit).trans value)
          (fun fr hr => stk fr (List.mem_cons_of_mem _ hr)) (Thread.Outcome.ofOption_eq_next.mp step)
      · cases step

private theorem run_passes {x t o} (run : Thread.Exec image t o) : At x t → o.values[22] = x := by
  induction run with
  | done step =>
    rintro @⟨f, F, b, body, v, m, stack, member, lookup, found, value, frames⟩
    rw [Thread.blockStep_enter lookup] at step
    obtain ⟨_, returned⟩ := Thread.transfer_eq_done step
    have check := blocks member lookup found
    simp only [checked, Bool.and_eq_true] at check
    obtain ⟨pass, _⟩ := check
    have h := Body.passes_eval image.code body pass v m
    rw [returned] at h
    exact (h 22 (by decide : 22 < Reg.count) (by decide : 22 < Reg.count) Nat.testBit_two_pow_self).trans value
  | next step _ ih =>
    rintro @⟨f, F, b, body, v, m, stack, member, lookup, found, value, frames⟩
    rw [Thread.blockStep_enter lookup] at step
    have check := blocks member lookup found
    simp only [checked, Bool.and_eq_true] at check
    obtain ⟨pass, route⟩ := check
    exact ih (after member frames value (Body.passes_eval _ _ pass _ _) (route_eval _ route _ _) step)

/-- A completed pure helper run restores the exact DF value across its local branches, calls,
and recursive returns. The call sites can use the existing contracts' execution witnesses. -/
theorem helper_df {f : Sym} (member : f ∈ ["get_meta", "nontrivial_free", "__unlock", "__errno_location", "__malloc_allzerop"])
    {v : Regs} {m B t o} (entry : Thread.enterFn image f v m [] = some t) (run : ExecWithin image B t o) :
    o.values[22] = v[22] :=
  run_passes run.exec (at_entry member rfl (fun _ h => by cases h) entry)

end ProvableZdr.Mallocng.Free.Direction
