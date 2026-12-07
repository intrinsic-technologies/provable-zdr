import ProvableZdr.Gate.Proof.Sub.ChildExecPath.NativeVectors

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra

abbrev nativeStrings := privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.strings
abbrev CopyOp := ExceptT Errno SysM
/-- The copied strings, the bytes still allowed, and the bytes used so far. -/
abbrev CopiedStrings := List (List UInt8) × Nat × Nat

theorem copy_bind_ok {α β : Type} {op : CopyOp α} (next : α → CopyOp β) {c last x}
    (ran : op.run.run c = .ok (.ok x,last)) : (op >>= next).run.run c = (next x).run.run last := by
  rw [ExceptT.run_bind,StateT.run_bind,ran]; rfl

theorem copy_bind_error {α β : Type} {op : CopyOp α} (next : α → CopyOp β) {c last err}
    (ran : op.run.run c = .ok (.error err,last)) : (op >>= next).run.run c = .ok (.error err,last) := by
  rw [ExceptT.run_bind,StateT.run_bind,ran]; rfl

/-- A stop of the first step stops the whole copy. -/
theorem copy_bind_stop {α β : Type} {op : CopyOp α} (next : α → CopyOp β) {c err}
    (ran : op.run.run c = .error err) : (op >>= next).run.run c = .error err := by
  rw [ExceptT.run_bind,StateT.run_bind,ran]; rfl

/-- The string copy refuses with `E2BIG`, stops (a growth gap), or copies `xs`, and it leaves the
context as it was. -/
private def StringsResult (op : CopyOp CopiedStrings) (c : Context) (xs : List (List UInt8)) : Prop :=
  op.run.run c = .ok (.error .E2BIG,c) ∨ (∃ err, op.run.run c = .error err) ∨
    ∃ left, op.run.run c = .ok (.ok (xs,left),c)

private theorem string_fold (order : List (Fin 12)) (c : Context) (acc : CopiedStrings)
    (body : Nat → CopiedStrings → CopyOp (ForInStep CopiedStrings))
    (each : ∀ i acc, (body (argAddress i) acc).run.run c = .ok (.error .E2BIG,c) ∨
      (∃ err, (body (argAddress i) acc).run.run c = .error err) ∨
      ∃ left, (body (argAddress i) acc).run.run c = .ok (.ok (.yield (argText i :: acc.1,left)),c)) :
    StringsResult (forIn (order.map argAddress) acc body) c (order.reverse.map argText ++ acc.1) := by
  induction order generalizing acc with
  | nil => exact .inr (.inr ⟨acc.2,rfl⟩)
  | cons i more ih =>
    simp only [List.map_cons,List.forIn_cons]
    rcases each i acc with fail | ⟨err,stop⟩ | ⟨left,pass⟩
    · exact .inl (copy_bind_error _ fail)
    · exact .inr (.inl ⟨err,copy_bind_stop _ stop⟩)
    · rcases ih (argText i :: acc.1,left) with fail | ⟨err,stop⟩ | ⟨rem,done_⟩
      · left; apply Eq.trans (copy_bind_ok _ pass); exact fail
      · right; left; exact ⟨err,(copy_bind_ok _ pass).trans stop⟩
      · right; right; refine ⟨rem,?_⟩
        apply Eq.trans (copy_bind_ok _ pass)
        simpa only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append] using done_

private theorem finish_strings (order : List (Fin 12)) (c : Context) (budget used : Nat)
    (body : Nat → CopiedStrings → CopyOp (ForInStep CopiedStrings))
    (each : ∀ i acc, (body (argAddress i) acc).run.run c = .ok (.error .E2BIG,c) ∨
      (∃ err, (body (argAddress i) acc).run.run c = .error err) ∨
      ∃ left, (body (argAddress i) acc).run.run c = .ok (.ok (.yield (argText i :: acc.1,left)),c)) :
    StringsResult (do let state ← forIn (order.map argAddress) ([],budget,used) body
                      return (state.1,state.2.1,state.2.2)) c (order.reverse.map argText) := by
  rcases string_fold order c ([],budget,used) body each with failed | ⟨err,stop⟩ | ⟨left,ok⟩
  · exact .inl (copy_bind_error _ failed)
  · exact .inr (.inl ⟨err,copy_bind_stop _ stop⟩)
  · refine .inr (.inr ⟨left,?_⟩)
    simp only [List.append_nil] at ok
    exact (copy_bind_ok (fun state => pure (state.1,state.2.1,state.2.2)) ok).trans rfl

/-- The native argument strings copy: `E2BIG`, a stop (the growth gap `mayFail` selects), or
the strings in vector order, with the context unchanged. -/
theorem NativeVectors.strings {k sp} (v : NativeVectors k sp) (order : List (Fin 12))
    (c : Context) (kernel : c.kernel = k) (budget used : Nat) (mayFail : Nat → Bool) :
    (nativeStrings (order.map argAddress) budget used mayFail).run.run c = .ok (.error .E2BIG,c) ∨
    (∃ err, (nativeStrings (order.map argAddress) budget used mayFail).run.run c = .error err) ∨
    ∃ left, (nativeStrings (order.map argAddress) budget used mayFail).run.run c =
      .ok (.ok (order.reverse.map argText,left),c) := by
  subst k
  unfold nativeStrings
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  apply finish_strings order c budget used
  intro i acc
  have text := v.string i
  have short := text.short
  have copied := text.copied Loader.maxArgStrlen (by change _ < 131072; omega)
  have size : min Loader.maxArgStrlen (((argText i).length/8+1)*8) = 8 := by
    rw [Nat.div_eq_of_lt short]; decide
  have checked := lifted_ok (text.checked c rfl 8 (by decide))
  have space : getAddressSpace.run c = .ok (sp,c) := by
    simp [getAddressSpace,StateT.run_bind,StateT.run_get,text.buffer.space] <;> rfl
  have gets : (get : SysM Context).run c = .ok (c,c) := rfl
  have flatten {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  dsimp only
  simp only [ExceptT.run_bind,StateT.run_bind,lifted_ok space,lifted_ok gets,flatten,copied,size,checked]
  by_cases small : acc.2.1 < (argText i).length + 1
  · left; rw [ite_eq_left small]; rfl
  · rw [ite_eq_right small]
    by_cases grows : mayFail (acc.2.2 + (argText i).length + 1) = true
    · right; left; rw [if_pos grows]; exact ⟨_,rfl⟩
    · right; right; rw [if_neg grows]; exact ⟨_,rfl⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
