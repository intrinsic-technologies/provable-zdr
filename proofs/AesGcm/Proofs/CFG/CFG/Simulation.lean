/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import AesGcm.Proofs.CFG.CFG.Lemma.IR
import AesGcm.Proofs.CFG.Core.Simulation

namespace AesGcm.CFG.CFG

section Programs

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {program : Program Op Label signature results} {dialect : Dialect Op Value Store}
  {state : CFG.State Value Store Label signature results}
  {output left right : Output Value Store results}

def Program.sem (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) : Semantics where
  State := CFG.State Value Store Label signature results
  Output := Output Value Store results
  Step state next := program.step dialect state = .next next
  Ret state output := program.step dialect state = .done output

theorem Program.Exec.sem (h : program.Exec dialect state output) :
    (program.sem dialect).Exec state output := by
  induction h with
  | done h => exact .ret h
  | next h _ ih => exact .step h ih

theorem Program.Exec.of_sem {state : (program.sem dialect).State}
    {output : (program.sem dialect).Output} (h : (program.sem dialect).Exec state output) :
    program.Exec dialect state output := by
  induction h with
  | ret h => exact .done h
  | step h _ ih => exact .next h ih

theorem Program.exec_iff_run :
    program.Exec dialect state output ↔ ∃ fuel, program.run dialect fuel state = some output := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨1, by simp [Program.run, h]⟩
    | next h _ ih =>
        obtain ⟨fuel, hfuel⟩ := ih
        exact ⟨fuel + 1, by simp [Program.run, h, hfuel]⟩
  · rintro ⟨fuel, h⟩
    induction fuel generalizing state with
    | zero => simp [Program.run] at h
    | succ fuel ih =>
        cases hs : program.step dialect state with
        | done o =>
            simp only [Program.run, hs, Option.some.injEq] at h
            exact .done (h ▸ hs)
        | next next => exact .next hs (ih (by simpa [Program.run, hs] using h))
        | stuck => simp [Program.run, hs] at h

theorem Program.Exec.deterministic (hl : program.Exec dialect state left)
    (hr : program.Exec dialect state right) : left = right := by
  obtain ⟨m, hm⟩ := Program.exec_iff_run.mp hl
  obtain ⟨n, hn⟩ := Program.exec_iff_run.mp hr
  exact Program.run_deterministic hm hn

end Programs

section Blocks

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}

def Outcome.MatchedBy (lo : Semantics)
    (R : CFG.State Value Store Label signature results → lo.State → Prop)
    (post : Output Value Store results → lo.Output → Prop) (a : lo.State) :
    Outcome Value Store Label signature results → Prop
  | .next state => ∃ b, lo.Reaches a b ∧ R state b
  | .done output => ∃ o, lo.Exec a o ∧ post output o
  | .stuck => True

def Program.BlockSimulation (lo : Semantics) (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store)
    (R : CFG.State Value Store Label signature results → lo.State → Prop)
    (post : Output Value Store results → lo.Output → Prop) (label : Label) : Prop :=
  ∀ (arguments : Values Value (signature label)) (store : Store)
    (stack : List (StackFrame Value Label signature results)) (a : lo.State),
    R ⟨⟨label, arguments, store⟩, stack⟩ a →
      (program.step dialect ⟨⟨label, arguments, store⟩, stack⟩).MatchedBy lo R post a

variable {lo : Semantics} {program : Program Op Label signature results}
  {dialect : Dialect Op Value Store}
  {R : CFG.State Value Store Label signature results → lo.State → Prop}
  {post : Output Value Store results → lo.Output → Prop}

namespace Outcome

end Outcome

end Blocks

end AesGcm.CFG.CFG

namespace AesGcm.CFG.Simulation

open CFG

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {lo : Semantics} {program : Program Op Label signature results}
  {dialect : Dialect Op Value Store}
  {R : CFG.State Value Store Label signature results → lo.State → Prop}
  {post : Output Value Store results → lo.Output → Prop}

theorem of_blocks (h : ∀ label, program.BlockSimulation lo dialect R post label) :
    Simulation lo (program.sem dialect) R post where
  step := by
    rintro ⟨⟨label, arguments, store⟩, stack⟩ next a ha hs
    have hm := h label arguments store stack a ha
    change program.step dialect ⟨⟨label, arguments, store⟩, stack⟩ = .next next at hs
    rw [hs] at hm
    exact hm
  ret := by
    rintro ⟨⟨label, arguments, store⟩, stack⟩ output a ha hr
    have hm := h label arguments store stack a ha
    change program.step dialect ⟨⟨label, arguments, store⟩, stack⟩ = .done output at hr
    rw [hr] at hm
    exact hm

end AesGcm.CFG.Simulation

namespace AesGcm.CFG.CFG

namespace Summary

variable {L : Semantics} {α β : Type} {Entry : α → L.State → Prop} {f : α → β}
  {Done : β → L.State → Prop}

end Summary

end AesGcm.CFG.CFG
