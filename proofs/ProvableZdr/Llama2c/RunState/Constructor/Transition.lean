import ProvableZdr.Llama2c.RunState.Constructor.Contents

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Call Regs word AllInjective KeptBytes NumDisjoint)
open Mallocng

private def Absent (f : Field) (s : Values) :=
  (∀ r, s.regs r≠some (.pointer f)) ∧ ∀ a, s.cells a≠some (.pointer f)

private theorem absent_spilled {f s} (h : Absent f s) (site) : ∀ a, spilled s site a≠some (.pointer f) := by
  have fold (ws : List (Cell × Source)) {cells : Cell → Option ValueAt}
      (past : ∀ a, cells a≠some (.pointer f)) : ∀ a, (ws.foldl (writeCell s) cells) a≠some (.pointer f) := by
    induction ws generalizing cells with
    | nil => exact past
    | cons w ws ih =>
      apply ih
      intro a
      unfold writeCell
      split
      · cases w.2 with
        | constant => simp [Source.lookup]
        | reg r => exact h.1 r
      · split
        · simp
        · exact past a
  exact fold (stores site) h.2

private theorem absent_step {f s site} (h : Absent f s) (ne : site≠f) : Absent f (step s site) := by
  refine ⟨?_,absent_spilled h site⟩
  intro r
  cases r with
  | rax =>
    change some (ValueAt.pointer site)≠some (.pointer f)
    simpa using ne
  | _ =>
    cases site <;> first | exact h.1 .rbp | exact h.1 .r12 | exact h.1 .r13 | exact h.1 .r14
                         | exact h.1 .r15 | exact h.1 .rax | intro eq; cases eq

private theorem absent_at (f : Field) : Absent f (atLabel f.label) := by
  have fold (xs : List Field) {s : Values} (init : Absent f s) (out : f∉xs) :
      Absent f (xs.foldl step s) := by
    induction xs generalizing s with
    | nil => exact init
    | cons site xs ih =>
      apply ih (absent_step init (fun eq => out (eq ▸ List.mem_cons_self))) (fun inside => out (List.mem_cons_of_mem _ inside))
  apply fold _ _ (not_before f)
  refine ⟨?_,fun _ eq => by cases eq⟩
  intro r eq; cases r <;> cases eq

private theorem read_append {c g f e} (ptr rs) (ne : e≠ValueAt.pointer f) :
    e.read c (pointers (g++[⟨f,ptr,rs⟩]))=e.read c (pointers g) := by
  cases e with
  | pointer field => exact pointers_other g _ (fun eq => ne (congrArg ValueAt.pointer eq))
  | constant | config => rfl

theorem initial_regs {c v} (h : Started c v) : RegisterFacts c (pointers []) (atLabel 1) v := by
  intro r e eq
  cases r <;> simp only [atFirst,initial,Option.some.injEq,reduceCtorEq] at eq <;>
    first | contradiction | subst e; first | exact h.dim | exact h.config | exact h.arg

theorem initial_cells (c : Call) : CellFacts c (pointers []) (atLabel 1).cells (saved c) :=
  fun _ _ h => by cases h

theorem step_regs {c f v w m} (args : Field.Args f v w) {o : Out}
    (ret : (f.child v w m).Returns o) {g : Grants} (order : g.map Grant.field=Field.all.take (f.label-1))
    (regs : RegisterFacts c (pointers g) (atLabel f.label) v) (rs : Replies) :
    RegisterFacts c (pointers (g++[⟨f,word o.values 0,rs⟩])) (atLabel (f.label+1)) o.values := by
  have prior (r e) (eq : (atLabel f.label).regs r=some e) :
      r.get v=e.read c (pointers (g++[⟨f,word o.values 0,rs⟩])) :=
    (regs r e eq).trans (read_append _ _ (fun same => (absent_at f).1 r (eq.trans (congrArg some same)))).symm
  have new_ : pointers (g++[⟨f,word o.values 0,rs⟩]) f=word o.values 0 := pointers_new g _ (order ▸ not_before f)
  obtain ⟨_,_,_,bp,r12,r13,r14,r15,_⟩ := ret
  change word o.values 5=word w 5 at bp
  change word o.values 12=word w 12 at r12
  change word o.values 13=word w 13 at r13
  change word o.values 14=word w 14 at r14
  change word o.values 15=word w 15 at r15
  rw [args.bp] at bp
  rw [args.r12] at r12
  rw [args.r13] at r13
  rw [args.r14] at r14
  rw [args.r15] at r15
  rw [atNext]
  intro r e eq
  cases r with
  | rax => cases eq; exact new_.symm
  | rsi => cases eq
  | _ =>
    cases f <;>
      first
      | exact bp.trans (prior .rbp _ eq)
      | exact r12.trans (prior .r12 _ eq)
      | exact r12.trans (prior .rax _ eq)
      | exact r13.trans (prior .r13 _ eq)
      | exact r13.trans (prior .rax _ eq)
      | exact r14.trans (prior .r14 _ eq)
      | exact r14.trans (prior .rax _ eq)
      | exact r15.trans (prior .r15 _ eq)
      | exact r15.trans (prior .rax _ eq)
      | cases eq; first | exact bp | exact r13

theorem step_cells {c f g m} (ptr rs)
    (h : CellFacts c (pointers g) (spilled (atLabel f.label) f) m) :
    CellFacts c (pointers (g++[⟨f,ptr,rs⟩])) (atLabel (f.label+1)).cells m := by
  rw [atNext]
  intro a e eq
  have absent := absent_spilled (absent_at f) f a
  exact (h _ _ eq).trans (congrArg (BitVec.setWidth a.width)
    (read_append ptr rs (fun same => absent (eq.trans (congrArg some same)))).symm)

end ProvableZdr.Llama2c.RunState.Constructor
