import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup Census

/-- Replay the first recorded PID-1 instructions across intervening kernel decisions, on a
prefix-closed history predicate `Q` that gives the machine invariant at the source of each edge.
The state assertions depend only on the thread's saved context. -/
theorem context_on_trace_when {n : Nat} (pc : Nat → BitVec 64) (tag : Nat → Machine.ThreadContext → Prop)
    (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (machine : ∀ {g : List Edge} {e : Edge}, Q (g ++ [e]) → MachineInv e.before)
    (kept : Receive.Pid1VisibleKept)
    (run : ∀ (j : Fin n) {h s w i u es}, Q h → Invariant installed h s w → Control.selected s →
      s.RIP = pc j → tag j (Machine.ThreadContext.capture s) →
      Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ tag (j.val+1) (Machine.ThreadContext.capture u))
    {a body s w pre} (path : DispatcherPath a body s) (q : Q (pre ++ body))
    (inv : Invariant installed (pre ++ body) s w) (k : Nat) {ctx}
    (seen : Control.scrubContext a = some ctx) (valid : tag k ctx)
    (size : k + (body.filterMap parentInstruction).length = n)
    (trace : ∀ j, k + j < n → (body.filterMap parentInstruction)[j]? = some (pc (k+j))) :
    ∃ final, Control.scrubContext s = some final ∧ tag n final := by
  induction path generalizing pre k ctx with
  | nil =>
    have eq : k = n := by simpa using size
    exact ⟨ctx,seen,eq ▸ valid⟩
  | @cons a d u es tail s step _ path ih =>
    let e := Edge.mk a d u es
    have later : Invariant installed ((pre ++ [e]) ++ tail) s w := by simpa [e] using inv
    have qLater : Q ((pre ++ [e]) ++ tail) := by simpa [e] using q
    have qEdge : Q (pre ++ [e]) := trunc qLater
    have qPre : Q pre := trunc qEdge
    have mi : MachineInv a := machine qEdge
    obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [e])
    have src : Invariant installed pre a v := by simpa [e] using archive
    change ∀ j, k + j < n → ((e :: tail).filterMap parentInstruction)[j]? = some (pc (k+j)) at trace
    change k + ((e :: tail).filterMap parentInstruction).length = n at size
    cases rec : parentInstruction e with
    | none =>
      exact ih qLater later k (idle_keeps_scrub kept src mi step rec seen) valid
        (by simpa [List.filterMap_cons,rec] using size)
        (fun j lt => by simpa [List.filterMap_cons,rec] using trace j lt)
    | some p =>
      simp [rec] at size
      obtain ⟨i,decision,on,ip⟩ := parentInstruction_source rec
      change d = .run i at decision
      subst d
      have head : p = pc k := Option.some.inj (by simpa [List.filterMap_cons,rec] using trace 0 (by omega))
      have cap := Option.some.inj ((Control.activeContext on.1 on.2).symm.trans seen)
      obtain ⟨next,newTag⟩ := run ⟨k,by omega⟩ qPre src on (ip.trans head) (cap ▸ valid) step
      apply ih qLater later (k+1) (Control.activeContext next.1 next.2) newTag (by omega)
      intro j lt
      simpa [List.filterMap_cons,rec,Nat.add_assoc,Nat.add_comm 1 j] using trace (j+1) (by omega)

/-- Replay the first recorded PID-1 instructions across intervening kernel
decisions. The state assertions depend only on the thread's saved context. -/
theorem context_on_trace {n : Nat} (pc : Nat → BitVec 64) (tag : Nat → Machine.ThreadContext → Prop)
    (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    (run : ∀ (j : Fin n) {h s w i u es}, Invariant installed h s w → Control.selected s →
      s.RIP = pc j → tag j (Machine.ThreadContext.capture s) →
      Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ tag (j.val+1) (Machine.ThreadContext.capture u))
    {a body s w pre} (path : DispatcherPath a body s)
    (inv : Invariant installed (pre ++ body) s w) (k : Nat) {ctx}
    (seen : Control.scrubContext a = some ctx) (valid : tag k ctx)
    (size : k + (body.filterMap parentInstruction).length = n)
    (trace : ∀ j, k + j < n → (body.filterMap parentInstruction)[j]? = some (pc (k+j))) :
    ∃ final, Control.scrubContext s = some final ∧ tag n final := by
  have all : ∀ x ∈ pre ++ body, MachineInv x.before := by
    intro x mem
    obtain ⟨front, back, split⟩ := List.append_of_mem mem
    obtain ⟨v, before⟩ := inv.prefix front.length x (by simp [split])
    have prior : Invariant installed front x.before v := by rw [split] at before; simpa using before
    exact machine prior
  exact context_on_trace_when pc tag (fun g => ∀ x ∈ g, MachineInv x.before)
    (fun q x mem => q x (List.mem_append_left _ mem))
    (fun q => q _ (List.mem_append_right _ (List.mem_singleton_self _))) kept
    (fun j _ _ _ _ _ _ _ inv sel ip tag step => run j inv sel ip tag step)
    path all inv k seen valid size trace

end ProvableZdr.Gate.Proof
