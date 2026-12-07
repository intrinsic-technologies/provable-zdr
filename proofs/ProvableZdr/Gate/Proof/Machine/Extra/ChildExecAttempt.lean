import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The tracked fork cannot be before the child-free cut or after the
attempt's fork in a suffix with no completed PID-1 fork. -/
private theorem match_fork {pre front : List Edge} {f g : Edge} {tail rest : List Edge} {tid p}
    (cut : pre ++ f :: tail = front ++ g :: rest) (birth : Birth pre f tid p)
    (live : ∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid)
    (empty : outstandingChild front = none)
    (noFork : ∀ x ∈ rest, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    pre = front ∧ f = g := by
  rcases List.append_eq_append_iff.mp cut with ⟨xs,frontAt,body⟩ | ⟨xs,preAt,body⟩
  · cases xs with
    | nil => exact ⟨by simpa using frontAt.symm,(List.cons.inj body).1⟩
    | cons x xs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj body
      have atCut := live xs.length (by simp)
      change outstandingChild ((pre ++ [f]) ++ (xs ++ g :: rest).take xs.length) = some tid at atCut
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.append_assoc,
        List.singleton_append,←frontAt,empty] at atCut
      contradiction
  · cases xs with
    | nil => exact ⟨by simpa using preAt,(List.cons.inj body.symm).1⟩
    | cons x xs =>
      obtain ⟨_,rfl⟩ := List.cons.inj body
      obtain ⟨args,call⟩ := birth.2.2.1
      exact (noFork f (by simp) _ _ call rfl rfl rfl).elim

/-- The projected run takes both endpoint IDs from the attempt's pipe array,
including on a projection cut short by a parent deadline. -/
private theorem projection_pipes {tr : Trace} {q : Spec.Gate.Attempt} {run : ChildRun}
    (proj : childProjection tr q = some run) :
    q.pipes[0]? = some run.source ∧ q.pipes[1]? = some run.sink := by
  cases child : q.child with
  | none => simp [childProjection,child] at proj
  | some tid =>
    cases input : q.pipes[0]? with
    | none => simp [childProjection,child,input] at proj
    | some a =>
      cases output : q.pipes[1]? with
      | none => simp [childProjection,child,input,output] at proj
      | some b =>
        simp only [childProjection,child,input,output,Option.bind_eq_bind,Option.bind_some] at proj
        split at proj
        · by_cases deadline : (deadlinePrefix tid (attemptEdges tr q)).isSome
          · simp only [guard,deadline,↓reduceIte,Option.pure_def,Option.bind_some,Option.some.injEq] at proj
            cases proj
            exact ⟨rfl,rfl⟩
          · simp [guard,deadline] at proj
            cases proj
        · cases proj
          exact ⟨rfl,rfl⟩

/-- Fork and setup walk for this particular projection's final monitor entry. -/
def MatchedFork (h : List Edge) (s : KernelState) (idx : Nat) (run : ChildRun) : Prop :=
  ∃ pre f tail p, h = pre ++ f :: tail ∧ Birth pre f run.tid p ∧
    p.attempt = idx ∧ p.input = run.source ∧ p.output = run.sink ∧
    Walk rules run.tid p f.after tail (.setup 3) s

/-- The descriptor identities at the selected exec are exactly the projected
source and sink of the final monitor entry, even if the TID had an earlier
incarnation. The fork witness and all three stdio slots come from one walk. -/
theorem channels_at_projected_exec {tr : Trace} {q : Spec.Gate.Attempt} {idx n k : Nat} {run : ChildRun}
    {base prior : List Edge} {f : Edge} {suffix : List Edge} {c : Call} {s w answers u es}
    (inv : Invariant installed (((base ++ prior) ++ [f]) ++ suffix.take k) s w)
    (mi : MachineInv s) (old : ChildTrack rules (((base ++ prior) ++ [f]) ++ suffix.take k) s)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ j < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take j)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q) (projection : childProjection tr q = some run)
    (window : attemptEdges tr q = prior ++ f :: suffix) (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n))
    (call : f.call = some c) (who : c.tid = pid1)
    (fork : c.nr = 57) (result : c.result = some (Int.ofNat run.tid.val)) (positive : 0 < run.tid.val)
    (atExec : suffix[k]? = some ⟨s,.reply answers,u,es⟩)
    (hit : executed ⟨s,.reply answers,u,es⟩ run.tid = true) (step : Engine.step P s (.reply answers) = .next u es) :
    descriptorFile? u run.tid 0 = some (Llama2c.pipeFile run.source 0) ∧
    descriptorFile? u run.tid 1 = some (Llama2c.pipeFile run.sink 1) ∧
    descriptorFile? u run.tid 2 = some (Llama2c.pipeFile run.sink 1) ∧
    MatchedFork (((base ++ prior) ++ [f]) ++ suffix.take k) s idx run := by
  obtain ⟨pre,g,tail,p,cut,birth,live,walk,fi,fo,fe⟩ := channels_at_exec inv mi old hit step
  obtain ⟨priorForks,_,_,noFork,activeAt,_,pipesAt⟩ :=
    Launch.attempt_fork_window installed tr valid quiet index window call who fork result positive
  have start : AttemptBeginNoChild base := by
    rw [baseAt,endAt]
    exact Launch.attempt_begin_no_child installed tr valid quiet index (by rw [window]; simp)
  have empty := ChildPremises.outstanding_none_before_fork base prior start priorForks
  have eq : pre ++ g :: tail = (base ++ prior) ++ f :: suffix.take k := by simpa [List.append_assoc] using cut.symm
  obtain ⟨rfl,rfl⟩ := match_fork eq birth live empty (fun _ mem => noFork _ (List.mem_of_mem_take mem))
  obtain ⟨q0,active,record,_,input,output,_⟩ := birth.2.2.2.2.1
  have atFork := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
    ProvableZdr.Gate.Proof.Extra.ChildTrack.take_after_fork) window endAt baseAt hist (k := 0) (Nat.zero_le _)
  simp only [Nat.add_zero,List.take_zero,List.append_nil] at atFork
  have lt := (List.getElem?_eq_some_iff.mp atExec).1
  have atIdx := (activeAt (prior.length + 1) (by omega)).1
  rw [← Nat.add_assoc,atFork,active] at atIdx
  cases Option.some.inj atIdx
  obtain ⟨after,lookup,pipes,_⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero,atFork] at lookup
  cases Option.some.inj (record.symm.trans lookup)
  obtain ⟨i,o⟩ := projection_pipes projection
  rw [pipes,i] at input
  rw [pipes,o] at output
  have iEq := (Option.some.inj input).symm
  have oEq := (Option.some.inj output).symm
  exact ⟨iEq ▸ fi,oEq ▸ fo,oEq ▸ fe,_,_,_,_,cut,birth,rfl,iEq,oEq,walk⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
