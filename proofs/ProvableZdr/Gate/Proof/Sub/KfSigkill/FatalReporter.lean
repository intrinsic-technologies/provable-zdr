import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWindows
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # After the reporter's failed write the child neither execs nor dies in the loader
(`ReporterFinal`)

The child's walk (`ChildTrack`) passes through the reporter's write. A completed `write` (1) is not
a setup position (the arm rows are not pending, the `dup2` wrapper returns to `0x400192`, which no
`write` row of `syscallRows` does, and the post-`dup2` wrappers issue 119, 117, 302 and 59), so the
walk is in a reporter or engine row there. From those, `Changes` reaches only reporter, engine,
exit and retired phases (`Late`). In each of them a pending call is not `execve`: a reporter call
is at a `failWrappers` wrapper (1, 231, 34), an engine call obeys the numbers, and the other
phases have no pending call. No task is in `.exec` (`ChildCases.noExecPhase`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Attempt

/-- Phases from which the walk never returns to a setup row. -/
def Late : Extra.ChildTrack.Phase → Prop
  | .reporter _ | .killed | .reporterExit | .retired | .engine | .engineExit => True
  | _ => False

theorem late_step {t : Tid} {a b : Extra.ChildTrack.Phase} {e : Edge} (late : Late a)
    (ch : Extra.ChildTrack.Changes t a e b) : Late b := by
  cases a <;> cases b <;> simp_all [Late, Extra.ChildTrack.Changes]

theorem walk_snoc_inv {t : Tid} {p : Extra.ChildTrack.AttemptChannels} {start : KernelState}
    {A : List Edge} {e : Edge} {ph : Extra.ChildTrack.Phase} {s : KernelState}
    (walk : Extra.ChildTrack.Walk Extra.ChildTrack.rules t p start (A ++ [e]) ph s) :
    ∃ a, Extra.ChildTrack.Walk Extra.ChildTrack.rules t p start A a e.before ∧
      Extra.ChildTrack.Changes t a e ph ∧ s = e.after := by
  generalize hL : A ++ [e] = L at walk
  cases walk with
  | born _ => simp at hL
  | @step tail a b e' prev _ ch _ =>
    obtain ⟨rfl, last⟩ := List.append_inj' hL rfl
    cases List.cons.inj last |>.1
    exact ⟨a, prev, ch, rfl⟩

/-- A walk that is late after its prefix `A` stays late. -/
theorem late_of_prefix {t : Tid} {p : Extra.ChildTrack.AttemptChannels} {start : KernelState}
    {A : List Edge}
    (base : ∀ ph s, Extra.ChildTrack.Walk Extra.ChildTrack.rules t p start A ph s → Late ph) :
    ∀ (n : Nat) (B : List Edge), B.length = n → ∀ {ph s},
      Extra.ChildTrack.Walk Extra.ChildTrack.rules t p start (A ++ B) ph s → Late ph := by
  intro n
  induction n with
  | zero =>
    intro B len ph s walk
    rw [List.length_eq_zero_iff.mp len, List.append_nil] at walk
    exact base ph s walk
  | succ n ih =>
    intro B len ph s walk
    rcases List.eq_nil_or_concat B with rfl | ⟨B', e, rfl⟩
    · simp at len
    · rw [List.concat_eq_append, ← List.append_assoc] at walk
      obtain ⟨a, prev, ch, _⟩ := walk_snoc_inv walk
      exact late_step (ih B' (by simp at len; omega) prev) ch

theorem number_rax (ctx : Machine.ThreadContext) :
    (Engine.syscallNumber ctx).toNat = ((ctx.get .rax).setWidth 32).toNat := by
  unfold Engine.syscallNumber
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]

/-- The descriptor 5 of a setup row is the output pipe's write end, which the engine cannot hold. -/
theorem gate_of_fd5 {s : KernelState} {t : Tid} {p : Extra.ChildTrack.AttemptChannels} (mi : MachineInv s)
    (other : t ≠ pid1) (output : descriptorFile? s t 5 = some (Llama2c.pipeFile p.output 1)) :
    childExecutable s t ≠ some 4 := by
  intro engine
  have kind := mi.childFds.engine _ 5 _ other engine output
  rcases kind with «ends» | ⟨_, inline, _⟩
  · simp [ChildStdio] at «ends»
  · rcases inline with bad | bad <;> cases bad

/-- The child's completed `write` is in a reporter or engine row, so its walk is late after it. -/
theorem late_after_write {t : Tid} {p : Extra.ChildTrack.AttemptChannels} {start : KernelState}
    {A : List Edge} {x : Edge} {ph : Extra.ChildTrack.Phase} {s : KernelState}
    (mi : MachineInv x.before) (other : t ≠ pid1) {c : Call} (call : x.call = some c)
    (who : c.tid = t) (nr : c.nr = 1)
    (walk : Extra.ChildTrack.Walk Extra.ChildTrack.rules t p start (A ++ [x]) ph s) : Late ph := by
  obtain ⟨a, prev, ch, _⟩ := walk_snoc_inv walk
  have holds := prev.last
  obtain ⟨tid', cnr, cargs, cres⟩ := c
  simp only at who nr
  subst who nr
  obtain ⟨task, entry, found, saved, num⟩ : ∃ task entry, x.before.external.task? tid' = some task ∧
      ((∃ ref : KernelData.PendingSyscall x.before.external tid', ref.entry = entry ∧
          task.phase = .syscall entry) ∨ ∃ w, task.phase = .blocked entry w) ∧
      (Engine.syscallNumber entry.context).toNat = 1 := by
    cases d : x.decision with
    | reply ans =>
      obtain ⟨ref, _, n, _, _⟩ := call_reply d call
      obtain ⟨_, f, ph'⟩ := pendingSyscall_lookup ref
      exact ⟨_, _, f, .inl ⟨ref, rfl, ph'⟩, n.symm⟩
    | resume t' ans =>
      obtain ⟨w', task, entry, wt, f, bl, n, _, _⟩ := call_resume d call
      simp only at w'
      subst w'
      exact ⟨task, entry, f, .inr ⟨wt, bl⟩, n.symm⟩
    | _ => simp [Edge.call, d] at call
  obtain ⟨r, resumable, rp, rpc, rctx⟩ : ∃ r, Extra.taskResume? x.before tid' = some r ∧
      r.pending = true ∧ r.pc = entry.returnPoint.rip.toNat ∧ r.ctx = entry.context := by
    refine ⟨⟨true, entry.returnPoint.rip.toNat, entry.context⟩, ?_, rfl, rfl, rfl⟩
    rcases saved with ⟨_, _, ph'⟩ | ⟨w, ph'⟩ <;> simp [Extra.taskResume?, found, ph']
  cases a with
  | setup k =>
    have pos := holds.1.1 r resumable
    rcases pos with ⟨bad, _⟩ | ⟨_, k', _, pc, _⟩ | ⟨_, region⟩
    · rw [rp] at bad; cases bad
    · have gate := gate_of_fd5 mi other (holds.2 r resumable).2.2.2.2.1
      have wrapper : ChildWrapperEntry entry := by
        rcases saved with ⟨ref, refEntry, ph'⟩ | ⟨w, ph'⟩
        · rw [← refEntry]; exact mi.childCalls.gate.pending tid' other ref gate
        · exact mi.childCalls.gate.waiting tid' task entry other found (.inl ⟨w, ph'⟩) gate
      obtain ⟨pc0, rip, row⟩ := wrapper.row
      have at0 : pc0.toNat = 0x400190 := by
        have e1 := congrArg BitVec.toNat rip
        rw [show BitVec.add pc0 2 = pc0 + 2 from rfl, BitVec.toNat_add,
          show (2 : BitVec 64).toNat = 2 from rfl] at e1
        have lt := pc0.isLt
        rw [rpc] at pc
        omega
      rw [at0, num] at row
      exact absurd row (by decide)
    · rcases region with ⟨bad, _⟩ | ⟨wr, mem, ret, _, _, ⟨bad, _⟩ | ⟨_, _, rax⟩⟩
      · rw [rp] at bad; cases bad
      · rw [rp] at bad; cases bad
      · rw [rctx, ← number_rax, num] at rax
        exact absurd rax.symm ((by decide : ∀ w ∈ Extra.postWrappers, w.nr ≠ 1) wr mem)
  | reporter j => exact late_step (show Late (.reporter j) from True.intro) ch
  | engine => exact late_step (show Late .engine from True.intro) ch
  | engineExit | loaderDeath | killed | reporterExit =>
    have none : Extra.taskResume? x.before tid' = none := holds.2
    rw [none] at resumable; cases resumable
  | retired =>
    have gone : x.before.external.task? tid' = none := holds.2
    rw [gone] at found; cases found

/-- Identify the physical birth, status pipe and live history of the selected child at a suffix edge. -/
theorem walkSource_at {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    {k : Nat} {x : Edge} (at_ : suffix[k]? = some x) {task : Task}
    (found : x.before.external.task? tid = some task) :
    ∃ pre p ph v, Invariant installed (pre ++ fork :: suffix.take k) x.before v ∧
      SourceFacts (pre ++ fork :: suffix.take k) x.before ∧ Extra.ChildTrack.Birth pre fork tid p ∧
      (∀ n ≤ (suffix.take k).length, outstandingChild ((pre ++ [fork]) ++ (suffix.take k).take n) = some tid) ∧
      Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p fork.after (suffix.take k) ph x.before ∧
      q.pipes[2]? = some p.status := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_, _, _, laterFork, activeAt, _, pipesAt⟩ := Launch.attempt_fork_window installed ⟨h, none⟩ valid hsq index
    split call who nr result (by omega)
  obtain ⟨base, rest, hist, baseDef, _, empty⟩ := site inv index split call who nr result (by omega)
  have hx := split_at hist at_
  obtain ⟨⟨v, invX⟩, srcX, _⟩ := facts_at inv src hx
  obtain ⟨pre', f', tail', p, ph, cut, birth, live, walk⟩ :=
    Extra.ChildTrack.incarnation srcX.extra.childTrack invX.endpoint.refined.lifetime.domain other found
  -- the incarnation is this fork
  have kLe : k ≤ suffix.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1
  have baseLen : base.length = q.beginAt + 1 := by
    have length := congrArg List.length split
    change ((h.take (q.finishAt.getD h.length + 1)).drop (q.beginAt + 1)).length = _ at length
    rw [baseDef,List.length_take]
    simp only [List.length_drop,List.length_append,List.length_cons] at length
    omega
  have prefixTake : h.take (q.beginAt + 1 + prior.length + 1) = (base ++ prior) ++ [fork] := by
    have eq : h = ((base ++ prior) ++ [fork]) ++ (suffix ++ rest) := by simpa using hist
    rw [show q.beginAt + 1 + prior.length + 1 = ((base ++ prior) ++ [fork]).length by simp [baseLen,Nat.add_assoc],eq,List.take_left]
  obtain ⟨act,_⟩ := activeAt (prior.length + 1) (by have := (List.getElem?_eq_some_iff.mp at_).1; omega)
  rw [←Nat.add_assoc,prefixTake] at act
  obtain ⟨q0,slot,channels,_⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero,prefixTake] at slot
  have statusAt (p : Extra.ChildTrack.AttemptChannels) (born : Extra.ChildTrack.Birth (base ++ prior) fork tid p) :
      q.pipes[2]? = some p.status := by
    obtain ⟨q1,active1,row1,_,_,_,status1⟩ := born.2.2.2.2.1
    cases Option.some.inj (act.symm.trans active1)
    cases Option.some.inj (slot.symm.trans row1)
    rw [←channels]
    exact status1
  generalize hB : base ++ prior = B at cut empty
  have lenCut := congrArg List.length cut
  simp only [List.length_append, List.length_cons, List.length_take, Nat.min_eq_left kLe] at lenCut
  have same : pre' = B ∧ f' = fork ∧ tail' = suffix.take k := by
    rcases Nat.lt_trichotomy pre'.length B.length with lt | eq | gt
    · exfalso
      obtain ⟨d, hd⟩ : ∃ d, B.length - pre'.length = d + 1 := ⟨B.length - pre'.length - 1, by omega⟩
      have t1 := congrArg (List.take B.length) cut
      rw [List.take_left, List.take_append, List.take_of_length_le (by omega), hd,
        List.take_succ_cons] at t1
      have front : (pre' ++ [f']) ++ tail'.take (B.length - pre'.length - 1) = B := by
        rw [show B.length - pre'.length - 1 = d by omega, t1]
        simp
      have bad := live (B.length - pre'.length - 1) (by omega)
      rw [front, empty] at bad
      cases bad
    · obtain ⟨l, r⟩ := List.append_inj cut.symm eq
      obtain ⟨hf, ht⟩ := List.cons.inj r
      exact ⟨l, hf, ht⟩
    · exfalso
      obtain ⟨_, _, ⟨args, fcall⟩, _⟩ := birth
      have pos : (B ++ fork :: suffix.take k)[pre'.length]? = some f' := by rw [cut]; simp
      rw [List.getElem?_append_right (by omega)] at pos
      obtain ⟨d, hd⟩ : ∃ d, pre'.length - B.length = d + 1 := ⟨pre'.length - B.length - 1, by omega⟩
      rw [hd, List.getElem?_cons_succ] at pos
      have inSuffix : f' ∈ suffix := List.mem_of_mem_take (List.mem_of_getElem? pos)
      exact laterFork f' inSuffix _ _ fcall rfl rfl rfl
  obtain ⟨rfl, rfl, rfl⟩ := same
  rw [←hB] at birth live
  exact ⟨_,p,ph,v,invX,srcX,birth,live,walk,statusAt p birth⟩

/-- The walk of a present child at a suffix edge is the walk of this fork over the earlier suffix
(the identification of FatalSite's `gate_at`). -/
theorem walk_at {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    {k : Nat} {x : Edge} (at_ : suffix[k]? = some x) {task : Task}
    (found : x.before.external.task? tid = some task) :
    ∃ p ph, Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p fork.after (suffix.take k) ph x.before := by
  obtain ⟨_,p,ph,_,_,_,_,_,walk,_⟩ := walkSource_at inv src index child split call who nr result at_ found
  exact ⟨p,ph,walk⟩

/-- A pending call of a late child is not `execve`. -/
theorem no_execve_late {s : KernelState} {tid : Tid} {p : Extra.ChildTrack.AttemptChannels}
    {start : KernelState} {tail : List Edge} {ph : Extra.ChildTrack.Phase} (mi : MachineInv s)
    (other : tid ≠ pid1)
    (walk : Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p start tail ph s) (late : Late ph) :
    ∀ pend : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some pend →
      Engine.syscallNumber pend.entry.context ≠ 59 := by
  intro pend _ n59
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup pend
  have resumable : Extra.taskResume? s tid =
      some ⟨true, pend.entry.returnPoint.rip.toNat, pend.entry.context⟩ := by
    simp [Extra.taskResume?, found, phase]
  have holds := walk.last
  have num : (Engine.syscallNumber pend.entry.context).toNat = 59 := by rw [n59]; rfl
  cases ph with
  | reporter j =>
    rcases holds.1.1.1 _ resumable with ⟨bad, _⟩ | ⟨wr, mem, ret, _, _, ⟨bad, _⟩ | ⟨_, _, rax⟩⟩
    · cases bad
    · cases bad
    · simp only at rax
      rw [← number_rax, num] at rax
      exact absurd rax.symm ((by decide : ∀ w ∈ Extra.failWrappers, w.nr ≠ 59) wr mem)
  | engine =>
    have allowed := (mi.childCalls.engine.pending tid other pend holds.2).1.allowed
    rw [num] at allowed
    exact absurd allowed (by decide)
  | engineExit | killed | reporterExit =>
    have none : Extra.taskResume? s tid = none := holds.2
    rw [none] at resumable; cases resumable
  | retired =>
    have gone : s.external.task? tid = none := holds.2
    rw [gone] at found; cases found
  | setup _ | loaderDeath => exact late.elim

/-- No pending `execve` and no `.exec` phase: no exec. -/
theorem not_executed_of {tid : Tid} {y : Edge}
    (noExecPh : ∀ t, y.before.external.task? tid = some t → t.phase ≠ .exec)
    (no59 : ∀ pend : KernelData.PendingSyscall y.before.external tid,
      y.before.external.pendingSyscall? tid = some pend → Engine.syscallNumber pend.entry.context ≠ 59) :
    executed y tid = false := by
  obtain ⟨before, d, after, events⟩ := y
  cases d with
  | reply a =>
    simp only [executed, Id.run]
    split
    · rfl
    · cases ht : before.external.task? tid with
      | none => simp <;> rfl
      | some t =>
        have ne := noExecPh t ht
        cases hp : before.external.pendingSyscall? tid with
        | none => simp [ne, hp] <;> rfl
        | some pend =>
          have n : ¬ Engine.syscallNumber pend.entry.context = 59#64 := no59 pend hp
          simp [ne, hp, n] <;> rfl
  | _ => simp [executed, Id.run] <;> rfl

/-- The call of a reporter outcome is the child's `write`. -/
theorem obs_call {tid : Tid} {status : PipeId} {x : Edge}
    (obs : preExecObservation tid status x = some .reporterBlocked) :
    ∃ c, x.call = some c ∧ c.tid = tid ∧ c.nr = 1 := by
  unfold preExecObservation at obs
  cases ex : executed x tid
  · simp only [ex, Bool.false_eq_true, ↓reduceIte] at obs
    cases hc : x.call with
    | none => simp [hc] at obs
    | some c =>
      by_cases who : c.tid = tid
      · by_cases n : c.nr = 1
        · exact ⟨c, rfl, who, n⟩
        · simp [hc, who, n, guard] at obs <;> cases obs
      · simp [hc, who, guard] at obs <;> cases obs
  · simp [ex] at obs

/-- `ReporterFinal`. -/
theorem reporterFinal : ReporterFinal := by
  intro h s w idx q tid status prior fork suffix c inv src index emitted child pipe split call who nr
    result i j x y atI obs ij atJ
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  obtain ⟨base, rest, hist, _, _, _⟩ := site inv index split call who nr result (by omega)
  obtain ⟨_, srcY, _⟩ := facts_at inv src (split_at hist atJ)
  obtain ⟨_, srcX, _⟩ := facts_at inv src (split_at hist atI)
  obtain ⟨cx, callX, whoX, nrX⟩ := obs_call obs
  cases found : y.before.external.task? tid with
  | none =>
    have noTask : ∀ t, y.before.external.task? tid = some t → t.phase ≠ .exec := by
      intro t ht; rw [found] at ht; cases ht
    have no59 : ∀ pend : KernelData.PendingSyscall y.before.external tid,
        y.before.external.pendingSyscall? tid = some pend → Engine.syscallNumber pend.entry.context ≠ 59 := by
      intro pend _
      obtain ⟨_, f, _⟩ := pendingSyscall_lookup pend
      rw [found] at f; cases f
    refine ⟨not_executed_of noTask no59, ?_⟩
    rintro ⟨answers, pend, file, _, hp, n59, _⟩
    exact no59 pend hp n59
  | some task =>
    obtain ⟨p, ph, walk⟩ := walk_at inv src index child split call who nr result atJ found
    have decomp : suffix.take j = (suffix.take i ++ [x]) ++ (suffix.drop (i + 1)).take (j - (i + 1)) := by
      conv => lhs; rw [show j = (i + 1) + (j - (i + 1)) by omega]
      rw [List.take_add, List.take_add_one, atI]
      rfl
    rw [decomp] at walk
    have late := late_of_prefix (fun ph' s' w' => late_after_write srcX.machine other callX whoX nrX w')
      _ _ rfl walk
    have no59 := no_execve_late srcY.machine other walk late
    have noExecPh : ∀ t, y.before.external.task? tid = some t → t.phase ≠ .exec :=
      fun t ht => ChildCases.noExecPhase srcY.machine ht
    refine ⟨not_executed_of noExecPh no59, ?_⟩
    rintro ⟨answers, pend, file, _, hp, n59, _⟩
    exact no59 pend hp n59

end ProvableZdr.Gate.Proof.KfSigkill
