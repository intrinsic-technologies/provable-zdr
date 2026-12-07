import ProvableZdr.Llama2c.Musl.Stdio.Interior

/-! Scoped native-call runner for any registered `Stdio.Interior.Closure` and
    returning `CallsSpec false` with `GenericRankedReturnLogged`.

    Generalizes `TableScope` to arbitrary library closures (`fread`, `fopen`,
    etc.) without requiring an outer `ExpiryContinuation` reserve: timer
    expiries spend one armed timer (`armedCount`) while keeping the interior
    `ScopedRank` via `ScopedRank.expiryLogged`, so strong induction on
    `n + armedCount x.machine.external` closes both `ToCut` and `SitesFrom`
    directly. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng ScratchDepth.Interior Musl.Stdio.Interior Img

/-- Facts at one closed library call, up to its matching RET. The caller
    supplies its continuation only on the successor of that RET. -/
structure GenericScope (C : Musl.Stdio.Interior.Closure) (l : Launch) (dest : Cut)
    (S : CallsSpec false) (c : S.Ctx)
    (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (stop : KernelState → Prop) (b : Nat) : Prop where
  walked : Musl.Stdio.Interior.Walked C l entry start stack
  ranked : GenericRankedReturnLogged l entry start stack S c
  returns : ∀ t rs, ¬ S.exit c l.tid t rs
  replyArmed : ∀ {q x a y}, AllocatorInterior l instrs entry start stack q x →
    (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] →
    armedCount y.machine.external ≤ armedCount x.machine.external
  observed : ∀ {q x d y}, AllocatorInterior l instrs entry start stack q x →
    (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d
  safe : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → Safe l.initial x.machine l.tid l.ports
  sites : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → SiteFacts l q
  resume : ∀ {q x acc t o}, AllocatorInterior l instrs entry start stack q x → NativeReplies l entry q acc →
    Agrees instrs.lifting x → Running x l.tid t → ReturnThread image stack o t → S.post c o acc →
    ∃ v, Thread.ret image stack o = .next v ∧ ∀ i y,
      (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      IndexedToCut l dest stop (q ++ [.run i]) y.machine b
  /-- A pending `read`/`readv` of the interior names an open descriptor. -/
  reads : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → PendingReadOpen x.machine l.tid
  /-- A pending call of the interior meets the completed-call rules. -/
  calls : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → PendingCallAllowed x.machine l.tid

namespace GenericScope
variable {C l dest S c entry start stack stop b} (scope : GenericScope C l dest S c entry start stack stop b)

private inductive Motion (l : Launch) (dest : Cut) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State image) (stack : List (Frame KernelData)) (stop : KernelState → Prop) (b : Nat)
    (q : List Decision) (x : State image) (n : Nat) (acc : List (KernelState × Decision)) (d : Decision) : Prop where
  | rejected (no : Engine.step P x.machine d = .reject)
  | scheduled (tid : Tid) (kind : d = .schedule tid)
      (go : (linuxUserVM image instrs.knows).step x d = .next x [])
  | returned {y} (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (suffix : IndexedToCut l dest stop (q ++ [d]) y.machine b)
  | interior {y k} (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (next : AllocatorInterior l instrs entry start stack (q ++ [d]) y)
      (rank : ScopedRank l S c stack k (replyAfter acc x.machine d) y)
      (less : k + armedCount y.machine.external < n + armedCount x.machine.external)

include scope

private theorem motion {q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : ScopedRank l S c stack n acc x) :
    Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → Motion l dest S c entry start stack stop b q x n acc d := by
  obtain ⟨progress, ordinary⟩ := rank.ordinary
    (stop := fun pos z => IndexedToCut l dest stop pos z.machine b)
    inside log scope.ranked.post scope.returns
    (fun _ _ go => advanceOfProductive (step_next go).1 rfl)
    (fun ag run ret post => scope.resume inside log ag run ret post)
  refine ⟨progress, fun d passive => ?_⟩
  by_cases ext : External d
  · have facts := scope.walked.callFacts inside
    cases d with
    | network id event => exact .rejected (engine_network_absent id event (facts.socketAbsent id))
    | reapExternal pid => exact .rejected (engine_reap_noExternalZombie pid facts.zombies)
    | trigger file answers =>
      have ag : Agrees instrs.lifting x := rank.agrees
      rcases ag.trigger_every file answers with no | ⟨_, _, _, _, _, _, _, go, spent⟩
      · exact .rejected (step_reject.mp no)
      have open_ : ¬ AllocatorRetDecision l stack x (.trigger file answers) := by
        rintro ⟨_, _, _, bad, _⟩; cases bad
      exact .interior go (inside.step open_ go) (rank.expiryLogged scope.ranked inside log go)
        (by change _ + _ < _; omega)
    | _ => contradiction
  rcases ordinary d passive ext with rejected | ⟨tid, tag, go⟩ | ⟨y, go, effects, result⟩
  · exact .rejected rejected
  · exact .scheduled tid tag go
  rcases result with suffix | ⟨k, less, next, rank'⟩
  · exact .returned go suffix
  have armedLe : armedCount y.machine.external ≤ armedCount x.machine.external := by
    rcases effects with ⟨answers, rfl⟩ | hfiles
    · exact scope.replyArmed inside go
    · simp only [armedCount, armedTimers, hfiles]; exact Nat.le_refl _
  exact .interior go next rank' (by omega)

private theorem game {cost q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : ScopedRank l S c stack n acc x)
    (eqn : cost = n + armedCount x.machine.external) : ToCut l stop x.machine (b + cost) := by
  induction cost using Nat.strongRecOn generalizing q x n acc with
  | ind cost ih =>
    have positive : 0 < n := rank.positive
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cost ≠ 0)
    obtain ⟨advance, next⟩ := scope.motion inside log rank
    apply ToCut.turn (scope.safe inside) advance (facts := by
      cases rank with
      | running ag run _ _ => exact StateFacts.of_running ag run
      | pending _ call _ _ =>
        exact StateFacts.of_pendingCall_reads call.pending (scope.reads inside) (scope.calls inside))
    intro d passive
    cases next d passive with
    | rejected h => exact .inl (.inl h)
    | scheduled tid tag go => exact .inl (.inr ⟨tid, tag, (step_next go).1⟩)
    | returned go suffix =>
      exact .inr ⟨_, (step_next go).1, scope.observed inside go, suffix.game.weaken (Nat.le_add_right b k)⟩
    | interior go path rank' less =>
      have log' := log.step d
      rw [inside.physical.2] at log'
      exact .inr ⟨_, (step_next go).1, scope.observed inside go,
        (ih _ (eqn ▸ less) path log' rank' rfl).weaken (Nat.add_le_add_left (by omega) b)⟩

private theorem cover {q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : ScopedRank l S c stack n acc x) :
    SitesFrom l dest q := by
  intro tail
  induction tail generalizing q x n acc with
  | nil => intro _; exact .inl (by simpa only [List.append_nil] using scope.sites inside)
  | cons d tail ih =>
    intro exhausted
    have rest : (Ladder.trace P l.initial ((q ++ [d]) ++ tail)).ending = .exhausted := by
      simpa only [List.append_assoc, List.singleton_append] using exhausted
    have log' := log.step d
    rw [inside.physical.2] at log'
    have covered : SiteFacts l ((q ++ [d]) ++ tail) ∨ ∃ front more, tail = front ++ more ∧
        SiteBoundary l dest ((q ++ [d]) ++ front) := by
      cases (scope.motion inside log rank).2 d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with
      | rejected no =>
        obtain ⟨_, _, accepted, _⟩ := prefixSuccessor exhausted
        rw [inside.physical.2, no] at accepted
        cases accepted
      | scheduled tid tag go =>
        subst d
        have open_ : ¬ AllocatorRetDecision l stack x (.schedule tid) := by
          rintro ⟨_, _, _, bad, _⟩; cases bad
        exact ih (inside.step open_ go) log' rank rest
      | returned go suffix => exact suffix.sites tail rest
      | interior go path rank' _ => exact ih path log' rank' rest
    rcases covered with facts | ⟨front, more, rfl, boundary⟩
    · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
    · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using boundary⟩

/-- An accepted expiry spends one armed timer and preserves `ScopedRank`. The
    caller's budget `b` starts at the RET and can be any indexed game. -/
theorem toCut {q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : ScopedRank l S c stack n acc x) :
    IndexedToCut l dest stop q x.machine (b + (n + armedCount x.machine.external)) :=
  ⟨scope.game inside log rank rfl, scope.cover inside log rank⟩

/-- Entry-point wrapper discharging the initial `ScopedRank` from a
    `SatisfiesCalls` budget certificate. -/
theorem ofBudget {f : Sym} {args t} {limit : Nat}
    (contract : SatisfiesCalls image f S) (sizeLe : S.size c ≤ limit)
    (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (eqn : atPrefix l entry = start.machine) :
    IndexedToCut l dest stop entry start.machine
      (b + (callsBudget image f S limit + 1 + armedCount start.machine.external)) := by
  obtain ⟨u, entered, segment⟩ := contract.budget limit c args start.machine.external sizeLe pre stack
  cases Option.some.inj (entered.symm.trans enter)
  obtain ⟨_, progress, _, initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scope.toCut (.entryState ex eqn) .start (.running ag run only (progress.callSteps _ [] _ initial))

end GenericScope

end ProvableZdr.Llama2c.BuildTokenizer.Machine
