import ProvableZdr.Llama2c.Main.Cleanup.FreeMotion
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng ScratchDepth.Interior Llama2c.Main.Cleanup Img

/-- Facts at one table allocation, up to its matching RET. The caller supplies
    its continuation only on the successor of that RET. -/
structure TableScope (l : Launch) (S : CallsSpec false) (c : S.Ctx)
    (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (stop : KernelState → Prop) (b : Nat) : Prop where
  walked : Walked l entry start stack
  forms : FreeUserForms l entry start stack
  ranked : RankedReturn l entry start stack S c
  returns : ∀ t rs, ¬S.exit c l.tid t rs
  safe : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → Safe l.initial x.machine l.tid l.ports
  sites : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → SiteFacts l q
  resume : ∀ {q x acc t o}, AllocatorInterior l instrs entry start stack q x → NativeReplies l entry q acc →
    Agrees instrs.lifting x → Running x l.tid t → ReturnThread image stack o t → S.post c o acc →
    ∃ v, Thread.ret image stack o = .next v ∧ ∀ i y,
      (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      IndexedToCut l .tokenizerBack stop (q++[.run i]) y.machine b

namespace TableScope
variable {l S c entry start stack stop b} (scope : TableScope l S c entry start stack stop b)

private inductive Motion (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State image) (stack : List (Frame KernelData)) (stop : KernelState → Prop) (b : Nat)
    (q : List Decision) (x : State image) (n : Nat) (acc : List (KernelState × Decision)) (d : Decision) : Prop where
  | rejected (no : Engine.step P x.machine d = .reject)
  | scheduled (tid : Tid) (kind : d = .schedule tid)
      (go : (linuxUserVM image instrs.knows).step x d = .next x [])
  | returned {y} (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (suffix : IndexedToCut l .tokenizerBack stop (q++[d]) y.machine b)
  | interior {y k} (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (next : AllocatorInterior l instrs entry start stack (q++[d]) y)
      (rank : AllocatorRank l S c stack k (replyAfter acc x.machine d) y)
      (less : k + armedCount y.machine.external < n + armedCount x.machine.external)

include scope

private theorem motion {q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : AllocatorRank l S c stack n acc x) :
    Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → Motion l S c entry start stack stop b q x n acc d := by
  obtain ⟨progress,ordinary⟩ := rank.ordinary
    (stop := fun pos z => IndexedToCut l .tokenizerBack stop pos z.machine b)
    inside log scope.ranked.native.post scope.returns (fun ag run ret post => scope.resume inside log ag run ret post)
  refine ⟨progress,fun d passive => ?_⟩
  by_cases ext : External d
  · obtain ⟨zombies,sockets⟩ := freeExternal scope.walked inside
    cases d with
    | network id event => exact .rejected (engine_network_absent id event (sockets id))
    | reapExternal pid => exact .rejected (engine_reap_noExternalZombie pid zombies)
    | trigger file answers =>
      have ag : Agrees instrs.lifting x := by
        cases rank with
        | running h _ _ _ => exact h
        | pending _ at_ _ _ => exact at_.agrees
      rcases ag.trigger_every file answers with no | ⟨_,_,_,_,_,_,_,go,spent⟩
      · exact .rejected (step_reject.mp no)
      have open_ : ¬AllocatorRetDecision l stack x (.trigger file answers) := by
        rintro ⟨_,_,_,bad,_⟩; cases bad
      exact .interior go (inside.step open_ go) (rank.expiry scope.ranked inside go) (by change _ + _ < _; omega)
    | _ => contradiction
  rcases ordinary d passive ext with rejected | ⟨tid,tag,go⟩ | ⟨y,go,effects,result⟩
  · exact .rejected rejected
  · exact .scheduled tid tag go
  rcases result with suffix | ⟨k,less,next,rank'⟩
  · exact .returned go suffix
  have same : y.machine.external.openFiles = x.machine.external.openFiles := by
    rcases effects with ⟨answers,rfl⟩ | h
    · exact freeReplyFiles scope.walked inside go
    · exact h
  exact .interior go next rank' (by simp only [armedCount,armedTimers,same,Nat.add_lt_add_iff_right]; exact less)

private theorem game {cost q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : AllocatorRank l S c stack n acc x)
    (eqn : cost = n + armedCount x.machine.external) : ToCut l stop x.machine (b+cost) := by
  induction cost using Nat.strongRecOn generalizing q x n acc with
  | ind cost ih =>
    have positive : 0 < n := by cases rank <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cost ≠ 0)
    obtain ⟨advance,next⟩ := scope.motion inside log rank
    apply ToCut.turn (scope.safe inside) advance (facts := by
      cases rank with
      | running ag run _ _ => exact StateFacts.of_running ag run
      | pending _ call _ _ =>
        exact StateFacts.of_pendingCall_reads call.pending (freeReads scope.walked inside)
          (freeCalls scope.walked inside))
    intro d passive
    cases next d passive with
    | rejected h => exact .inl (.inl h)
    | scheduled tid tag go => exact .inl (.inr ⟨tid,tag,(step_next go).1⟩)
    | returned go suffix =>
      exact .inr ⟨_,(step_next go).1,freeObserved scope.walked scope.forms inside go,suffix.game.weaken (Nat.le_add_right b k)⟩
    | interior go path rank' less =>
      have log' := log.step d
      rw [inside.physical.2] at log'
      exact .inr ⟨_,(step_next go).1,freeObserved scope.walked scope.forms inside go,
        (ih _ (eqn ▸ less) path log' rank' rfl).weaken (Nat.add_le_add_left (by omega) b)⟩

private theorem cover {q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : AllocatorRank l S c stack n acc x) :
    SitesFrom l .tokenizerBack q := by
  intro tail
  induction tail generalizing q x n acc with
  | nil => intro _; exact .inl (by simpa only [List.append_nil] using scope.sites inside)
  | cons d tail ih =>
    intro exhausted
    have rest : (Ladder.trace P l.initial ((q++[d])++tail)).ending = .exhausted := by
      simpa only [List.append_assoc,List.singleton_append] using exhausted
    have log' := log.step d
    rw [inside.physical.2] at log'
    have covered : SiteFacts l ((q++[d])++tail) ∨ ∃ front more, tail=front++more ∧
        SiteBoundary l .tokenizerBack ((q++[d])++front) := by
      cases (scope.motion inside log rank).2 d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with
      | rejected no =>
        obtain ⟨_,_,accepted,_⟩ := prefixSuccessor exhausted
        rw [inside.physical.2,no] at accepted
        cases accepted
      | scheduled tid tag go =>
        subst d
        have open_ : ¬AllocatorRetDecision l stack x (.schedule tid) := by
          rintro ⟨_,_,_,bad,_⟩; cases bad
        exact ih (inside.step open_ go) log' rank rest
      | returned go suffix => exact suffix.sites tail rest
      | interior go path rank' less => exact ih path log' rank' rest
    rcases covered with facts | ⟨front,more,rfl,boundary⟩
    · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
    · exact .inr ⟨d::front,more,rfl,by simpa only [List.append_assoc,List.singleton_append] using boundary⟩

/-- An accepted expiry spends one armed timer and keeps the allocator's native
    rank. The caller's budget starts at the RET and can be any indexed game. -/
theorem toCut {q x n acc} (inside : AllocatorInterior l instrs entry start stack q x)
    (log : NativeReplies l entry q acc) (rank : AllocatorRank l S c stack n acc x) :
    IndexedToCut l .tokenizerBack stop q x.machine (b+(n+armedCount x.machine.external)) :=
  ⟨scope.game inside log rank rfl,scope.cover inside log rank⟩

end TableScope
end ProvableZdr.Llama2c.BuildTokenizer.Machine
