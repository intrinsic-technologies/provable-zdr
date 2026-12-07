import ProvableZdr.Llama2c.Main.Cleanup.FreeMotion

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.CallLegs Mallocng

variable {l : Launch} {S : CallsSpec false} {c : S.Ctx} {entry : List Decision} {start : State Img.image}
  {stack : List (Frame KernelData)} {dest : Cut} {stop : KernelState → Prop} {b : Nat}
  {I : List Decision → State Img.image → Prop} {F : CallerFrame l Img.instrs stop}

/-- At the first matching hardware RET, transfer the physical successor and exact
    reply log to the caller. An invocation can revisit its own public entry on
    schedules and expiries, where the caller supplies the corresponding site facts. -/
structure AllocatorScope (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision) (start : State Img.image)
    (stack : List (Frame KernelData)) (dest : Cut) (stop : KernelState → Prop) (b : Nat)
    (I : List Decision → State Img.image → Prop) (F : CallerFrame l Img.instrs stop) : Prop where
  held : ∀ {now x}, I now x → F.holds x
  keep : ∀ {now x d y}, AllocatorInterior l Img.instrs entry start stack now x → I now x → ¬stop x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] → AllocatorInterior l Img.instrs entry start stack (now++[d]) y → I (now++[d]) y
  observe : ∀ {now x d y}, AllocatorInterior l Img.instrs entry start stack now x →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] → Observed l x.machine d
  sites : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → I now x → SiteFacts l now
  boundary : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → I now x → stop x.machine → SitesFrom l dest now
  ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c
  returns : ∀ u rs, ¬S.exit c l.tid u rs
  resume : ∀ {now x acc u o}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    NativeReplies l entry now acc → Agrees Img.instrs.lifting x → Running x l.tid u →
    ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
      ∀ i y, ¬stop x.machine → (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
        Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
        IndexedToCut l dest stop (now++[.run i]) y.machine b

private theorem AllocatorScope.motion (f : AllocatorScope l S c entry start stack dest stop b I F)
    {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x) (held : I now x)
    (before : ¬stop x.machine) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → ¬External d → AllocatorMove l S c entry start stack
      (fun pos y => IndexedToCut l dest stop pos y.machine b) now x n acc d := by
  apply rank.ordinary inside log f.ranked.native.post f.returns
  intro u o ag run ret post
  obtain ⟨v,pop,cont⟩ := f.resume inside held log ag run ret post
  exact ⟨v,pop,fun i y go => cont i y before go⟩

private theorem AllocatorScope.game (f : AllocatorScope l S c entry start stack dest stop b I F)
    (room : F.expiryBudget≤b) {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (held : I now x) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    ToCut l stop x.machine (b+n) := by
  induction n using Nat.strongRecOn generalizing now x acc with
  | ind n ih =>
    by_cases before : stop x.machine
    · exact .finish before
    have facts : StateFacts x.machine l.tid := by
      cases rank with
      | running ag run _ _ => exact StateFacts.of_running ag run
      | pending _ call _ _ => exact F.pendingFacts (f.held held) before call.pending
    have motion := f.motion inside held before log rank
    have pos : 0<n := by cases rank <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    apply ToCut.turn (b:=b+k) (F.safe (f.held held)) motion.1 (facts := facts)
    intro d passive
    by_cases ext : External d
    · exact F.environment (f.held held) ext (by omega)
    rcases motion.2 d passive ext with rejected|⟨tid,rfl,sched⟩|⟨y,go,_,back|⟨j,lt,inside',rank'⟩⟩
    · exact .inl (.inl rejected)
    · exact .inl (.inr ⟨tid,rfl,(step_next sched).1⟩)
    · exact .inr ⟨_,(step_next go).1,f.observe inside go,back.game.weaken (by omega)⟩
    · have log' := log.step d
      rw [inside.physical.2] at log'
      exact .inr ⟨_,(step_next go).1,f.observe inside go,
        (ih j lt inside' (f.keep inside held before go inside') log' rank').weaken (by omega)⟩

private theorem AllocatorScope.cover (f : AllocatorScope l S c entry start stack dest stop b I F)
    {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (held : I now x) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    SitesFrom l dest now := by
  intro tail
  induction tail generalizing now x n acc with
  | nil =>
    intro exhausted
    by_cases done_ : stop x.machine
    · exact f.boundary inside held done_ [] exhausted
    · exact .inl (by simpa only [List.append_nil] using f.sites inside held)
  | cons d tail ih =>
    intro exhausted
    by_cases before : stop x.machine
    · exact f.boundary inside held before (d::tail) exhausted
    have move : Engine.step P x.machine d=.reject ∨ ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧
        (SitesFrom l dest (now++[d]) ∨ ∃ k, AllocatorInterior l Img.instrs entry start stack (now++[d]) y ∧
            AllocatorRank l S c stack k (replyAfter acc x.machine d) y) := by
      by_cases ext : External d
      · rcases F.quiet (f.held held) ext with rejected|⟨file,a,y,rfl,go,_⟩
        · exact .inl rejected
        have live : ¬AllocatorRetDecision l stack x (.trigger file a) := by rintro ⟨_,_,_,bad,_⟩; cases bad
        exact .inr ⟨_,go,.inr ⟨n,inside.step live go,rank.expiry f.ranked inside go⟩⟩
      rcases (f.motion inside held before log rank).2 d (passive_of_exhausted P l.initial _ exhausted d (by simp)) ext with rejected|⟨tid,rfl,sched⟩|⟨y,go,_,back|⟨k,_,inside',rank'⟩⟩
      · exact .inl rejected
      · have live : ¬AllocatorRetDecision l stack x (.schedule tid) := by rintro ⟨_,_,_,bad,_⟩; cases bad
        exact .inr ⟨_,sched,.inr ⟨n,inside.step live sched,rank⟩⟩
      · exact .inr ⟨_,go,.inl back.sites⟩
      · exact .inr ⟨_,go,.inr ⟨k,inside',rank'⟩⟩
    rcases move with rejected|⟨y,go,more⟩
    · obtain ⟨_,_,accepted,_⟩ := prefixSuccessor exhausted
      rw [inside.physical.2,rejected] at accepted
      cases accepted
    have restEx : (Ladder.trace P l.initial ((now++[d])++tail)).ending=.exhausted := by
      simpa only [List.append_assoc,List.singleton_append] using exhausted
    have rest : SiteFacts l ((now++[d])++tail) ∨ ∃ front rest, tail=front++rest ∧ SiteBoundary l dest ((now++[d])++front) := by
      rcases more with hand|⟨k,inside',rank'⟩
      · exact hand tail restEx
      · have log' := log.step d
        rw [inside.physical.2] at log'
        exact ih inside' (f.keep inside held before go inside') log' rank' restEx
    rcases rest with facts|⟨front,rest,rfl,boundary⟩
    · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
    · exact .inr ⟨d::front,rest,rfl,by simpa only [List.append_assoc,List.singleton_append] using boundary⟩

theorem AllocatorScope.toCut (f : AllocatorScope l S c entry start stack dest stop b I F)
    {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (held : I now x) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x)
    (room : F.expiryBudget≤b) : IndexedToCut l dest stop now x.machine (b+n) :=
  ⟨f.game room inside held log rank,f.cover inside held log rank⟩

end ProvableZdr.Llama2c.Main.Cleanup
