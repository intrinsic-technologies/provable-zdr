import ProvableZdr.Llama2c.Main.Cleanup.AllocatorScope

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.CallLegs Mallocng

variable {l : Launch} {S : CallsSpec false} {c : S.Ctx} {entry : List Decision} {start : State Img.image}
  {stack : List (Frame KernelData)} {dest : Cut} {stop : KernelState → Prop} {b : Nat}
  {I : List Decision → State Img.image → Prop}

/-- At the first matching hardware RET, transfer the physical successor and exact
    reply log to the caller. An invocation can revisit its own public entry on
    schedules and expiries, where the caller supplies the corresponding site facts. -/
structure ScopeWithResources (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision) (start : State Img.image)
    (stack : List (Frame KernelData)) (dest : Cut) (stop : KernelState → Prop) (b : Nat)
    (I : List Decision → State Img.image → Prop) : Prop where
  safe : ∀ {now x}, I now x → Spec.Llama2c.Safe l.initial x.machine l.tid l.ports
  keep : ∀ {now x d y}, AllocatorInterior l Img.instrs entry start stack now x → I now x → ¬stop x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] → AllocatorInterior l Img.instrs entry start stack (now++[d]) y → I (now++[d]) y
  observe : ∀ {now x d y}, AllocatorInterior l Img.instrs entry start stack now x →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] → Observed l x.machine d
  sites : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → I now x → SiteFacts l now
  boundary : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → I now x → stop x.machine → SitesFrom l dest now
  externalStep : ∀ {now x n acc d}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    NativeReplies l entry now acc → AllocatorRank l S c stack n acc x → External d →
    Engine.step P x.machine d = .reject ∨ ∃ f a y, d = .trigger f a ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] ∧
      ExpiryContinuation l stop y.machine (b+n) ∧
      AllocatorInterior l Img.instrs entry start stack (now++[d]) y ∧
      NativeReplies l entry (now++[d]) acc ∧ AllocatorRank l S c stack n acc y
  ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c
  returns : ∀ u rs, ¬S.exit c l.tid u rs
  resume : ∀ {now x acc u o}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    NativeReplies l entry now acc → Agrees Img.instrs.lifting x → Running x l.tid u →
    ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
      ∀ i y, ¬stop x.machine → (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
        Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
        IndexedToCut l dest stop (now++[.run i]) y.machine b
  /-- A pending `read`/`readv` of the interior names an open descriptor. -/
  reads : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → PendingReadOpen x.machine l.tid
  /-- A pending call of the interior meets the completed-call rules. -/
  calls : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x →
    PendingCallAllowed x.machine l.tid

private theorem ScopeWithResources.motion (f : ScopeWithResources l S c entry start stack dest stop b I)
    {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x) (held : I now x)
    (before : ¬stop x.machine) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → ¬External d → AllocatorMove l S c entry start stack
      (fun pos y => IndexedToCut l dest stop pos y.machine b) now x n acc d := by
  apply rank.ordinary inside log f.ranked.native.post f.returns
  intro u o ag run ret post
  obtain ⟨v,pop,cont⟩ := f.resume inside held log ag run ret post
  exact ⟨v,pop,fun i y go => cont i y before go⟩

private theorem ScopeWithResources.game (f : ScopeWithResources l S c entry start stack dest stop b I)
    {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (held : I now x) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    ToCut l stop x.machine (b+n+1) := by
  induction n using Nat.strongRecOn generalizing now x acc with
  | ind n ih =>
    by_cases before : stop x.machine
    · exact .finish before
    have motion := f.motion inside held before log rank
    have facts : StateFacts x.machine l.tid := by
      cases rank with
      | running ag run _ _ => exact StateFacts.of_running ag run
      | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending (f.reads inside) (f.calls inside)
    have pos : 0<n := by cases rank <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    apply ToCut.turn (b:=b+(k+1)) (f.safe held) motion.1 (facts := facts)
    intro d passive
    by_cases ext : External d
    · rcases f.externalStep inside held log rank ext with rejected | ⟨_,_,y,rfl,go,rest,_⟩
      · exact .inl (.inl rejected)
      exact .inr ⟨_,(step_next go).1,f.observe inside go,rest.toCut⟩
    rcases motion.2 d passive ext with rejected|⟨tid,rfl,sched⟩|⟨y,go,_,back|⟨j,lt,inside',rank'⟩⟩
    · exact .inl (.inl rejected)
    · exact .inl (.inr ⟨tid,rfl,(step_next sched).1⟩)
    · exact .inr ⟨_,(step_next go).1,f.observe inside go,back.game.weaken (by omega)⟩
    · have log' := log.step d
      rw [inside.physical.2] at log'
      exact .inr ⟨_,(step_next go).1,f.observe inside go,
        (ih j lt inside' (f.keep inside held before go inside') log' rank').weaken (by omega)⟩

private theorem ScopeWithResources.cover (f : ScopeWithResources l S c entry start stack dest stop b I)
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
            NativeReplies l entry (now++[d]) (replyAfter acc x.machine d) ∧
            AllocatorRank l S c stack k (replyAfter acc x.machine d) y) := by
      by_cases ext : External d
      · rcases f.externalStep inside held log rank ext with rejected | ⟨_,_,y,rfl,go,_,inside',log',rank'⟩
        · exact .inl rejected
        exact .inr ⟨y,go,.inr ⟨n,inside',log',rank'⟩⟩
      have log' := log.step d
      rw [inside.physical.2] at log'
      rcases (f.motion inside held before log rank).2 d
          (passive_of_exhausted Spec.P l.initial _ exhausted d (by simp)) ext with rejected|⟨tid,rfl,sched⟩|⟨y,go,_,back|⟨k,_,inside',rank'⟩⟩
      · exact .inl rejected
      · have live : ¬AllocatorRetDecision l stack x (.schedule tid) := by rintro ⟨_,_,_,bad,_⟩; cases bad
        exact .inr ⟨_,sched,.inr ⟨n,inside.step live sched,log',rank⟩⟩
      · exact .inr ⟨_,go,.inl back.sites⟩
      · exact .inr ⟨_,go,.inr ⟨k,inside',log',rank'⟩⟩
    rcases move with rejected|⟨y,go,more⟩
    · obtain ⟨_,_,accepted,_⟩ := prefixSuccessor exhausted
      rw [inside.physical.2,rejected] at accepted
      cases accepted
    have restEx : (Ladder.trace P l.initial ((now++[d])++tail)).ending=.exhausted := by
      simpa only [List.append_assoc,List.singleton_append] using exhausted
    have rest : SiteFacts l ((now++[d])++tail) ∨ ∃ front rest, tail=front++rest ∧ SiteBoundary l dest ((now++[d])++front) := by
      rcases more with hand|⟨k,inside',log',rank'⟩
      · exact hand tail restEx
      · exact ih inside' (f.keep inside held before go inside') log' rank' restEx
    rcases rest with facts|⟨front,rest,rfl,boundary⟩
    · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
    · exact .inr ⟨d::front,rest,rfl,by simpa only [List.append_assoc,List.singleton_append] using boundary⟩

/-- Compose a scoped allocator with the explicitly ranked downstream expiry continuation. -/
theorem AllocatorScope.toCutWith (f : ScopeWithResources l S c entry start stack dest stop b I)
    {now x n acc} (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (held : I now x) (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    IndexedToCut l dest stop now x.machine (b+n+1) :=
  ⟨f.game inside held log rank,f.cover inside held log rank⟩

end ProvableZdr.Llama2c.Main.Cleanup
