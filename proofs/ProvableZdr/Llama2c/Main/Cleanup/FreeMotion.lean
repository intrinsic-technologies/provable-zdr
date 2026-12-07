import ProvableZdr.Llama2c.Main.Cleanup.FreeRank

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.CallLegs Mallocng

/-- A productive ordinary decision either returns to the caller or strictly
    decreases the current invocation's rank. A schedule leaves the VM intact. -/
def AllocatorMove (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (stop : List Decision → State Img.image → Prop)
    (now : List Decision) (x : State Img.image) (n : Nat) (acc : List (KernelState × Decision)) (d : Decision) : Prop :=
  Engine.step P x.machine d=.reject ∨
    (∃ tid, d=.schedule tid ∧ (linuxUserVM Img.image Img.instrs.knows).step x d=.next x []) ∨
    ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧
      ((∃ a, d=.reply a) ∨ y.machine.external.openFiles=x.machine.external.openFiles) ∧
      (stop (now++[d]) y ∨ ∃ k<n, AllocatorInterior l Img.instrs entry start stack (now++[d]) y ∧
        AllocatorRank l S c stack k (replyAfter acc x.machine d) y)

/-- The native end is tested at the first physical RET. This also covers an
    input CallSteps certificate that continues past the RET on its outer stack. -/
theorem AllocatorRank.ordinary {l S c entry start stack now x n acc stop}
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (replies : NativeReplies l entry now acc)
    (first : ScratchDepth.Interior.FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (rank : AllocatorRank l S c stack n acc x)
    (finish : ∀ {u o}, Agrees Img.instrs.lifting x → Running x l.tid u →
      ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
        ∀ i y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
          Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid → stop (now++[.run i]) y) :
    Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → ¬External d →
      AllocatorMove l S c entry start stack stop now x n acc d := by
  cases rank with
  | @running steps _ _ u ag run alone suffix =>
    by_cases last : ∃ o, ReturnThread Img.image stack o u
    · obtain ⟨o,ret⟩ := last
      obtain ⟨v,pop,back⟩ := finish ag run ret (first inside replies run ret)
      have inst := ret.step.trans pop
      obtain ⟨_,enabled,_⟩ := Img.instrs.run_step inst ag run {}
      refine ⟨advanceOfProductive (step_next enabled).1 rfl,?_⟩
      intro d passive other
      rcases ag.lone_running Img.instrs run alone inst d with reject|⟨rfl,sched⟩|⟨i,y,rfl,go,hr,ha,ho,same⟩|
        ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp reject)
      · exact .inr (.inl ⟨_,rfl,sched⟩)
      · exact .inr (.inr ⟨y,go,.inr same.openFiles,.inl (back i y go ha hr ho)⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
    have before (i) : ¬AllocatorRetDecision l stack x (.run i) := by
      rintro ⟨_,t,o,_,active,ret⟩
      have same := Option.some.inj (run.position.symm.trans active.position)
      cases same
      exact last ⟨o,ret⟩
    cases suffix with
    | stop endAt =>
      rcases endAt.returnOrStop with ⟨o,_,ret,_⟩|⟨_,rs,exit,_⟩
      · exact (last ⟨o,ret⟩).elim
      · exact (noExit _ rs exit).elim
    | step inst tail =>
      obtain ⟨_,enabled,_⟩ := Img.instrs.run_step inst ag run {}
      refine ⟨advanceOfProductive (step_next enabled).1 rfl,?_⟩
      intro d passive other
      rcases ag.lone_running Img.instrs run alone inst d with reject|⟨rfl,sched⟩|⟨i,y,rfl,go,hr,ha,ho,same⟩|
        ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp reject)
      · exact .inr (.inl ⟨_,rfl,sched⟩)
      · exact .inr (.inr ⟨y,go,.inr same.openFiles,.inr ⟨_,Nat.lt_succ_self _,inside.step (before i) go,.running ha hr ho tail⟩⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
    | @call m _ t args store f fn site cont frames pred keep inst sys ready every tail =>
      obtain ⟨_,enabled,_⟩ := ag.run_call Img.instrs run inst sys {}
      refine ⟨advanceOfProductive (step_next enabled).1 rfl,?_⟩
      intro d passive other
      rcases ag.lone_call Img.instrs run alone inst sys d with reject|⟨rfl,sched⟩|
        ⟨i,y,rfl,go,ha,ho,phase,regs,pending,number,values⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|
        ⟨_,rfl,_⟩
      · exact .inl (step_reject.mp reject)
      · exact .inr (.inl ⟨_,rfl,sched⟩)
      · obtain ⟨task,found,user⟩ := run.user
        have memory := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
        have called : CallAt Img.instrs.lifting l.tid args fn f site cont frames pred y regs x.machine.external :=
          ⟨ha,pending,number,values,ho,memory ▸ ready,phase⟩
        have files : y.machine.external.openFiles=x.machine.external.openFiles := by
          obtain ⟨_,_,_,_,_,eqn⟩ := phase; rw [eqn]; rfl
        exact .inr (.inr ⟨y,go,.inr files,.inr ⟨_,Nat.lt_succ_self _,inside.step (before i) go,.pending keep called every tail⟩⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
  | pending keeps call every resume =>
    obtain ⟨_,_,enabled⟩ := (every _ _ _ call).some
    refine ⟨advanceOfProductive (step_next enabled).1 rfl,?_⟩
    intro d passive other
    rcases call.pending.any call.agrees d with reject|⟨rfl,sched⟩|⟨a,rfl⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (step_reject.mp reject)
    · exact .inr (.inl ⟨_,rfl,sched⟩)
    · rcases (every _ _ _ call).every a with reject|⟨y,u,go,run,only,_⟩
      · exact .inl (step_reject.mp reject)
      have before : ¬ AllocatorRetDecision l stack x (.reply a) := by rintro ⟨_,_,_,bad,_⟩; cases bad
      exact .inr (.inr ⟨y,go,.inl ⟨a,rfl⟩,.inr ⟨_,Nat.lt_succ_self _,inside.step before go,
        .running (call.agrees.of_step Img.instrs.runRule go) run only (resume _ _ _ a y u call go run)⟩⟩)
    all_goals first | exact (other trivial).elim | exact passive.elim

end ProvableZdr.Llama2c.Main.Cleanup
