import ProvableZdr.Llama2c.Main.Cleanup.FreeExpiry
import ProvableZdr.Llama2c.MapWeights.TaggedRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs Mallocng Llama2c.Main.Cleanup

/-- A tagged continuation with its armed timers charged. -/
def TaggedCont (l : Launch) (stop : KernelState → Prop) (s : KernelState) (b : Nat) : Prop :=
  ∃ (J : TaggedInvariant l stop) (n : Nat), J.live s n ∧ n + armedCount s.external ≤ b

theorem TaggedCont.toCont {l stop s b} (h : TaggedCont l stop s b) : ExpiryContinuation l stop s b := by
  obtain ⟨J,n,live,cap⟩ := h
  exact ⟨J.toExpiryInvariant,n,live,cap⟩

/-- The launched task is in user mode or in a pending call inside an allocator. -/
theorem interiorActive {l entry start stack now x} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) :
    ∃ t, x.machine.external.task? l.tid = some t ∧ (t.phase = .user ∨ ∃ e, t.phase = .syscall e) := by
  obtain ⟨i,tid,_,_,path⟩ := walk
  cases (path inside).1 with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    exact ⟨task,tid ▸ found,.inl user⟩
  | pending _ _ call _ _ _ _ =>
    obtain ⟨task,e,found,phase,_⟩ := call.pending.entry
    exact ⟨task,tid ▸ found,.inr ⟨e,phase⟩⟩

variable {l : Launch} {S : CallsSpec false} {c : S.Ctx} {entry : List Decision} {start : State Img.image}
  {stack : List (Frame KernelData)} {stop : KernelState → Prop} {reserve : Nat}
  {I : List Decision → State Img.image → Prop}

/-- `FreeExpiryFrame` whose interior and caller successor keep the physical row facts. -/
structure TaggedFreeFrame (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (stop : KernelState → Prop) (reserve : Nat)
    (I : List Decision → State Img.image → Prop) : Prop where
  phys : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → I now x → RowPhys l x.machine
  keep : ∀ {now x d y}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] →
    AllocatorInterior l Img.instrs entry start stack (now++[d]) y → I (now++[d]) y
  returned : ∀ {now x acc u o}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    NativeReplies l entry now acc → Agrees Img.instrs.lifting x → Running x l.tid u →
    ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
      ∀ i y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
        Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
        TaggedCont l stop y.machine reserve ∧ RowPhys l y.machine

private def LiveT (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision) (start : State Img.image)
    (stack : List (Frame KernelData)) (stop : KernelState → Prop) (reserve : Nat) (I : List Decision → State Img.image → Prop)
    (s : KernelState) (n : Nat) : Prop :=
  (∃ tail : TaggedInvariant l stop, tail.live s n) ∨ ∃ now x acc ordinary, n=reserve+ordinary ∧ x.machine=s ∧
    AllocatorInterior l Img.instrs entry start stack now x ∧
    I now x ∧ NativeReplies l entry now acc ∧ AllocatorRank l S c stack ordinary acc x

private theorem positive {n acc x} (h : AllocatorRank l S c stack n acc x) : 0<n := by
  cases h <;> omega

private theorem unitCost (d : Decision) : Ladder.productive [d]≤1 := by cases d <;> simp [Ladder.productive]

private theorem rejectExternal {now x d} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (external_ : External d)
    (plain : ∀ f a, d ≠ .trigger f a) : Engine.step P x.machine d=.reject := by
  obtain ⟨zombies,sockets⟩ := freeExternal walk inside
  cases d <;> try contradiction
  case trigger f a => exact (plain f a rfl).elim
  case reapExternal pid => exact engine_reap_noExternalZombie pid zombies
  case network id event => exact engine_network_absent id event (sockets id)

def TaggedFreeFrame.invariant (frame : TaggedFreeFrame l S c entry start stack stop reserve I)
    (walk : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs) :
    TaggedInvariant l stop where
  live := LiveT l S c entry start stack stop reserve I
  facts := by
    rintro _ _ (⟨tail,live⟩ | ⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩) before
    · exact tail.facts live before
    · cases rank with
      | running ag run _ _ => exact StateFacts.of_running ag run
      | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending (freeReads walk inside) (freeCalls walk inside)
  turn := by
    rintro s n (⟨tail,done_⟩|⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩)
    · rcases tail.turn done_ with done_|⟨safe,advance,steps⟩
      · exact .inl done_
      refine .inr ⟨safe,advance,fun d plain passive => ?_⟩
      have step := steps d plain passive
      by_cases reject : RejectExternal d=true
      · simpa only [ite_eq_left reject] using step
      rw [ite_eq_right reject] at step ⊢
      exact step.extend (extra:=0) (fun _ _ h => .inl ⟨tail,h⟩)
    have motion := rank.ordinary (stop:=fun _ y => TaggedCont l stop y.machine reserve ∧ RowPhys l y.machine)
      inside log ranked.native.post noExit (frame.returned inside hist log)
    refine .inr ⟨(frame.phys inside hist).safe,motion.1,?_⟩
    intro d nontrigger passive
    by_cases ext : RejectExternal d=true
    · rw [ite_eq_left ext]
      obtain ⟨zombies,sockets⟩ := freeExternal walk inside
      cases d <;> first | contradiction | exact engine_reap_noExternalZombie _ zombies | exact engine_network_absent _ _ (sockets _)
    rw [ite_eq_right ext]
    have other : ¬External d := by
      cases d <;> try exact id
      case trigger f a => exact (nontrigger f a rfl).elim
      all_goals contradiction
    rcases motion.2 d passive other with rejected|⟨tid,rfl,sched⟩|⟨y,go,_,done_|⟨k,lt,remains,rest⟩⟩
    · simp [Step,rejected]
    · have live : ¬AllocatorRetDecision l stack x (.schedule tid) := by rintro ⟨_,_,_,bad,_⟩; cases bad
      have remains := inside.step live sched
      simp only [Step,(step_next sched).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt],.inl trivial,reserve+n,
        .inr ⟨_,x,acc,n,rfl,rfl,remains,frame.keep inside hist sched remains,log.step _,rank⟩,by simp [Ladder.productive]⟩
    · have seen := freeObserved walk forms inside go
      simp only [Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,ite_false]
      obtain ⟨⟨tail,j,live,room⟩,_⟩ := done_
      exact ⟨seen.1,seen.2,.inl trivial,j,.inl ⟨tail,live⟩,by have := unitCost d; have := positive rank; omega⟩
    · have seen := freeObserved walk forms inside go
      have next := log.step d
      rw [inside.physical.2] at next
      simp only [Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨seen.1,seen.2,.inl trivial,reserve+k,.inr ⟨_,y,_,k,rfl,rfl,remains,frame.keep inside hist go remains,next,rest⟩,
        by have := unitCost d; omega⟩
  count := by
    rintro s n d y es (⟨tail,done_⟩|⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩) plain go
    · exact tail.count done_ plain go
    · by_cases external_ : External d
      · rw [rejectExternal walk inside external_ plain] at go; contradiction
      have motion := rank.ordinary (stop:=fun _ z => TaggedCont l stop z.machine reserve ∧ RowPhys l z.machine)
        inside log ranked.native.post noExit (frame.returned inside hist log)
      rcases motion.2 d (by cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next go).elim) external_ with
        rejected|⟨_,rfl,scheduled⟩|⟨z,moved,replyOrSame,_⟩
      · rw [rejected] at go; contradiction
      · rw [(step_next scheduled).1] at go
        cases go; exact Nat.le_refl _
      · rw [(step_next moved).1] at go
        cases go
        have same : z.machine.external.openFiles=x.machine.external.openFiles := by
          rcases replyOrSame with ⟨a,rfl⟩|files
          · exact freeReplyFiles walk inside moved
          · exact files
        simp only [armedCount,armedTimers,same,Nat.le_refl]
  expiry := by
    rintro s n f a y (⟨tail,done_⟩|⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩) go
    · exact .inl ⟨tail,tail.expiry done_ go⟩
    have ag : Agrees Img.instrs.lifting x := by cases rank with
      | running agrees _ _ _ => exact agrees
      | pending _ call _ _ => exact call.agrees
    rcases ag.trigger_every f a with rejected|⟨_,_,_,_,_,_,_,fired,_⟩
    · rw [step_reject.mp rejected] at go; contradiction
    have eqn := (step_next fired).1
    rw [go] at eqn
    cases eqn
    have prior : ¬AllocatorRetDecision l stack x (.trigger f a) := by rintro ⟨_,_,_,bad,_⟩; cases bad
    exact .inr ⟨_,_,acc,n,rfl,rfl,inside.step prior fired,frame.keep inside hist fired (inside.step prior fired),log.step _,rank.expiry ranked inside fired⟩
  closed := by
    rintro s n d s' (⟨tail,live⟩|⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩) phys before accepted
    · exact tail.closed live phys before accepted
    by_cases trig : ∃ f a, d = .trigger f a
    · obtain ⟨f,a,rfl⟩ := trig
      exact phys.afterTrigger accepted
    by_cases external_ : External d
    · rw [rejectExternal walk inside external_ (fun f a e => trig ⟨f,a,e⟩)] at accepted; cases accepted
    have motion := rank.ordinary (stop:=fun _ z => TaggedCont l stop z.machine reserve ∧ RowPhys l z.machine)
      inside log ranked.native.post noExit (frame.returned inside hist log)
    rcases motion.2 d (by cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next accepted).elim) external_ with
      rejected|⟨_,rfl,scheduled⟩|⟨z,moved,_,done_|⟨k,_,remains,_⟩⟩
    · rw [rejected] at accepted; cases accepted
    · rw [(step_next scheduled).1] at accepted; cases accepted; exact phys
    · rw [(step_next moved).1] at accepted; cases accepted; exact done_.2
    · rw [(step_next moved).1] at accepted; cases accepted
      exact frame.phys remains (frame.keep inside hist moved remains)

theorem TaggedFreeFrame.live {now x n acc} (frame : TaggedFreeFrame l S c entry start stack stop reserve I)
    (walk : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (hist : I now x)
    (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x) :
    ∃ J : TaggedInvariant l stop, J.live x.machine (reserve+n) :=
  ⟨frame.invariant walk forms ranked noExit,.inr ⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩⟩

theorem TaggedFreeFrame.continuation {now x n acc b} (frame : TaggedFreeFrame l S c entry start stack stop reserve I)
    (walk : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (hist : I now x)
    (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x)
    (room : reserve+n+armedCount x.machine.external≤b) : TaggedCont l stop x.machine b :=
  ⟨frame.invariant walk forms ranked noExit,reserve+n,.inr ⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩,room⟩

end ProvableZdr.Llama2c.MapWeights
