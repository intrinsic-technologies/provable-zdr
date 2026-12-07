import ProvableZdr.Llama2c.Main.Cleanup.FreeMotion
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs Mallocng

variable {l : Launch} {S : CallsSpec false} {c : S.Ctx} {entry : List Decision} {start : State Img.image}
  {stack : List (Frame KernelData)} {stop : KernelState → Prop} {reserve : Nat}
  {I : List Decision → State Img.image → Prop}

/-- Resources for a single physical invocation, including what the caller can
    retain after its final RET. The ordinary instruction budget comes from
    the native allocator proof. -/
structure FreeExpiryFrame (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (stop : KernelState → Prop) (reserve : Nat)
    (I : List Decision → State Img.image → Prop) : Prop where
  safe : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → I now x → Safe l.initial x.machine l.tid l.ports
  keep : ∀ {now x d y}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] →
    AllocatorInterior l Img.instrs entry start stack (now++[d]) y → I (now++[d]) y
  returned : ∀ {now x acc u o}, AllocatorInterior l Img.instrs entry start stack now x → I now x →
    NativeReplies l entry now acc → Agrees Img.instrs.lifting x → Running x l.tid u →
    ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
      ∀ i y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
        Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid → ExpiryContinuation l stop y.machine reserve

private def Live (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision) (start : State Img.image)
    (stack : List (Frame KernelData)) (stop : KernelState → Prop) (reserve : Nat) (I : List Decision → State Img.image → Prop)
    (s : KernelState) (n : Nat) : Prop :=
  (∃ tail : ExpiryInvariant l stop, tail.live s n) ∨ ∃ now x acc ordinary, n=reserve+ordinary ∧ x.machine=s ∧ AllocatorInterior l Img.instrs entry start stack now x ∧
    I now x ∧ NativeReplies l entry now acc ∧ AllocatorRank l S c stack ordinary acc x

private theorem positive {n acc x} (h : AllocatorRank l S c stack n acc x) : 0<n := by
  cases h <;> omega

private theorem unitCost (d : Decision) : Ladder.productive [d]≤1 := by cases d <;> simp [Ladder.productive]

def FreeExpiryFrame.invariant (frame : FreeExpiryFrame l S c entry start stack stop reserve I)
    (walk : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs) :
    ExpiryInvariant l stop where
  live := Live l S c entry start stack stop reserve I
  facts := by
    rintro _ _ (⟨tail,live⟩|⟨_,x,_,_,rfl,rfl,inside,_,_,rank⟩) before
    · exact tail.facts live before
    cases rank with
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
    have motion := rank.ordinary (stop:=fun _ y => ExpiryContinuation l stop y.machine reserve) inside log ranked.native.post noExit (frame.returned inside hist log)
    refine .inr ⟨frame.safe inside hist,motion.1,?_⟩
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
      obtain ⟨tail,j,live,room⟩ := done_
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
      · obtain ⟨zombies,sockets⟩ := freeExternal walk inside
        have rejected : Engine.step P x.machine d=.reject := by
          cases d <;> try contradiction
          case trigger f a => exact (plain f a rfl).elim
          case reapExternal pid => exact engine_reap_noExternalZombie pid zombies
          case network id event => exact engine_network_absent id event (sockets id)
        rw [rejected] at go; contradiction
      have motion := rank.ordinary (stop:=fun _ z => ExpiryContinuation l stop z.machine reserve)
        inside log ranked.native.post noExit (frame.returned inside hist log)
      rcases motion.2 d (noOutsidePipeActions_of_ne fun _ hid => by
          subst hid; exact engine_externalPipeEnd_ne_next go) external_ with rejected|⟨_,rfl,scheduled⟩|⟨z,moved,replyOrSame,_⟩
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

theorem FreeExpiryFrame.continuation {now x n acc b} (frame : FreeExpiryFrame l S c entry start stack stop reserve I)
    (walk : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (hist : I now x)
    (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x)
    (room : reserve+n+armedCount x.machine.external≤b) : ExpiryContinuation l stop x.machine b :=
  ⟨frame.invariant walk forms ranked noExit,reserve+n,.inr ⟨now,x,acc,n,rfl,rfl,inside,hist,log,rank⟩,room⟩

/-- An accepted external decision consumes an armed timer and preserves the
    invocation's remaining native instruction count and reply history. -/
theorem FreeExpiryFrame.externalStep {now x n acc b d} (frame : FreeExpiryFrame l S c entry start stack stop reserve I)
    (walk : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (hist : I now x)
    (log : NativeReplies l entry now acc) (rank : AllocatorRank l S c stack n acc x)
    (room : reserve+n+armedCount x.machine.external≤b+1) (external_ : External d) :
    Engine.step P x.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧ ExpiryContinuation l stop y.machine b := by
  obtain ⟨zombies,sockets⟩ := freeExternal walk inside
  cases d with
  | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid zombies)
  | network id ev => exact .inl (engine_network_absent id ev (sockets id))
  | trigger f a =>
    have ag : Agrees Img.instrs.lifting x := by cases rank with
      | running agrees _ _ _ => exact agrees
      | pending _ call _ _ => exact call.agrees
    rcases ag.trigger_every f a with rejected|⟨_,_,_,_,_,_,_,fired,spent⟩
    · exact .inl (step_reject.mp rejected)
    have before : ¬AllocatorRetDecision l stack x (.trigger f a) := by rintro ⟨_,_,_,bad,_⟩; cases bad
    exact .inr ⟨f,a,_,rfl,fired,frame.continuation walk forms ranked noExit (inside.step before fired)
      (frame.keep inside hist fired (inside.step before fired)) (log.step _) (rank.expiry ranked inside fired) (by omega)⟩
  | _ => contradiction

end ProvableZdr.Llama2c.Main.Cleanup
