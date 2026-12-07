import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

/-! A straight-line span inside a row that ends at an instruction address, not
at a cut. It accepts timer expiries and reschedules exactly as C's
`InstructionFacts.SiteLocal.toCut`. As soon as the running thread is at the
target the caller continues the same machine game and site census, typically
with the next call's adapter. The span's own obligations therefore concern
only threads away from the target. -/

namespace ProvableZdr.Llama2c.Composition.CallLegs.LocalExpiry

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Concrete

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {dest : Cut} {stop : KernelState → Prop} {target : BitVec 64}

/-- Physical facts along a span, indexed by the decision prefix since the launch.
    The transition obligations apply to a running thread away from `target`. -/
structure Span (l : Launch) {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (dest : Cut) (stop : KernelState → Prop) (target : BitVec 64) where
  holds : List Decision → State img → Prop
  physical : ∀ {now y}, holds now y → atPrefix l now = y.machine
  safe : ∀ {now y u}, holds now y → Running y l.tid u → Thread.pc img u ≠ some target →
    Safe l.initial y.machine l.tid l.ports
  network : ∀ {now y u}, holds now y → Running y l.tid u → Thread.pc img u ≠ some target →
    ∀ id event, Engine.step P y.machine (.network id event) = .reject
  zombies : ∀ {now y u}, holds now y → Running y l.tid u → Thread.pc img u ≠ some target →
    NoExternalZombie y.machine.external
  sites : ∀ {now y u}, holds now y → ¬ stop y.machine → Running y l.tid u →
    Thread.pc img u ≠ some target → SiteFacts l now
  boundary : ∀ {now y}, holds now y → stop y.machine → SitesFrom l dest now
  keepRun : ∀ {now y z i u}, holds now y → ¬ stop y.machine → Running y l.tid u →
    Thread.pc img u ≠ some target →
    (linuxUserVM img G.knows).step y (.run i) = .next z [] → holds (now ++ [.run i]) z
  keepSchedule : ∀ {now y t u}, holds now y → ¬ stop y.machine → Running y l.tid u →
    Thread.pc img u ≠ some target →
    (linuxUserVM img G.knows).step y (.schedule t) = .next y [] → holds (now ++ [.schedule t]) y
  keepTrigger : ∀ {now y z f a u}, holds now y → ¬ stop y.machine → Running y l.tid u →
    Thread.pc img u ≠ some target →
    (linuxUserVM img G.knows).step y (.trigger f a) = .next z [] → holds (now ++ [.trigger f a]) z
  decode : ∀ {now y z i u}, holds now y → ¬ stop y.machine → Running y l.tid u →
    Thread.pc img u ≠ some target →
    (linuxUserVM img G.knows).step y (.run i) = .next z [] → Observed l y.machine (.run i)

namespace Span

/-- The remaining expiry-local walk to `target` from the current thread. -/
def Path (F : Span l G dest stop target) (now : List Decision) (y : State img) (n : Nat) : Prop :=
  ∃ u v : Thread KernelData, F.holds now y ∧ Agrees G.lifting y ∧ Running y l.tid u ∧
    OnlyTask y.machine l.tid ∧ Walk img n u v ∧ Thread.pc img v = some target

/-- One accepted decision away from the target: a reschedule keeps the machine
and the path; every other decision shortens the path or spends an armed timer. -/
private theorem move (F : Span l G dest stop target) {now y n u v}
    (held : F.holds now y) (ag : Agrees G.lifting y) (run : Running y l.tid u)
    (only : OnlyTask y.machine l.tid) (walk : Walk img (n+1) u v) (pc : Thread.pc img v = some target)
    (before : ¬ stop y.machine) (away : Thread.pc img u ≠ some target) :
    Advance y.machine ∧ ∀ d, NoOutsidePipeActions d → Engine.step P y.machine d = .reject ∨
      (∃ t, d = .schedule t ∧ (linuxUserVM img G.knows).step y d = .next y [] ∧
        F.Path (now ++ [d]) y (n+1)) ∨
      ∃ z k, (linuxUserVM img G.knows).step y d = .next z [] ∧ Observed l y.machine d ∧
        F.Path (now ++ [d]) z k ∧ k + armedCount z.machine.external < (n+1) + armedCount y.machine.external := by
  cases walk with
  | @succ m u mid v body step rest =>
    obtain ⟨_,accepted,_⟩ := G.run_step step ag run {}
    refine ⟨advanceOfProductive (step_next accepted).1 rfl,fun d passive => ?_⟩
    rcases ag.lone_running G run only step d with reject | ⟨rfl,sched⟩ |
      ⟨i,z,rfl,go,runs,agrees,alone,same⟩ | ⟨file,answers,rfl,_⟩ |
      ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (step_reject.mp reject)
    · exact .inr (.inl ⟨_,rfl,sched,_,_,F.keepSchedule held before run away sched,ag,run,only,.succ body step rest,pc⟩)
    · have timers : armedCount z.machine.external = armedCount y.machine.external := by
        unfold armedCount armedTimers
        rw [same.openFiles]
      exact .inr (.inr ⟨_,n,go,F.decode held before run away go,
        ⟨mid,v,F.keepRun held before run away go,agrees,runs,alone,rest,pc⟩,by omega⟩)
    · rcases ag.trigger_every file answers with bad | ⟨_,st,dl,tm,_,_,_,go,spent⟩
      · exact .inl (step_reject.mp bad)
      · have moved := (Walk.succ body step rest).expire file st dl tm
        obtain ⟨task,found,phase⟩ := run.user
        have store := ((ag.tasks l.tid _ run.position).user found phase).2.2.2.2.2
        rw [store] at moved
        exact .inr (.inr ⟨_,n+1,go,⟨by simp [callAt],by simp [decodeAt]⟩,
          ⟨_,_,F.keepTrigger held before run away go,ag.expired file st dl tm,run.expired ..,
            onlyTask_expiredKernel only file st dl tm,moved,pc⟩,by omega⟩)
    · exact .inl (engine_reap_noExternalZombie pid (F.zombies held run away))
    · exact .inl (F.network held run away id event)
    · exact passive.elim

/-- Run the span and continue as soon as the thread is at `target`, with the
caller's indexed continuation. -/
theorem indexedThen (F : Span l G dest stop target) {b : Nat}
    (next : ∀ {now y th}, F.holds now y → Agrees G.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc img th = some target → IndexedToCut l dest stop now y.machine b)
    (budget : Nat) {now y n} (path : F.Path now y n)
    (room : n + armedCount y.machine.external ≤ budget) :
    IndexedToCut l dest stop now y.machine (b + budget) := by
  constructor
  · induction budget generalizing now y n with
    | zero =>
      obtain ⟨u,v,held,ag,run,only,walk,pc⟩ := path
      obtain rfl : n = 0 := by omega
      cases walk
      exact (next held ag run only pc).game
    | succ k ih =>
      obtain ⟨u,v,held,ag,run,only,walk,pc⟩ := path
      by_cases at_ : Thread.pc img u = some target
      · exact (next held ag run only at_).game.weaken (by omega)
      cases n with
      | zero => cases walk; exact (at_ pc).elim
      | succ m =>
        by_cases ended : stop y.machine
        · exact .finish ended
        obtain ⟨advance,turn⟩ := move F held ag run only walk pc ended at_
        apply ToCut.turn (F.safe held run at_) advance
          (facts := StateFacts.of_running ag run)
        intro d passive
        rcases turn d passive with rejected | ⟨t,rfl,go,_⟩ | ⟨z,j,go,obs,rest,less⟩
        · exact .inl (.inl rejected)
        · exact .inl (.inr ⟨_,rfl,(step_next go).1⟩)
        · exact .inr ⟨_,(step_next go).1,obs,ih rest (by omega)⟩
  · intro tail
    induction tail generalizing now y n with
    | nil =>
      intro exhausted
      obtain ⟨u,v,held,ag,run,only,walk,pc⟩ := path
      by_cases at_ : Thread.pc img u = some target
      · exact (next held ag run only at_).sites [] exhausted
      by_cases ended : stop y.machine
      · exact F.boundary held ended [] exhausted
      · exact .inl (by simpa only [List.append_nil] using F.sites held ended run at_)
    | cons d tail ih =>
      intro exhausted
      obtain ⟨u,v,held,ag,run,only,walk,pc⟩ := path
      by_cases at_ : Thread.pc img u = some target
      · exact (next held ag run only at_).sites (d :: tail) exhausted
      cases n with
      | zero => cases walk; exact (at_ pc).elim
      | succ m =>
        by_cases ended : stop y.machine
        · exact F.boundary held ended (d :: tail) exhausted
        obtain ⟨_,turn⟩ := move F held ag run only walk pc ended at_
        have restEx : (Ladder.trace P l.initial ((now ++ [d]) ++ tail)).ending = .exhausted := by
          simpa only [List.append_assoc,List.singleton_append] using exhausted
        have rest : SiteFacts l ((now ++ [d]) ++ tail) ∨
            ∃ front rest, tail = front ++ rest ∧ SiteBoundary l dest ((now ++ [d]) ++ front) := by
          rcases turn d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with
            rejected | ⟨t,rfl,_,same⟩ | ⟨z,j,_,_,later,less⟩
          · obtain ⟨_,_,accepted,_⟩ := prefixSuccessor exhausted
            rw [F.physical held,rejected] at accepted
            cases accepted
          · exact ih same (by omega) restEx
          · exact ih later (by omega) restEx
        rcases rest with facts | ⟨front,rest,rfl,reached⟩
        · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
        · exact .inr ⟨d :: front,rest,rfl,by simpa only [List.append_assoc,List.singleton_append] using reached⟩

end Span
end ProvableZdr.Llama2c.Composition.CallLegs.LocalExpiry
