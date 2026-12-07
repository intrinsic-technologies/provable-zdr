import ProvableZdr.Llama2c.CallLegs.Instructions
import LinuxUserProofs.VM.TimerProcess

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs

/-- The caller tracks physical memory and its decision prefix. A pure teardown leg
only runs ordinary instructions, accepts timer expiry, and may reschedule its task. -/
structure InstructionFacts (l : Launch) {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (dest : Cut) (stop : KernelState → Prop) where
  holds : State img → Prop
  safe : ∀ {x}, holds x → Safe l.initial x.machine l.tid l.ports
  pipes : ∀ {x}, holds x → PipeFrame l x.machine
  network : ∀ {x}, holds x → ∀ id event, LinuxUser.Engine.step P x.machine (.network id event) = .reject
  zombies : ∀ {x}, holds x → NoExternalZombie x.machine.external
  keepRun : ∀ {x y i}, holds x → ¬ stop x.machine →
    (linuxUserVM img G.knows).step x (.run i) = .next y [] → holds y
  keepTrigger : ∀ {x y file answers}, holds x →
    (linuxUserVM img G.knows).step x (.trigger file answers) = .next y [] → holds y
  decode : ∀ {x y i}, holds x → ¬ stop x.machine →
    (linuxUserVM img G.knows).step x (.run i) = .next y [] → Observed l x.machine (.run i)
  endpoint : ∀ {x th}, holds x → Agrees G.lifting x → Running x l.tid th →
    Thread.pc img th = some dest.pc → stop x.machine

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {dest : Cut} {stop : KernelState → Prop}

namespace InstructionFacts

/-- The final instruction is inspected only to prove that ordinary decisions cannot
increase the armed count at the boundary. It is outside the leg's rank. -/
def Path (F : InstructionFacts l G dest stop) (x : State img) (n : Nat) : Prop :=
  ∃ u v w : Thread KernelData, F.holds x ∧ Agrees G.lifting x ∧ Running x l.tid u ∧
    OnlyTask x.machine l.tid ∧ ExpiryLocal img.code u.cursor.body ∧ StepsN img n u v ∧
    Thread.pc img v = some dest.pc ∧ v.step img = .next w

private theorem rejected {F : InstructionFacts l G dest stop} {x : State img} {d : Decision}
    (held : F.holds x) (external : RejectExternal d = true) :
    LinuxUser.Engine.step P x.machine d = .reject := by
  cases d <;> try cases external
  case network => exact F.network held _ _
  case reapExternal => exact engine_reap_noExternalZombie _ (F.zombies held)

private theorem ordinary {F : InstructionFacts l G dest stop} {x : State img} {n}
    (path : F.Path x n) :
    ∃ u w, F.holds x ∧ Agrees G.lifting x ∧ Running x l.tid u ∧
      OnlyTask x.machine l.tid ∧ u.step img = .next w := by
  obtain ⟨u,v,w,held,ag,run,only,_,walk,_,last⟩ := path
  cases walk with
  | zero => exact ⟨_,_,held,ag,run,only,last⟩
  | succ step _ => exact ⟨_,_,held,ag,run,only,step⟩

theorem expire (F : InstructionFacts l G dest stop) (localImage : ExpiryLocalImage img)
    {x : State img} {n file answers t} (path : F.Path x n)
    (next : LinuxUser.Engine.step P x.machine (.trigger file answers) = .next t []) :
    ∃ y, y.machine = t ∧ (linuxUserVM img G.knows).step x (.trigger file answers) = .next y [] ∧ F.Path y n := by
  obtain ⟨u,v,w,held,ag,run,only,localBody,walk,pc,last⟩ := path
  rcases ag.trigger_every file answers with rej | ⟨_,state,dl,tm,_,_,_,go,_⟩
  · rw [step_reject.mp rej] at next; cases next
  have eq := (step_next go).1
  rw [next] at eq
  cases eq
  have store : u.cursor.store = x.machine.external := by
    obtain ⟨task,h,phase⟩ := run.user
    exact ((ag.tasks l.tid _ run.position).user h phase).2.2.2.2.2
  obtain ⟨moved,localEnd,_⟩ := stepsN_expiredKernel localImage localBody walk file state dl tm
  refine ⟨_,rfl,go,u.withStore (expiredKernel u.cursor.store file state dl tm),
    v.withStore (expiredKernel v.cursor.store file state dl tm),
    w.withStore (expiredKernel w.cursor.store file state dl tm),F.keepTrigger held go,
    ag.expired file state dl tm,?_,onlyTask_expiredKernel only file state dl tm,localBody,moved,pc,(thread_step_expiredKernel localImage localEnd last file state dl tm).1⟩
  rw [store]
  exact run.expired ..

def invariant (F : InstructionFacts l G dest stop) (localImage : ExpiryLocalImage img) : ExpiryInvariant l stop where
  live s n := ∃ x : State img, x.machine = s ∧ F.Path x n
  facts := by
    rintro _ _ ⟨x,rfl,path⟩ _
    obtain ⟨_,_,_,ag,run,_,_⟩ := ordinary path
    exact StateFacts.of_running ag run
  turn := by
    rintro _ n ⟨x,rfl,path⟩
    by_cases ended : stop x.machine
    · exact .inl ended
    obtain ⟨u,v,w,held,ag,run,only,localBody,walk,pc,last⟩ := path
    cases walk with
    | zero => exact (ended (F.endpoint held ag run pc)).elim
    | @succ k _ mid _ inst rest =>
      obtain ⟨_,go,_⟩ := G.run_step inst ag run {}
      refine .inr ⟨F.safe held,advanceOfProductive (step_next go).1 rfl,fun d nt passive => ?_⟩
      split
      next external => exact rejected held external
      next internal =>
        rcases ag.lone_running G run only inst d with rej | ⟨rfl,sched⟩ |
          ⟨i,y,rfl,done_,runs,agrees,alone,_⟩ | ⟨f,a,rfl,_⟩ | ⟨p,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,_⟩
        · simp [Step,step_reject.mp rej]
        · simp only [Step,(step_next sched).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,
            Bool.false_eq_true,ite_false]
          exact ⟨by simp [callAt],by simp [decodeAt],.inl trivial,k+1,
            ⟨x,rfl,_,_,_,held,ag,run,only,localBody,.succ inst rest,pc,last⟩,by simp [Ladder.productive]⟩
        · have next := (thread_step_expiredKernel localImage localBody inst 0 {} ⟨.monotonic,0⟩ default).2.1
          have obs := F.decode held ended done_
          simp only [Step,(step_next done_).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,
            Bool.false_eq_true,ite_false]
          exact ⟨obs.1,obs.2,.inl trivial,k,⟨y,rfl,_,_,_,F.keepRun held ended done_,agrees,runs,
            alone,next,rest,pc,last⟩,by simp [Ladder.productive]⟩
        · exact (nt f a rfl).elim
        · exact (internal rfl).elim
        · exact (internal rfl).elim
        · exact passive.elim
  count := by
    rintro _ n d t es ⟨x,rfl,path⟩ nt next
    obtain ⟨u,w,held,ag,run,only,inst⟩ := ordinary path
    rcases ag.lone_running G run only inst d with rej | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,_,_,_,same⟩ | ⟨f,a,rfl,_⟩ | ⟨p,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp rej] at next; cases next
    · rw [(step_next sched).1] at next; cases next; exact Nat.le_refl _
    · rw [(step_next go).1] at next; cases next
      unfold armedCount armedTimers
      rw [same.openFiles]
      exact Nat.le_refl _
    · exact (nt f a rfl).elim
    · rw [engine_reap_noExternalZombie p (F.zombies held)] at next; cases next
    · rw [F.network held id e] at next; cases next
    · exact (engine_externalPipeEnd_ne_next next).elim
  expiry := by
    rintro _ _ _ _ _ ⟨x,rfl,path⟩ next
    obtain ⟨y,eq,_,rest⟩ := F.expire localImage path next
    exact ⟨y,eq,rest⟩

/-- At a trigger, the cut still has exactly its remaining instruction count.
The global credit pays for the concrete timer the VM expired. -/
theorem quiet (F : InstructionFacts l G dest stop) (localImage : ExpiryLocalImage img)
    {x : State img} {n b : Nat} {d : Decision} (path : F.Path x n)
    (room : n + armedCount x.machine.external ≤ b+1) (external : External d) :
    LinuxUser.Engine.step P x.machine d = .reject ∨ ∃ file answers y, d = .trigger file answers ∧
      (linuxUserVM img G.knows).step x d = .next y [] ∧ ExpiryContinuation l stop y.machine b := by
  obtain ⟨_,_,held,ag,_,_,_⟩ := ordinary path
  cases d <;> try contradiction
  case trigger file answers =>
    rcases ag.trigger_every file answers with rej | ⟨_,_,_,_,_,_,_,go,spent⟩
    · exact .inl (step_reject.mp rej)
    obtain ⟨y,eq,_,rest⟩ := F.expire localImage path (step_next go).1
    refine .inr ⟨file,answers,_,rfl,go,F.invariant localImage,n,⟨y,eq,rest⟩,by omega⟩
  case reapExternal pid => exact .inl (engine_reap_noExternalZombie pid (F.zombies held))
  case network id e => exact .inl (F.network held id e)

/-- Carry the remaining path and timer reserve in the actual caller frame. -/
def callerFrame (F : InstructionFacts l G dest stop) (localImage : ExpiryLocalImage img)
    (reserve : Nat) : CallerFrame l G stop where
  holds x := ∃ n, F.Path x n ∧ n + armedCount x.machine.external ≤ reserve+1
  safe := by
    rintro x ⟨n,path,_⟩
    obtain ⟨_,_,held,_,_,_,_⟩ := ordinary path
    exact F.safe held
  pipes := by
    rintro x ⟨n,path,_⟩ _
    obtain ⟨_,_,held,_,run,_,_⟩ := ordinary path
    exact PipeRow.ofUser (F.pipes held) run.user
  keepWithPipe := by
    rintro x y d ⟨n,path,room⟩ before next _
    obtain ⟨u,v,w,held,ag,run,only,loc,walk,pc,last⟩ := path
    cases walk with
    | zero => exact (before (F.endpoint held ag run pc)).elim
    | @succ k _ mid _ one rest =>
      rcases ag.lone_running G run only one d with rej | ⟨rfl,sched⟩ |
        ⟨i,z,rfl,go,runs,agrees,alone,same⟩ | ⟨f,a,rfl,_⟩ | ⟨p,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,none⟩
      · rw [rej] at next; cases next
      · rw [sched] at next; cases next
        exact ⟨_,⟨_,_,_,held,ag,run,only,loc,.succ one rest,pc,last⟩,room⟩
      · rw [go] at next; cases next
        have keep := (thread_step_expiredKernel localImage loc one 0 {} ⟨.monotonic,0⟩ default).2.1
        refine ⟨k,⟨_,_,_,F.keepRun held before go,agrees,runs,alone,keep,rest,pc,last⟩,?_⟩
        have count : armedCount y.machine.external = armedCount x.machine.external := by
          unfold armedCount armedTimers
          rw [same.openFiles]
        omega
      · obtain ⟨z,_,go,shift⟩ := F.expire localImage
          (n:=k+1) ⟨_,_,_,held,ag,run,only,loc,.succ one rest,pc,last⟩ (step_next next).1
        rw [next] at go; cases go
        rcases ag.trigger_every f a with rej | ⟨_,_,_,_,_,_,_,step,spent⟩
        · rw [rej] at next; cases next
        · rw [next] at step; cases step
          exact ⟨_,shift,by omega⟩
      · have go := (step_next next).1
        rw [engine_reap_noExternalZombie p (F.zombies held)] at go; cases go
      · have go := (step_next next).1
        rw [F.network held id e] at go; cases go
      · exact (none _ _ next).elim
  observeOther := by
    rintro x y d ⟨n,path,_⟩ before _ go
    obtain ⟨u,w,held,ag,run,only,one⟩ := ordinary path
    cases d with
    | run i => exact F.decode held before go
    | reply ans =>
      obtain ⟨task,found,phase⟩ := run.user
      have next := (step_next go).1
      rw [engine_reply_user ans run.current found phase] at next
      cases next
    | _ => exact ⟨by simp [callAt],by simp [decodeAt]⟩
  expiryBudget := reserve
  quiet := by
    rintro x d ⟨n,path,room⟩ ext
    exact F.quiet localImage path room ext
  reads := by
    rintro x ⟨n,path,_⟩ _
    obtain ⟨_,_,_,_,run,_,_⟩ := ordinary path
    obtain ⟨task,found,user⟩ := run.user
    exact PendingReadOpen.of_user found user
  calls := by
    rintro x ⟨n,path,_⟩ _
    obtain ⟨_,_,_,_,run,_,_⟩ := ordinary path
    obtain ⟨task,found,user⟩ := run.user
    exact PendingCallAllowed.of_user found user

/-- A reached instruction sequence has a uniform cost for this launch. Each
accepted trigger uses the same suffix and consumes one global timer. -/
theorem leg {carry : Carry} {start : Cut} (G : Image.Instrs engineMachine img)
    (localImage : ExpiryLocalImage img) (limit : Nat)
    (admits : ∀ s, Here carry l start s →
      ∃ (F : InstructionFacts l G dest (Here carry l dest)) (x : State img) (n : Nat),
        x.machine = s ∧ F.Path x n ∧ n ≤ limit ∧
        armedCount x.machine.external ≤ armedCount l.initial.external) : Leg carry l start dest := by
  let reserve := limit + armedCount l.initial.external
  apply legOfSteps G (reserve+limit)
  intro s startAt
  obtain ⟨F,x,n,rfl,path,small,timers⟩ := admits s startAt
  obtain ⟨u,v,w,held,ag,run,only,loc,walk,pc,last⟩ := path
  let fr := F.callerFrame localImage reserve
  refine ⟨fr,x,u,v,n,rfl,⟨n,⟨_,_,_,held,ag,run,only,loc,walk,pc,last⟩,?_⟩,
    ag,run,only,Nat.add_le_add_left small _,walk,?_⟩
  · dsimp [reserve]
    omega
  · rintro y ⟨k,rest,_⟩ agree runs _
    obtain ⟨_,_,material,_,_,_,_⟩ := ordinary rest
    exact F.endpoint material agree runs pc

end InstructionFacts
end ProvableZdr.Llama2c.Main.Cleanup
