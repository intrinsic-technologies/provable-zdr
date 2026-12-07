import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import ProvableZdr.Llama2c.Main.Cleanup.Expiry

namespace ProvableZdr.Llama2c.Composition.CallLegs.LocalExpiry

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Main

/-- Only the cursor bodies whose instructions execute in this span must commute with expiry. -/
inductive Walk (img : Image KernelData) : Nat → Thread KernelData → Thread KernelData → Prop where
  | zero (t) : Walk img 0 t t
  | succ {n t u v} (body : ExpiryLocal img.code t.cursor.body)
      (next : t.step img = .next u) (rest : Walk img n u v) : Walk img (n+1) t v

namespace Walk
variable {img : Image KernelData} {n : Nat} {t u : Thread KernelData}

theorem ofSteps (walk : StepsN img n t u)
    (locality : ∀ {j v}, StepsN img j t v → j < n → ExpiryLocal img.code v.cursor.body) :
    Walk img n t u := by
  induction walk with
  | zero => exact .zero _
  | succ next _ ih =>
    exact .succ (locality (.zero _) (by omega)) next
      (ih fun prefix_ bound => locality (.succ next prefix_) (by omega))

/-- A span may execute the final transfer of its source block. Locality of that block
covers all the intervening cursors, including the cursor just before the transfer. -/
theorem ofBlock {fn} (walk : StepsN img n t u) (found : img.func t.fn = some fn)
    (within : t.index + n ≤ (fn.counts t.label).length) (body : ExpiryLocal img.code t.cursor.body) :
    Walk img n t u := by
  induction walk with
  | zero => exact .zero _
  | @succ k t mid u next rest ih =>
    apply Walk.succ body next
    cases k with
    | zero => cases rest; exact .zero _
    | succ k =>
      have inside : t.index + 1 < (fn.counts t.label).length := by omega
      rw [Thread.step_inside found inside] at next
      split at next
      · rename_i cursor moved
        cases next
        exact ih found (by change t.index + 1 + (k+1) ≤ (fn.counts t.label).length; omega)
          (body.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1
      · cases next

theorem steps (walk : Walk img n t u) : StepsN img n t u := by
  induction walk with
  | zero => exact .zero _
  | succ _ next _ ih => exact .succ next ih

theorem expire (walk : Walk img n t u)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    Walk img n (t.withStore (expiredKernel t.cursor.store file st dl tm))
      (u.withStore (expiredKernel u.cursor.store file st dl tm)) := by
  induction walk with
  | zero => exact .zero _
  | succ body next _ ih => exact .succ body (BuildTokenizerSampler.stepExpiredOfLocal body next file st dl tm) ih

theorem ofImage (loc : ExpiryLocalImage img) (body : ExpiryLocal img.code t.cursor.body)
    (walk : StepsN img n t u) : Walk img n t u := by
  induction walk with
  | zero => exact .zero _
  | succ next _ ih => exact .succ body next (ih (thread_step_expiredKernel loc body next 0 {}
      ⟨.monotonic,0⟩ default).2.1)

end Walk
end ProvableZdr.Llama2c.Composition.CallLegs.LocalExpiry

namespace ProvableZdr.Llama2c.Main.Cleanup.InstructionFacts.SiteLocal

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition CallLegs LocalExpiry

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {dest : Cut} {stop : KernelState → Prop}

/-- The final PC is enough at the cut. The callee's first instruction belongs to the next leg. -/
def Path (F : InstructionFacts l G dest stop) (x : State img) (n : Nat) : Prop :=
  ∃ u v : Thread KernelData, F.holds x ∧ Agrees G.lifting x ∧ Running x l.tid u ∧
    OnlyTask x.machine l.tid ∧ Walk img n u v ∧ Thread.pc img v = some dest.pc

/-- A scheduling step leaves the whole path in place. Every other accepted
decision shortens the path or consumes an armed timer. -/
theorem motion (F : InstructionFacts l G dest stop)
    (keepTrigger : ∀ {x y file answers}, F.holds x → ¬ stop x.machine →
      (linuxUserVM img G.knows).step x (.trigger file answers) = .next y [] → F.holds y)
    {x n} (path : Path F x n) (before : ¬stop x.machine) :
    Llama2c.Safe l.initial x.machine l.tid l.ports ∧ Advance x.machine ∧ ∀ d, NoOutsidePipeActions d →
      LinuxUser.Engine.step P x.machine d = .reject ∨
      (∃ tid, d = .schedule tid ∧ (linuxUserVM img G.knows).step x d = .next x []) ∨
      ∃ y k, (linuxUserVM img G.knows).step x d = .next y [] ∧ Observed l x.machine d ∧
        Path F y k ∧ k + armedCount y.machine.external < n + armedCount x.machine.external := by
  obtain ⟨u,v,held,ag,run,only,walk,pc⟩ := path
  cases walk with
  | zero => exact (before (F.endpoint held ag run pc)).elim
  | @succ k u mid v body next rest =>
    obtain ⟨_,accepted,_⟩ := G.run_step next ag run {}
    refine ⟨F.safe held,advanceOfProductive (step_next accepted).1 rfl,fun d passive => ?_⟩
    rcases ag.lone_running G run only next d with reject | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,runs,agrees,alone,same⟩ | ⟨file,answers,rfl,_⟩ |
      ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (step_reject.mp reject)
    · exact .inr (.inl ⟨_,rfl,sched⟩)
    · have timers : armedCount y.machine.external = armedCount x.machine.external := by
        unfold armedCount armedTimers
        rw [same.openFiles]
      exact .inr (.inr ⟨_,k,go,F.decode held before go,
        ⟨mid,v,F.keepRun held before go,agrees,runs,alone,rest,pc⟩,by omega⟩)
    · rcases ag.trigger_every file answers with bad | ⟨_,st,dl,tm,_,_,_,go,spent⟩
      · exact .inl (step_reject.mp bad)
      · have moved := (Walk.succ body next rest).expire file st dl tm
        obtain ⟨task,found,phase⟩ := run.user
        have store := ((ag.tasks l.tid _ run.position).user found phase).2.2.2.2.2
        rw [store] at moved
        exact .inr (.inr ⟨_,k+1,go,⟨by simp [callAt],by simp [decodeAt]⟩,
          ⟨_,_,keepTrigger held before go,ag.expired file st dl tm,run.expired ..,
            onlyTask_expiredKernel only file st dl tm,moved,pc⟩,by omega⟩)
    · exact .inl (engine_reap_noExternalZombie pid (F.zombies held))
    · exact .inl (F.network held id event)
    · exact passive.elim

theorem toCut (F : InstructionFacts l G dest stop)
    (keepTrigger : ∀ {x y file answers}, F.holds x → ¬ stop x.machine →
      (linuxUserVM img G.knows).step x (.trigger file answers) = .next y [] → F.holds y)
    (budget : Nat) : ∀ {x n}, Path F x n → n + armedCount x.machine.external ≤ budget →
      ToCut l stop x.machine budget := by
  induction budget with
  | zero =>
    rintro x n ⟨u,v,held,ag,run,_,walk,pc⟩ room
    obtain rfl : n = 0 := by omega
    cases walk
    exact .finish (F.endpoint held ag run pc)
  | succ b ih =>
    intro x n path room
    by_cases ended : stop x.machine
    · exact .finish ended
    obtain ⟨safe,advance,turn⟩ := motion F keepTrigger path ended
    obtain ⟨_, _, _, ag, run, _⟩ := path
    apply ToCut.turn safe advance (facts := StateFacts.of_running ag run)
    intro d passive
    rcases turn d passive with rejected | ⟨tid,rfl,go⟩ | ⟨y,k,go,obs,rest,less⟩
    · exact .inl (.inl rejected)
    · exact .inl (.inr ⟨_,rfl,(step_next go).1⟩)
    · exact .inr ⟨_,(step_next go).1,obs,ih rest (by omega)⟩

/-- A launch-uniform bound for spans certified only on their proper instruction prefixes. -/
theorem leg {carry : Carry} {start : Cut} (G : Image.Instrs engineMachine img) (limit : Nat)
    (admits : ∀ s, Here carry l start s →
      ∃ (F : InstructionFacts l G dest (Here carry l dest)) (x : State img) (n : Nat),
        x.machine = s ∧ Path F x n ∧ n + armedCount x.machine.external ≤ limit) :
    Leg carry l start dest := by
  refine ⟨segmentOfToCut limit ?_⟩
  intro s entered
  obtain ⟨F,x,n,rfl,path,room⟩ := admits s entered
  apply toCut F _ limit path room
  intro x y file answers held before go
  apply F.keepTrigger held <;> assumption

/-- The image-wide certificate also discharges the site-local adapter's input. -/
theorem legOfImage {carry : Carry} {start : Cut} (G : Image.Instrs engineMachine img)
    (loc : ExpiryLocalImage img) (limit : Nat)
    (admits : ∀ s, Here carry l start s →
      ∃ (F : InstructionFacts l G dest (Here carry l dest)) (x : State img) (n : Nat),
        x.machine = s ∧ F.Path x n ∧ n + armedCount x.machine.external ≤ limit) :
    Leg carry l start dest := by
  apply leg G limit
  intro s entered
  obtain ⟨F,x,n,rfl,⟨u,v,_,held,ag,run,only,body,steps,pc,_⟩,room⟩ := admits s entered
  exact ⟨F,x,n,rfl,⟨u,v,held,ag,run,only,Walk.ofImage loc body steps,pc⟩,room⟩

end ProvableZdr.Llama2c.Main.Cleanup.InstructionFacts.SiteLocal
