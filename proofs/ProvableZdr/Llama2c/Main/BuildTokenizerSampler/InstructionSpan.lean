import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionHistory
import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Main.BuildTransformer.Interval

namespace ProvableZdr.Llama2c.Main.Cleanup.InstructionFacts
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs

/-- Expiry commutation is needed at the instructions executed before the cut. -/
inductive LocalPath (img : Image KernelData) : Nat → Thread KernelData → Thread KernelData → Prop where
  | nil (u) : LocalPath img 0 u u
  | cons {u v w n} : ExpiryLocal img.code u.cursor.body → u.step img=.next v →
      LocalPath img n v w → LocalPath img (n+1) u w

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {l : Launch}
  {b : Cut} {ds : List Decision} {origin : State img}

theorem LocalPath.toWalk {n u v} (path : LocalPath img n u v) : LocalExpiry.Walk img n u v := by
  induction path with
  | nil => exact .zero _
  | cons local_ step _ ih => exact .succ local_ step ih

theorem LocalPath.ofWalk {n u v} (walk : LocalExpiry.Walk img n u v) : LocalPath img n u v := by
  induction walk with
  | zero => exact .nil _
  | succ local_ step _ ih => exact .cons local_ step ih

theorem LocalPath.ofPrefixes {n u v} (run : StepsN img n u v)
    (loc : ∀ {j t}, StepsN img j u t → j<n → ExpiryLocal img.code t.cursor.body) : LocalPath img n u v :=
  ofWalk (LocalExpiry.Walk.ofSteps run loc)

theorem LocalPath.ofImage (image : ExpiryLocalImage img) {n u v} (run : StepsN img n u v)
    (loc : ExpiryLocal img.code u.cursor.body) : LocalPath img n u v :=
  ofWalk (LocalExpiry.Walk.ofImage image loc run)

theorem LocalPath.expired {n u v} (path : LocalPath img n u v) (file state deadline time) :
    LocalPath img n (u.withStore (expiredKernel u.cursor.store file state deadline time))
      (v.withStore (expiredKernel v.cursor.store file state deadline time)) :=
  ofWalk (path.toWalk.expire file state deadline time)

/-- Indexed physical resources supplied by the interval owner. All transition
requirements stop when the destination is first reached, including triggers at
a public allocator entry. -/
structure SpanFacts (l : Launch) (G : Image.Instrs engineMachine img)
    (b : Cut) (ds : List Decision) where
  holds : List Decision → State img → Prop
  safe : ∀ {p y}, holds p y → Llama2c.Safe l.initial y.machine l.tid l.ports
  network : ∀ {p y}, holds p y → ∀ id event, Engine.step P y.machine (.network id event)=.reject
  zombies : ∀ {p y}, holds p y → NoExternalZombie y.machine.external
  outside : ∀ {p y}, holds p y → ¬Here carry l b y.machine →
    publicRequest y.machine (Machine.ThreadContext.capture y.machine).RIP=none
  sites : ∀ {p y}, holds p y → ¬Here carry l b y.machine → SiteFacts l (ds++p)
  observe : ∀ {p y i}, holds p y → ¬Here carry l b y.machine → Observed l y.machine (.run i)
  keepRun : ∀ {p y z i}, holds p y → ¬Here carry l b y.machine →
    (linuxUserVM img G.knows).step y (.run i)=.next z [] → holds (p++[.run i]) z
  keepSchedule : ∀ {p y}, holds p y → ¬Here carry l b y.machine →
    (linuxUserVM img G.knows).step y (.schedule l.tid)=.next y [] → holds (p++[.schedule l.tid]) y
  keepTrigger : ∀ {p y z f a}, holds p y → ¬Here carry l b y.machine →
    (linuxUserVM img G.knows).step y (.trigger f a)=.next z [] → holds (p++[.trigger f a]) z
  endpoint : ∀ {p y}, holds p y → OutsidePrefix l ds p → atPrefix l (ds++p)=y.machine →
    (Machine.ThreadContext.capture y.machine).RIP=b.pc → SiteBoundary l b (ds++p)

namespace SpanFacts
variable {F : SpanFacts l G b ds}

def Cursor (F : SpanFacts l G b ds) (start : State img) (p : List Decision) (y : State img) (n : Nat) : Prop :=
  Travel G start (fun s => ¬Here carry l b s) p y ∧ F.holds p y ∧
    ∃ u v, Agrees G.lifting y ∧ Running y l.tid u ∧ OnlyTask y.machine l.tid ∧
      LocalPath img n u v ∧ Thread.pc img v=some b.pc

private theorem transition {p y n} (h : F.Cursor origin p y n)
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted) (start : atPrefix l ds=origin.machine)
    (before : ¬Here carry l b y.machine) :
    0<n ∧ Advance y.machine ∧ ∀ d, NoOutsidePipeActions d → Engine.step P y.machine d=.reject ∨ ∃ z k,
      Engine.step P y.machine d=.next z.machine [] ∧ Observed l y.machine d ∧ F.Cursor origin (p++[d]) z k ∧
      ((d=.schedule l.tid ∧ z.machine=y.machine) ∨ k+armedCount z.machine.external<n+armedCount y.machine.external) := by
  obtain ⟨walk,held,u,v,ag,run,only,path,pc⟩ := h
  have away := F.outside held before
  cases path with
  | nil =>
    obtain ⟨_,found,phase⟩ := run.user
    obtain ⟨_,_,_,bd,_,_⟩ := (ag.tasks l.tid _ run.position).user found phase
    have rip := Option.some.inj ((G.lifting.resumes bd).1.symm.trans pc)
    obtain ⟨history,state⟩ := walk.outsidePrefix normal start
    exact (before (state ▸ (F.endpoint held history state rip).1)).elim
  | @cons u v w n loc step rest =>
    obtain ⟨_,go,_⟩ := G.run_step step ag run {}
    refine ⟨by omega,advanceOfProductive (step_next go).1 rfl,fun d passive => ?_⟩
    rcases ag.lone_running G run only step d with rej|⟨rfl,sched⟩|⟨i,z,rfl,moved,runs,agrees,alone,same⟩|
      ⟨f,a,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,event,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (step_reject.mp rej)
    · exact .inr ⟨_,_,(step_next sched).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
        ⟨walk.next before away sched,F.keepSchedule held before sched,_,_,ag,run,only,.cons loc step rest,pc⟩,
        .inl ⟨rfl,rfl⟩⟩
    · have count : armedCount z.machine.external=armedCount y.machine.external := by
        unfold armedCount armedTimers; rw [same.openFiles]
      exact .inr ⟨_,_,(step_next moved).1,F.observe held before,
        ⟨walk.next before away moved,F.keepRun held before moved,_,_,agrees,runs,alone,rest,pc⟩,.inr (by omega)⟩
    · rcases ag.trigger_every f a with reject|⟨_,st,dl,tm,_,_,_,fired,spent⟩
      · exact .inl (step_reject.mp reject)
      have shifted := (LocalPath.cons loc step rest).expired f st dl tm
      have store : u.cursor.store=y.machine.external := by
        obtain ⟨_,found,user⟩ := run.user
        exact ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
      exact .inr ⟨_,_,(step_next fired).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
        ⟨walk.next before away fired,F.keepTrigger held before fired,_,_,ag.expired f st dl tm,
          (by rw [store]; exact run.expired ..),onlyTask_expiredKernel only f st dl tm,shifted,pc⟩,.inr (by omega)⟩
    · exact .inl (engine_reap_noExternalZombie pid (F.zombies held))
    · exact .inl (F.network held id event)
    · exact passive.elim

theorem game {p y n k} (h : F.Cursor origin p y n)
    (normal : (Ladder.trace P l.initial ds).ending=.exhausted) (start : atPrefix l ds=origin.machine)
    (room : n+armedCount y.machine.external≤k) : ToCut l (Here carry l b) y.machine k := by
  induction k using Nat.strongRecOn generalizing p y n with
  | ind k ih =>
    by_cases done_ : Here carry l b y.machine
    · exact .finish done_
    obtain ⟨positive,adv,more⟩ := transition h normal start done_
    obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
    apply ToCut.turn (F.safe h.2.1) adv (facts := by
      obtain ⟨_, _, ag, run, _⟩ := h.2.2
      exact StateFacts.of_running ag run)
    intro d passive
    rcases more d passive with no|⟨z,r,go,obs,next,idle|decrease⟩
    · exact .inl (.inl no)
    · exact .inl (.inr ⟨_,idle.1,idle.2 ▸ go⟩)
    · exact .inr ⟨_,go,obs,ih j (by omega) next (by omega)⟩

/-- The same decision-indexed execution yields a uniform segment and its
first-cut handoff. The site induction uses all accepted turns from the launch. -/
theorem legAndInterval {a : Cut} (different : a.pc≠b.pc) (limit : Nat)
    (admits : ∀ ds, (Ladder.trace P l.initial ds).ending=.exhausted → SiteBoundary l a ds →
      ∃ (F : SpanFacts l G b ds) (x : State img) (n : Nat), atPrefix l ds=x.machine ∧
        F.Cursor x [] x n ∧ n+armedCount x.machine.external≤limit) :
    Leg carry l a b ∧ SiteInterval l a (some b) := by
  constructor
  · refine ⟨segmentOfToCut limit ?_⟩
    intro s here
    obtain ⟨ds,H,normal,rfl,cut⟩ := here.2.1
    obtain ⟨F,x,n,state,live,room⟩ := admits ds normal ⟨here,H,cut⟩
    exact state ▸ game live normal state room
  · let inside (es : List Decision) := ∃ (ds p : List Decision) (F : SpanFacts l G b ds)
        (x y : State img) (n : Nat), es=ds++p ∧ (Ladder.trace P l.initial ds).ending=.exhausted ∧
        atPrefix l ds=x.machine ∧ F.Cursor x p y n ∧ ¬Here carry l b y.machine
    apply intervalOfSteps inside
    · intro ds start normal
      obtain ⟨F,x,n,state,live,_⟩ := admits ds normal start
      refine ⟨ds,[],F,x,x,n,by simp,normal,state,live,?_⟩
      intro dest
      exact different ((state ▸ start.1.1.1.rip).symm.trans dest.1.1.rip)
    · rintro _ ⟨ds,p,F,x,y,n,rfl,normal,state,live,before⟩
      exact F.sites live.2.1 before
    · rintro _ d t es ⟨ds,p,F,x,y,n,rfl,normal,state,live,before⟩ accepted _
      obtain ⟨_,_,move⟩ := transition live normal state before
      have here := (live.1.outsidePrefix normal state).2
      rw [here] at accepted
      rcases move d (Composition.noOutsidePipeActions_of_ne fun _ hid => by
          subst hid
          exact engine_externalPipeEnd_ne_next accepted) with reject|⟨z,k,go,_,next,_⟩
      · rw [reject] at accepted; cases accepted
      by_cases done_ : Here carry l b z.machine
      · obtain ⟨walk,finish⟩ := next.1.outsidePrefix normal state
        exact .inr ⟨b,rfl,by simpa only [List.append_assoc] using F.endpoint next.2.1 walk finish done_.1.1.rip⟩
      · exact .inl ⟨ds,p++[d],F,x,z,k,List.append_assoc ..,normal,state,next,done_⟩

end SpanFacts
end ProvableZdr.Llama2c.Main.Cleanup.InstructionFacts
