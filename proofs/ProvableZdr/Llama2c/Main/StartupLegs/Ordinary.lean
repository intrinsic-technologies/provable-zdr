import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Walk
import ProvableZdr.Llama2c.Main.StartupLegs.Walk
import ProvableZdr.Llama2c.Main.StartupLegs.Physical
import ProvableZdr.Llama2c.Main.StartupLegs.Sites
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Spec Concrete CallLegs

private theorem scopeExpired {names k t v} (scope : ScopedSteps Img.image names k t v)
    (walk : LocalExpiry.Walk Img.image k t v) (file st dl tm) :
    ScopedSteps Img.image names k (t.withStore (expiredKernel t.cursor.store file st dl tm))
      (v.withStore (expiredKernel v.cursor.store file st dl tm)) := by
  induction scope with
  | zero => exact .zero _
  | next member step _ ih =>
    cases walk with
    | succ body go tail =>
      cases go.symm.trans step
      exact .next member (BuildTokenizerSampler.stepExpiredOfLocal body step file st dl tm) (ih tail)

private theorem openFilesEnd {names k t v} (path : ScopedSteps Img.image names k t v) :
    v.cursor.store.openFiles = t.cursor.store.openFiles := by
  induction path with
  | zero => rfl
  | next _ step _ ih =>
    apply ih.trans
    rw [thread_step_store step]

/-- The terminal thread's native register and memory postcondition. Its caller
    interprets it at the exact prefix that finished the span. -/
structure OrdinaryPost (l : Launch) (stop : List Decision → Prop) (before : List Decision) where
  accept : Thread KernelData → Prop
  expire : ∀ {t file timer st dl} tm, accept t → t.cursor.store.openFiles.openFiles.get? file = some timer →
    timer.target = .timerfd st → st.timer = .armed dl →
    accept (t.withStore (expiredKernel t.cursor.store file st dl tm))
  finish : ∀ {turns x t}, OutsidePrefix l before turns → x.machine = atPrefix l (before ++ turns) →
    Physical l x.machine → Agrees Img.instrs.lifting x → Running x l.tid t → accept t →
    stop (before ++ turns)

def OrdinaryState (l : Launch) (stop : List Decision → Prop) (names : List Sym) (ds : List Decision) (rank : Nat) : Prop :=
  ∃ (before turns : List Decision) (post : OrdinaryPost l stop before) (x : State Img.image)
    (t v : Thread KernelData) (n : Nat),
    ds = before ++ turns ∧ OutsidePrefix l before turns ∧ x.machine = atPrefix l ds ∧
    Physical l x.machine ∧ Agrees Img.instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid ∧
    ScopedSteps Img.image names n t v ∧ post.accept v ∧ rank = n + armedCount x.machine.external

/-- Follow every ordinary instruction, accepted reschedule and expiry. The
    rank is the residual native length plus the current number of armed timers. -/
theorem scopedUntilOfRun {l stop names} (blocks : Locality.Table names)
    (outside : ∀ name ∈ names, name ∈ startupNames)
    (decode : ∀ {x t}, Agrees Img.instrs.lifting x → Running x l.tid t → t.fn ∈ names →
      Physical l x.machine → ∀ i s, Engine.step P x.machine (.run i) = .next s [] → Observed l x.machine (.run i)) : WalkUntil l stop (OrdinaryState l stop names) := by
  rintro _ _ ⟨ds,turns,post,x,t,v,n,rfl,prefix_,machine,physical,ag,run,only,scope,done_,rfl⟩
  cases scope with
  | zero => exact .inl (post.finish prefix_ machine physical ag run done_)
  | @next n t mid v member step tail =>
    have pc := runningOutside ag run (outside _ member)
    have noReq : publicRequest (atPrefix l (ds++turns)) (atPrefix l (ds++turns)).RIP = none := by
      simp only [outsideSites, Bool.and_eq_true, bne_iff_ne] at pc
      rw [←machine]
      change publicRequest x.machine (Machine.ThreadContext.capture x.machine).RIP = none
      simp only [publicRequest,ite_eq_right pc.1.1.1,ite_eq_right pc.1.1.2,ite_eq_right pc.1.2]
    have advance := Img.instrs.run_step step ag run {}
    obtain ⟨_,first,_⟩ := advance
    refine .inr ⟨n+armedCount x.machine.external,by omega,machine ▸ physical.safe,
      machine ▸ advanceOfProductive (step_next first).1 rfl, machine ▸ StateFacts.of_running ag run,
      noSitesAt (machine ▸ pc),?_⟩
    intro d passive
    rcases ag.lone_running Img.instrs run only step d with bad | ⟨rfl,schedule⟩ |
      ⟨i,y,rfl,go,ru,ay,oy,same⟩ | ⟨file,answers,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (machine ▸ step_reject.mp bad)
    · have actual := (step_next schedule).1
      have extended := prefix_.next (machine ▸ actual) noReq
      refine .inr (.inl ⟨_,rfl,machine ▸ actual,ds,turns++[_],post,x,t,v,n+1,
        List.append_assoc ..,extended.1,?_,physical,ag,run,only,.next member step tail,done_,by omega⟩)
      simpa only [List.append_assoc] using machine.trans extended.2.symm
    · have actual := (step_next go).1
      have extended := prefix_.next (machine ▸ actual) noReq
      have eq : y.machine = atPrefix l ((ds++turns)++[.run i]) := by
        simpa only [List.append_assoc] using extended.2.symm
      have timers : armedCount y.machine.external = armedCount x.machine.external := by
        unfold armedCount armedTimers
        rw [same.openFiles]
      exact .inr (.inr ⟨by rw [←machine,←eq]; exact actual, machine ▸ decode ag run member physical i y.machine actual,
        _,Nat.le_refl _,ds,turns++[_],post,y,mid,v,n,List.append_assoc ..,extended.1,eq,
        physical.next ag run step ay ru,ay,ru,oy,tail,done_,by rw [timers]⟩)
    · rcases ag.trigger_every file answers with bad | ⟨opened,st,dl,tm,found,target,armed,go,spent⟩
      · exact .inl (machine ▸ step_reject.mp bad)
      · let y := expiredState x file st dl tm
        have eqs := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).store
        let all_ := ScopedSteps.next member step tail
        have later := scopeExpired all_ (blocks.walk all_ ag run) file st dl tm
        have endFiles := (openFilesEnd all_).trans (congrArg KernelData.openFiles eqs)
        have last := post.expire tm done_ (by rw [endFiles]; exact found) target armed
        rw [eqs] at later
        have actual := (step_next go).1
        have extended := prefix_.next (machine ▸ actual) noReq
        have eq : y.machine = atPrefix l ((ds++turns)++[.trigger file answers]) := by
          simpa only [List.append_assoc] using extended.2.symm
        exact .inr (.inr ⟨by rw [←machine,←eq]; exact actual,⟨by simp [callAt],by simp [decodeAt]⟩,
          _,Nat.le_refl _,ds,turns++[_],post,y,_,_,n+1,List.append_assoc ..,extended.1,eq,
          physical.expire dl tm found target armed,ag.expired file st dl tm,run.expired ..,
          onlyTask_expiredKernel only file st dl tm,later,last,by dsimp [y]; omega⟩)
    · obtain ⟨_,_,stage,_,_⟩ := physical.kernel.staged
      exact .inl (machine ▸ engine_reap_noExternalZombie pid stage.zombies)
    · exact .inl (machine ▸ engine_network_absent id event (physical.kernel.socketAbsent id))
    · exact passive.elim

theorem scopedUntil {l stop names} (blocks : Locality.Table names)
    (outside : ∀ name ∈ names, name ∈ startupNames)
    (decode : ∀ {x t}, Agrees Img.instrs.lifting x → Running x l.tid t → t.fn ∈ names →
      ∀ i, Observed l x.machine (.run i)) : WalkUntil l stop (OrdinaryState l stop names) :=
  scopedUntilOfRun blocks outside (fun ag run member _ i _ _ => decode ag run member i)

abbrev SpanPost (l : Launch) (b : Cut) := OrdinaryPost l (SiteBoundary l b)
abbrev SpanState (l : Launch) (b : Cut) := OrdinaryState l (SiteBoundary l b)

theorem ordinaryRanked {l b names} (blocks : Locality.Table names)
    (outside : ∀ name ∈ names, name ∈ startupNames)
    (decode : ∀ {x t}, Agrees Img.instrs.lifting x → Running x l.tid t → t.fn ∈ names →
      ∀ i, Observed l x.machine (.run i)) : RankedWalk l b (SpanState l b names) :=
  scopedUntil blocks outside decode

end ProvableZdr.Llama2c.Composition.Startup
