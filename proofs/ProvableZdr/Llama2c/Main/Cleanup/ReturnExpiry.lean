import ProvableZdr.Llama2c.Main.Cleanup.DestructorHandoff
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Main has resumed at the instruction following a destructor call. -/
inductive AfterFree : Cut → Prop where
  | sampler : AfterFree .samplerFreed
  | tokenizer : AfterFree .tokenizerFreed
  | transformer : AfterFree .transformerFreed

private theorem savedAfterTimer {l c ds d t} (back : AfterFree c) (saved : Saved l c ds)
    (same : reg t .rsp=reg (atPrefix l ds) .rsp) (state : atPrefix l (ds++[d])=t)
    (stores : ReturnStores (atPrefix l ds).external t.external) : Saved l c (ds++[d]) := by
  cases back <;> obtain ⟨entry,tail,history,main,_,depth,ret,bank⟩ := saved
  all_goals
    refine ⟨entry,tail++[d],(congrArg (· ++ [d]) history).trans (List.append_assoc ..),main,trivial,?_,?_,?_⟩
    · rw [state,same]; exact depth
    · rw [state]; exact stores.words ret
    · intro a member; rw [state]; exact stores.words (bank a member)

private theorem extraAfterTimer {l H ds c file timer st dl tm} (back : AfterFree c)
    (cut : CutState l c ds H) (found : (atPrefix l ds).external.openFiles.openFiles.get? file=some timer)
    (target : timer.target=.timerfd st) (armed : st.timer=.armed dl) {d}
    (state : atPrefix l (ds++[d])={(atPrefix l ds) with external:=expiredKernel (atPrefix l ds).external file st dl tm}) :
    CutExtra c l (ds++[d]) H (atPrefix l (ds++[d])) := by
  let s := atPrefix l ds
  let z := {s with external:=expiredKernel s.external file st dl tm}
  have hist : ReturnStores s.external z.external := .expire .start found target armed tm
  rw [state]
  have mem : DestructorMemory l H s z (reg s .rsp) := by
    refine ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun h => h,?_⟩
    rintro ⟨table,entry,description,sel,fd,get,kind⟩
    exact ⟨table,entry,description,sel,fd,expiredKernel_static _ _ _ get (.inl ⟨_,kind⟩) _ _ _ _ tm found target,kind⟩
  cases back with
  | sampler =>
    obtain ⟨res,obj,t,sorted,tokens⟩ := cut.extra
    exact ⟨res.retime hist,mem.transformer obj obj.object,t,sorted,
      mem.tokenizer tokens (heapAfterExpiry cut.heap.inv file st dl tm) tokens.object⟩
  | tokenizer =>
    obtain ⟨res,obj⟩ := cut.extra
    exact ⟨res.retime hist,mem.transformer obj obj.object⟩
  | transformer => exact ⟨cut.extra.1.retime hist,cut.extra.2⟩


/-- A timer after the physical RET leaves the very same returned stack and
    extends the launch trace by its actual trigger decision. -/
private theorem hereAfterTrigger {l c s file answers t} (back : AfterFree c)
    (here : Here carry l c s) (go : Engine.step P s (.trigger file answers)=.next t []) :
    Here carry l c t ∧ reg t .rsp=reg s .rsp := by
  obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
  let s := atPrefix l ds
  let d := Decision.trigger file answers
  rcases engine_trigger_every P s file answers with rej|⟨timer,st,dl,tm,found,target,armed,fire,_⟩
  · rw [rej] at go; cases go
  rw [fire] at go; cases go
  let z := {s with external:=expiredKernel s.external file st dl tm}
  have hist : ReturnStores s.external z.external := .expire .start found target armed tm
  have away : publicRequest s s.RIP=none := by
    change publicRequest s (ThreadContext.capture s).RIP=none
    rw [here.1.1.rip]
    cases back <;> rfl
  obtain ⟨span,state⟩ := (OutsidePrefix.start ex).next (d:=d) (by simpa only [List.append_nil] using fire)
    (by simpa only [List.append_nil] using away)
  change OutsidePrefix l ds [d] at span
  change atPrefix l (ds++[d])=z at state
  have re := cut.reentry
  have later : Reentry z := ⟨re.cpl,re.thread,re.processor.external _,re.syscall.external _,fun img linked task selected => re.code img linked task selected⟩
  have stores : ReturnStores s.external (atPrefix l (ds++[d])).external := state ▸ hist
  have bd : SiteBoundary l c (ds++[d]) := stores.boundary cut (by cases back <;> decide) here.1 span
    (state ▸ here.1.1.current) (state ▸ here.1.1.user) (state ▸ here.1.1.rip)
    (by cases back <;> trivial) cut.budget (state ▸ later)
    (savedAfterTimer back cut.saved (t:=z) rfl state hist) (extraAfterTimer back cut found target armed state)
  refine ⟨?_,rfl⟩
  change Here carry l c z
  rw [←state]
  exact bd.1

private theorem nextCleanupInstruction (k : LegPlans.Cleanup) {l ds H}
    (here : Here carry l (Cleanup.source k) (atPrefix l ds))
    (cut : CutState l (Cleanup.source k) ds H) :
    ∃ (x : State Img.image) (u v : Thread KernelData), x.machine=atPrefix l ds ∧ Agrees Img.instrs.lifting x ∧
      Running x l.tid u ∧ OnlyTask (atPrefix l ds) l.tid ∧ u.step Img.image=.next v := by
  let s := atPrefix l ds
  let v := argsOf (ThreadContext.capture s)
  obtain ⟨u,found,ag,run,only⟩ := enterCutNil here Img.instrs
  cases Option.some.inj ((Cleanup.start k s).symm.trans found)
  obtain ⟨read,write⟩ := Cleanup.locations k cut .start
  obtain ⟨_,_,_,steps⟩ := Cleanup.program k v s.external read write
  cases steps with | succ step _ => exact ⟨_,_,_,rfl,ag,run,only,step⟩

private theorem nextInstruction {l c s} (back : AfterFree c) (here : Here carry l c s) :
    ∃ (x : State Img.image) (u v : Thread KernelData), x.machine=s ∧ Agrees Img.instrs.lifting x ∧
      Running x l.tid u ∧ OnlyTask s l.tid ∧ u.step Img.image=.next v := by
  obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
  let s := atPrefix l ds
  let v := argsOf (ThreadContext.capture s)
  cases back with
  | sampler => exact nextCleanupInstruction .tokenizer here cut
  | tokenizer => exact nextCleanupInstruction .transformer here cut
  | transformer =>
    obtain ⟨ag,run,only⟩ := Epilogue.admitted here Img.instrs
    obtain ⟨read,pc⟩ := Epilogue.stack cut.saved
    have sp : word v 4=reg s .rsp := argsOf_get64 _ 4 (by decide)
    obtain ⟨_,_,steps⟩ := Epilogue.walk v s.external (fun k hk => sp ▸ read k hk) (by rw [sp]; exact pc)
    cases steps with | succ step _ => exact ⟨_,_,_,rfl,ag,run,only,step⟩

private theorem countAtReturn {l c s d t es} (back : AfterFree c) (here : Here carry l c s)
    (nt : ∀ f a, d≠.trigger f a) (next : Engine.step P s d=.next t es) :
    armedCount t.external≤armedCount s.external := by
  obtain ⟨x,u,v,rfl,ag,run,only,inst⟩ := nextInstruction back here
  obtain ⟨ds,H,_,state,cut⟩ := here.2.1
  have k : KernelFacts l x.machine := state ▸ cut.kernel
  rcases ag.lone_running Img.instrs run only inst d with rej | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,_,_,_,same⟩ | ⟨f,a,rfl,_⟩ | ⟨p,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,_⟩
  · rw [step_reject.mp rej] at next; contradiction
  · rw [(step_next sched).1] at next; cases next; exact Nat.le_refl _
  · rw [(step_next go).1] at next; cases next
    unfold armedCount armedTimers
    rw [same.openFiles]
    exact Nat.le_refl _
  · exact (nt f a rfl).elim
  · obtain ⟨_,_,single,_,_⟩ := k.staged
    rw [engine_reap_noExternalZombie p single.zombies] at next; contradiction
  · rw [engine_network_absent id e (k.socketAbsent id)] at next; contradiction
  · exact (LinuxUserProofs.engine_externalPipeEnd_ne_next next).elim

/-- At the terminal machine the ordinary rank is zero. The reserve covers
    exactly the outstanding timers allowed by this launch. -/
theorem AfterFree.continuation {l site entry s}
    (back : AfterFree (Site.back site)) (stop : RowStop l site entry s) :
    ExpiryContinuation l (RowStop l site entry) s (armedCount l.initial.external) := by
  let I : ExpiryInvariant l (RowStop l site entry) := {
    live := fun z _ => RowStop l site entry z
    facts := fun done_ before => (before done_).elim
    turn := fun finished => .inl finished
    count := fun finished nt go => countAtReturn back finished.1 nt go
    expiry := fun finished go => by
      obtain ⟨here,sp⟩ := hereAfterTrigger back finished.1 go
      exact ⟨here,sp.trans finished.2⟩ }
  obtain ⟨ds,H,_,rfl,cut⟩ := stop.1.2.1
  exact ⟨I,0,stop,by simpa only [Nat.zero_add] using cut.kernel.armedBound⟩

theorem AfterFree.externalStep {l site entry x d b}
    (back : AfterFree (Site.back site)) (stop : RowStop l site entry x.machine)
    (ag : Agrees Img.instrs.lifting x) (room : armedCount l.initial.external≤b) (ext : External d) :
    Engine.step P x.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧ ExpiryContinuation l (RowStop l site entry) y.machine b := by
  obtain ⟨ds,H,ex,state,cut⟩ := stop.1.2.1
  have k : KernelFacts l x.machine := state ▸ cut.kernel
  cases d with
  | reapExternal p =>
    obtain ⟨_,_,single,_,_⟩ := k.staged
    exact .inl (engine_reap_noExternalZombie p single.zombies)
  | network id ev => exact .inl (engine_network_absent id ev (k.socketAbsent id))
  | trigger f a =>
    rcases ag.trigger_every f a with rej|⟨_,_,_,_,_,_,_,go,_⟩
    · exact .inl (step_reject.mp rej)
    obtain ⟨here,sp⟩ := hereAfterTrigger back stop.1 (step_next go).1
    obtain ⟨I,j,live,bound⟩ := back.continuation (entry:=entry) ⟨here,sp.trans stop.2⟩
    exact .inr ⟨f,a,_,rfl,go,I,j,live,Nat.le_trans bound room⟩
  | _ => contradiction

private theorem afterSamplerOrTransformer {site} (back : site=Site.freeSampler ∨ site=Site.freeTransformer) :
    AfterFree site.back := back.elim (fun h => h ▸ .sampler) (fun h => h ▸ .transformer)

theorem destructorReturnContinuation {l site entry s}
    (back : site=Site.freeSampler ∨ site=Site.freeTransformer) (stop : RowStop l site entry s) :
    ExpiryContinuation l (RowStop l site entry) s (armedCount l.initial.external) :=
  (afterSamplerOrTransformer back).continuation stop

theorem externalAtDestructorReturn {l site entry x d b}
    (back : site=Site.freeSampler ∨ site=Site.freeTransformer) (stop : RowStop l site entry x.machine)
    (ag : Agrees Img.instrs.lifting x) (room : armedCount l.initial.external≤b) (ext : External d) :
    Engine.step P x.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧ ExpiryContinuation l (RowStop l site entry) y.machine b :=
  (afterSamplerOrTransformer back).externalStep stop ag room ext

end ProvableZdr.Llama2c.Main.Cleanup
