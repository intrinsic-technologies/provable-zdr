import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModePosition
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler

open X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng

private theorem afterReturnTrigger {l s f a t}
    (here : Here carry l .samplerBack s) (go : Engine.step P s (.trigger f a)=.next t []) :
    Here carry l .samplerBack t ∧ reg t .rsp=reg s .rsp := by
  obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
  let s := atPrefix l ds
  let d := Decision.trigger f a
  rcases engine_trigger_every P s f a with rejected|⟨timer,st,dl,tm,get,target,armed,fire,_⟩
  · rw [rejected] at go; cases go
  rw [fire] at go
  cases go
  let e : Expiration := ⟨f,st,dl,tm⟩
  let z := e.atState s
  have hist : ReturnStores s.external z.external := .expire .start get target armed tm
  have away : publicRequest s s.RIP=none := by
    change publicRequest s (ThreadContext.capture s).RIP=none
    rw [here.1.1.rip]; rfl
  obtain ⟨span,state⟩ := (OutsidePrefix.start ex).next (d:=d) (by simpa only [List.append_nil] using fire)
    (by simpa only [List.append_nil] using away)
  change OutsidePrefix l ds [d] at span
  change atPrefix l (ds++[d])=z at state
  have wordFrame : ReturnStores s.external (atPrefix l (ds++[d])).external := state ▸ hist
  have saved : Saved l .samplerBack (ds++[d]) :=
    savedOnMain (by decide) (by decide) (a:=.samplerBack) cut.saved
      (by rw [state]; rfl) trivial (fun _ _ _ _ w => wordFrame.words w)
  have src := (ModeSource.start cut here.1).expired e ⟨timer,get,target,armed⟩
  obtain ⟨tok,fields,_,allocated,apart⟩ := src.object
  have extra : SamplerBackSlot l (ds++[d]) H (atPrefix l (ds++[d])) := by
    rw [state]
    exact ⟨tok,fields,cut.closed.travel ⟨[d],rfl⟩ span.noEntry,allocated,apart⟩
  have re := cut.reentry
  have reentry : Reentry z := ⟨re.cpl,re.thread,re.processor.external _,re.syscall.external _,
    fun img linked task selected => re.code img linked task selected⟩
  have boundary : SiteBoundary l .samplerBack (ds++[d]) := wordFrame.boundary cut (by decide) here.1 span
    (state ▸ here.1.1.current) (state ▸ here.1.1.user) (state ▸ here.1.1.rip)
    trivial cut.budget (state ▸ reentry) saved ⟨extra,ReceiptPagesAt.afterGap cut.extra.2
      (OrdinaryTravel.noReturn span.noEntry cut.closed.noCrossing)⟩
  change Here carry l .samplerBack z ∧ _
  exact ⟨state ▸ boundary.1,rfl⟩

private theorem beginsWithRun {n} {u v : Thread KernelData}
    (path : StepsN Img.image n u v) (different : u.fn≠v.fn) : ∃ w, u.step Img.image=.next w := by
  cases path with
  | zero => exact (different rfl).elim
  | succ head _ => exact ⟨_,head⟩

private theorem countAtSamplerReturn {l s d t es} (here : Here carry l .samplerBack s)
    (nt : ∀ f a, d≠.trigger f a) (next : Engine.step P s d=.next t es) :
    armedCount t.external≤armedCount s.external := by
  obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
  obtain ⟨_,x,init,_,act,only⟩ := modeStartAt ds ex ⟨here,H,cut⟩
  obtain ⟨_,_,program⟩ := (ModeSource.start cut here.1).enter
  obtain ⟨_,step⟩ := beginsWithRun program.walk.steps (by exact (by decide : "main"≠"chat"))
  have k : KernelFacts l x.machine := init.state ▸ cut.kernel
  rw [init.state] at next ⊢
  rcases act.agrees.lone_running Img.instrs act.running only step d with rejected | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,_,_,_,same⟩ | ⟨f,a,rfl,_⟩ | ⟨p,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,_⟩
  · rw [step_reject.mp rejected] at next; contradiction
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

/-- At the matching malloc return, every further accepted timer retains main's
actual heap and caller. The only remaining budget covers launch's armed timers. -/
theorem samplerReturnContinuation {l entry s} (stop : RowStop l .sampler entry s) :
    ExpiryContinuation l (RowStop l .sampler entry) s (armedCount l.initial.external) := by
  let inv : ExpiryInvariant l (RowStop l .sampler entry) := {
    live := fun z _ => RowStop l .sampler entry z
    facts := fun finished before => (before finished).elim
    turn := fun finished => .inl finished
    count := fun finished nt go => countAtSamplerReturn finished.1 nt go
    expiry := fun finished go => by
      obtain ⟨here,sp⟩ := afterReturnTrigger finished.1 go
      exact ⟨here,sp.trans finished.2⟩ }
  obtain ⟨ds,H,_,rfl,cut⟩ := stop.1.2.1
  exact ⟨inv,0,stop,by simpa only [Nat.zero_add] using cut.kernel.armedBound⟩

theorem externalAtSamplerReturn {l entry x d b} (stop : RowStop l .sampler entry x.machine)
    (ag : Agrees Img.instrs.lifting x) (room : armedCount l.initial.external≤b) (ext : External d) :
    Engine.step P x.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧ ExpiryContinuation l (RowStop l .sampler entry) y.machine b := by
  obtain ⟨ds,H,_,state,cut⟩ := stop.1.2.1
  have k : KernelFacts l x.machine := state ▸ cut.kernel
  cases d with
  | reapExternal p =>
    obtain ⟨_,_,single,_,_⟩ := k.staged
    exact .inl (engine_reap_noExternalZombie p single.zombies)
  | network id event => exact .inl (engine_network_absent id event (k.socketAbsent id))
  | trigger f a =>
    rcases ag.trigger_every f a with rejected|⟨_,_,_,_,_,_,_,go,_⟩
    · exact .inl (step_reject.mp rejected)
    obtain ⟨here,sp⟩ := afterReturnTrigger stop.1 (step_next go).1
    obtain ⟨inv,j,held,bound⟩ := samplerReturnContinuation (entry:=entry) ⟨here,sp.trans stop.2⟩
    exact .inr ⟨f,a,_,rfl,go,inv,j,held,Nat.le_trans bound room⟩
  | _ => contradiction

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
