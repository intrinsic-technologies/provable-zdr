import ProvableZdr.Llama2c.RunState.Machine.ReturnTrigger
import ProvableZdr.Llama2c.Main.LegPlans.Builders

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Main

set_option maxRecDepth 18000

private theorem firstInstruction {t u n} (path : StepsN Img.image n t u) (different : t.label ≠ u.label) :
    ∃ z, t.step Img.image = .next z := by
  cases path with
  | zero => exact (different rfl).elim
  | succ step _ => exact ⟨_,step⟩

private theorem nextAtBack {l s} (here : Here carry l .transformerBack s) :
    ∃ (x : LinuxUserProofs.VM.State Img.image) (u v : Thread KernelData), x.machine=s ∧
      Agrees Img.instrs.lifting x ∧ Running x l.tid u ∧ OnlyTask s l.tid ∧ u.step Img.image=.next v := by
  obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
  let s := atPrefix l ds
  let v := argsOf (ThreadContext.capture s)
  have slot : BuildTokenizerSampler.TransformerBackSlot l ds H s := cut.extra
  let u := LegPlans.bodyAt 17 (Img.Fn.main.b17 Img.place_main) v s.external []
  obtain ⟨t,found,ag,run,only⟩ := enterCutNil here Img.instrs
  have join : Thread.enter Img.image Cut.transformerBack.block.1 Cut.transformerBack.block.2 v s.external []=some u :=
    Thread.enter_of_blocks (b:=17) Llama2c.Main.lookup
      (show (Img.Fn.main.ir Img.place_main).blocks 17=some (Img.Fn.main.b17 Img.place_main) from rfl) v s.external []
  cases Option.some.inj (join.symm.trans found)
  have sp : word v 4=reg s .rsp := argsOf_get64 _ 4 (by decide)
  have lim : (word v 12).setWidth 32=512 := by
    have reg12 : word v 12=reg s .r12 := argsOf_get64 _ 12 (by decide)
    rw [reg12,slot.steps];rfl
  have field_ : Word s (reg s .rsp+104) 4 4096 := here.1.2.1.1
  have read := field_.readable (by decide)
  have value := BuildTokenizerSampler.loadOfWord read (by decide) (field_.bound (by decide)) field_ (by decide)
  obtain ⟨w,⟨_,_,path⟩,_⟩ := LegPlans.stepLimit v s.external [] lim (sp ▸ read) (sp ▸ value)
  obtain ⟨z,next⟩ := firstInstruction path (by exact (by decide : (17 : Nat) ≠ 19))
  exact ⟨_,u,z,rfl,ag,run,only,next⟩

private theorem countAtReturn {l s d t es} (here : Here carry l .transformerBack s)
    (nt : ∀ f a, d≠.trigger f a) (next : Engine.step P s d=.next t es) :
    armedCount t.external≤armedCount s.external := by
  obtain ⟨x,u,v,rfl,ag,run,only,inst⟩ := nextAtBack here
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
  · exact (engine_externalPipeEnd_ne_next next).elim

/-- The completed row reserves exactly the potentially armed timers at launch. -/
theorem stateReturnContinuation {l entry s} (stop : RowStop l .state entry s) :
    ExpiryContinuation l (RowStop l .state entry) s (armedCount l.initial.external) := by
  let I : ExpiryInvariant l (RowStop l .state entry) := {
    live := fun z _ => RowStop l .state entry z
    facts := fun finished before => (before finished).elim
    turn := fun finished => .inl finished
    count := fun finished nt go => countAtReturn finished.1 nt go
    expiry := fun finished go => by
      obtain ⟨here,sp⟩ := backAfterTrigger finished.1 go
      exact ⟨here,sp.trans finished.2⟩ }
  obtain ⟨ds,H,_,rfl,cut⟩ := stop.1.2.1
  exact ⟨I,0,stop,by simpa only [Nat.zero_add] using cut.kernel.armedBound⟩

theorem stateReturnExternal {l entry x d b} (stop : RowStop l .state entry x.machine)
    (ag : Agrees Img.instrs.lifting x) (room : armedCount l.initial.external≤b) (ext : External d) :
    Engine.step P x.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧ ExpiryContinuation l (RowStop l .state entry) y.machine b := by
  obtain ⟨ds,H,_,state,cut⟩ := stop.1.2.1
  have k : KernelFacts l x.machine := state ▸ cut.kernel
  cases d with
  | reapExternal p =>
    obtain ⟨_,_,single,_,_⟩ := k.staged
    exact .inl (engine_reap_noExternalZombie p single.zombies)
  | network id ev => exact .inl (engine_network_absent id ev (k.socketAbsent id))
  | trigger f a =>
    rcases ag.trigger_every f a with rej|⟨_,_,_,_,_,_,_,go,_⟩
    · exact .inl (step_reject.mp rej)
    obtain ⟨here,sp⟩ := backAfterTrigger stop.1 (step_next go).1
    obtain ⟨I,j,live,bound⟩ := stateReturnContinuation (entry:=entry) ⟨here,sp.trans stop.2⟩
    exact .inr ⟨f,a,_,rfl,go,I,j,live,Nat.le_trans bound room⟩
  | _ => contradiction

end ProvableZdr.Llama2c.RunState.Machine
