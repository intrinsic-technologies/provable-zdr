import ProvableZdr.Llama2c.Main.StartupLegs.InitState

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs
open Mallocng.ScratchDepth.Interior

theorem InitPoint.schedule {l c ds x k tid} (p : InitPoint l c ds x) (away : ¬OrdinaryTravel.HeapEntry l ds)
    (go : Status.vm.step x (.schedule tid) = .next x [])
    (stay : ∀ ds, InitPoint l c ds x → InitState l ds (k+1)) :
    Motion l (InitState l) ds k (.schedule tid) := by
  have actual := (step_next go).1
  exact .inr (.inl ⟨_,rfl,p.state ▸ actual,stay _ (p.next away actual p.physical p.es)⟩)

theorem InitPoint.trigger {l c ds x k n} (p : InitPoint l c ds x) (away : ¬OrdinaryTravel.HeapEntry l ds)
    (ag : Agrees Img.instrs.lifting x) (rank : k+1 = n+armedCount x.machine.external)
    (file answers)
    (resume : ∀ ds {opened st dl} tm,
      x.machine.external.openFiles.openFiles.get? file = some opened → opened.target = .timerfd st →
      st.timer = .armed dl → InitPoint l c ds (expiredState x file st dl tm) →
      InitState l ds (n+armedCount (expiredKernel x.machine.external file st dl tm))) :
    Motion l (InitState l) ds k (.trigger file answers) := by
  rcases ag.trigger_every file answers with bad | ⟨opened,st,dl,tm,found,target,armed,go,spent⟩
  · exact .inl (p.state ▸ step_reject.mp bad)
  · have actual := (step_next go).1
    have py := p.next (y:=expiredState x file st dl tm) away actual
      (p.physical.expire dl tm found target armed) p.es
    refine .inr (.inr ⟨by rw [←p.state,←py.state]; exact actual,⟨by simp [callAt],by simp [decodeAt]⟩,
      _,by dsimp only [expiredState] at spent; omega,resume _ tm found target armed py⟩)

theorem InitPoint.reap {l c ds x k} (p : InitPoint l c ds x) (pid) :
    Motion l (InitState l) ds k (.reapExternal pid) := by
  obtain ⟨_,_,one,_,_⟩ := p.physical.kernel.staged
  exact .inl (p.state ▸ engine_reap_noExternalZombie pid one.zombies)

theorem InitPoint.network {l c ds x k} (p : InitPoint l c ds x) (id event) :
    Motion l (InitState l) ds k (.network id event) :=
  .inl (p.state ▸ engine_network_absent id event (p.physical.kernel.socketAbsent id))

theorem initUserTrigger {l c ds x t rs n k} (p : InitPoint l c ds x) (u : InitUser l x t)
    (path : InitSteps l c n rs t) (rank : k+1 = n+armedCount x.machine.external) (file answers) :
    Motion l (InitState l) ds k (.trigger file answers) := by
  apply p.trigger (noHeapAt (p.state ▸ u.outside)) u.agrees rank file answers
  intro later opened st dl tm found target armed py
  have store := (runningRel u.agrees u.running).store
  have shift := (Shifted.start t).afterTimer tm (store ▸ found) target armed
  rw [store] at shift
  let y := expiredState x file st dl tm
  have ay := u.agrees.expired file st dl tm
  have run := u.running.expired file st dl tm
  exact .run py ⟨ay,run,onlyTask_expiredKernel u.only file st dl tm,u.scope,u.caller⟩
    (restartInit Locality.initTable path shift ay run u.scope)

end ProvableZdr.Llama2c.Composition.Startup
