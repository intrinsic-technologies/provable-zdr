import ProvableZdr.Llama2c.Main.StartupLegs.InitDecisions
import ProvableZdr.Llama2c.Main.StartupLegs.TlsReply

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs

/-- At a pending TLS call, the residual native game answers every reply. Its
    own transcript supplies the syscall kind before transport to the resumed VM. -/
theorem pendingInit {l c ds x n rs} (K : TaskTransport l) (p : InitPoint l c ds x) (w : InitWait l c n rs x) :
    ∃ k, n+1+armedCount x.machine.external=k+1 ∧
      Llama2c.Safe l.initial (atPrefix l ds) l.tid l.ports ∧ Advance (atPrefix l ds) ∧
      SiteFacts l ds ∧ ∀ d, NoOutsidePipeActions d → Motion l (InitState l) ds k d := by
  let call := w.pending
  have hp := call.pending
  have ag := call.agrees
  have replies := w.replies _ _ _ call
  obtain ⟨answers,z,accepted⟩ := replies.some
  have sites := initPendingSites hp p.state
  refine ⟨n+armedCount x.machine.external,by omega,p.state ▸ p.physical.safe,
    p.state ▸ advanceOfProductive (step_next accepted).1 rfl,sites.1,?_⟩
  intro d passive
  rcases hp.any ag d with bad | ⟨rfl,stay⟩ | ⟨a,rfl⟩ | ⟨file,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
  · exact .inl (p.state ▸ step_reject.mp bad)
  · apply p.schedule sites.2 stay
    intro ds at_
    simpa only [Nat.add_assoc,Nat.add_comm 1] using InitState.wait at_ w
  · rcases replies.every a with bad | ⟨y,u,go,run,only,room,_⟩
    · exact .inl (p.state ▸ step_reject.mp bad)
    · have path := w.resume _ _ _ _ _ _ call go run
      have ay := ag.reply go
      have valid := repliesInInit path ay run only _ (List.mem_append_right rs (.head []))
      obtain ⟨addr,_,location⟩ := w.syscall.cont
      have physical := p.physical.reply K ag hp w.syscall.func w.block ⟨_,location⟩ valid go run
      obtain ⟨_,fn,frames,_,status⟩ := returned ag hp p.physical.heapSys.ready w.syscall.func w.block
        ⟨_,location⟩ valid (Nat.le_of_lt l.ok.child.2.1) go run
      have scope : Scope.inside u := ⟨fn ▸ w.scope.1,frames ▸ w.scope.2⟩
      have actual := (step_next go).1
      have py := p.next sites.2 actual physical (by rw [status]; exact p.es)
      refine .inr (.inr ⟨by rw [←p.state,←py.state]; exact actual,p.state ▸ tlsObserved hp valid,
        _,Nat.add_le_add_left room _,.run py ⟨ay,run,only,scope,fn ▸ frames ▸ w.caller⟩ path⟩)
  · apply p.trigger sites.2 ag (n:=n+1) (by omega) file a
    intro ds opened st dl tm found target armed py
    let expired : InitWait l c n rs (expiredState x file st dl tm) :=
      {w with previous:=expiredKernel w.previous file st dl tm, pending:=CallAt.expired Img.instrs call w.keep tm found target armed}
    exact .wait py expired
  · exact p.reap pid
  · exact p.network id event
  · exact passive.elim

end ProvableZdr.Llama2c.Composition.Startup
