import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosurePosition
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureIdle

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Img

/-- At each exhausted physical prefix either the actual running thread is
    in the checked closure, at its certified PC, or a pending syscall holds
    the certified resume function and the physical kernel PC. -/
def ClosureCertificate.InteriorPC (C : ClosureCertificate) (l : Launch) (entry : List Decision)
    (start : State image) (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
    C.Location l.tid stack x ∧ (∀ {t}, Running x l.tid t → C.userPC t.fn (atPrefix l now).RIP)

theorem ClosureCertificate.ofWalk {C : ClosureCertificate} {l entry start stack t}
    (walk : Walked l entry start stack) (run : Running start l.tid t) (initial : C.InFunction stack t) :
    C.InteriorPC l entry start stack := by
  obtain ⟨i,tid,outer,_,states⟩ := walk
  have locations {now x} (inside : AllocatorInterior l instrs entry start stack now x) : C.Location i.tid i.outer x := by
    induction inside with
    | entryState _ _ => rw [tid,outer]; exact .user run initial
    | step prior before go ih =>
      apply ih.step (states prior).1 _ go
      rintro input u o eqn running ret
      rw [tid] at running; rw [outer] at ret
      exact before ⟨input,u,o,eqn,running,ret⟩
  intro now x inside
  have location := locations inside
  rw [tid,outer] at location
  refine ⟨location,?_⟩
  intro u actual
  rw [inside.physical.2]
  have agree : Agrees instrs.lifting x := by
    cases (states inside).1 with
    | user a _ _ _ _ _ _ _ => exact a
    | pending _ _ call _ _ _ _ => exact call.agrees
  exact C.runningPC agree actual (location.running actual).fn

theorem ClosureCertificate.ofContract (C : ClosureCertificate) {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (site : C.Member f) (registered : f ∈ allocatorNames)
    (environment : ∀ c args k, S.pre c args k → CurrentQuiet k ∧ NoKvm k)
    (trace : ∀ c, ∃ selected rule, ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ c tid u rs, ¬ S.exit c tid u rs) : AdmittedProperty f S C.InteriorPC := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk contract registered environment trace noExit l entry start stack c args t
    pre enter ag run only floor sockets zombies
  have initial : C.InFunction stack t := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
    exact ⟨site,.root⟩
  intro now x inside
  exact ClosureCertificate.ofWalk walk run initial inside

end ProvableZdr.Mallocng.ScratchDepth.Interior
