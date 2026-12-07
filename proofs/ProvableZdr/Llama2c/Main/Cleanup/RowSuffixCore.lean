import ProvableZdr.Llama2c.Main.Cleanup.FreeSection
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs

/-- A walk can be opened at any instruction of the caller. The caller's
    invariant remembers its own physical index once the callee returns. -/
def WalkAt (l : Launch) (site : Site) (outer : KernelState) (budget : Nat) (x : State Img.image) :=
  ∃ (I : List Decision → State Img.image → Prop) (w : RowWalk l site outer Img.instrs I) (p : List Decision),
    I p x ∧ w.budget≤budget

/-- Exact site coverage and the bounded game for the continuation starting
    at the physical transition into the next block. -/
structure RowSuffix (l : Launch) (site : Site) (outer : KernelState) (budget : Nat)
    (now : List Decision) (x : State Img.image) : Prop where
  walk : WalkAt l site outer budget x
  expiry : ExpiryContinuation l (RowStop l site outer) x.machine budget
  sites : SitesFrom l site.back now

private theorem weakenExpiry {l stop s a b} (h : ExpiryContinuation l stop s a) (room : a≤b) :
    ExpiryContinuation l stop s b := by
  obtain ⟨inv,n,h,cap⟩ := h
  exact ⟨inv,n,h,Nat.le_trans cap room⟩

noncomputable def WalkAt.walk {l site outer b} : RowWalk l site outer Img.instrs (fun _ x => WalkAt l site outer b x) where
  safe := fun ⟨_,w,_,h,_⟩ => w.safe h
  pipe := fun ⟨_,w,_,h,_⟩ => w.pipe h
  request := fun ⟨_,w,_,h,_⟩ => w.request h
  step := fun ⟨_,w,_,h,bound⟩ early go effects => ⟨_,w,_,w.step h early go effects,bound⟩
  observe := fun ⟨_,w,_,h,_⟩ => w.observe h
  budget := b
  externalStep := by
    rintro p x d ⟨_,w,_,h,bound⟩ ext
    rcases w.externalStep h ext with rej|⟨f,a,y,eqn,go,k⟩
    · exact .inl rej
    · exact .inr ⟨f,a,y,eqn,go,weakenExpiry k bound⟩
  reads := fun ⟨_,w,_,h,_⟩ => w.reads h
  calls := fun ⟨_,w,_,h,_⟩ => w.calls h

theorem RowSuffix.finishWith {l site outer now x}
    (resume : ∀ {s}, RowStop l site outer s →
      ExpiryContinuation l (RowStop l site outer) s (armedCount l.initial.external))
    (externalStep : ∀ {z : State Img.image} {d}, RowStop l site outer z.machine →
      Agrees Img.instrs.lifting z → External d →
      Engine.step P z.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
        (linuxUserVM Img.image Img.instrs.knows).step z d=.next y [] ∧
        ExpiryContinuation l (RowStop l site outer) y.machine (armedCount l.initial.external))
    (back : RowStop l site outer x.machine)
    (ag : Agrees Img.instrs.lifting x) (boundary : SiteBoundary l site.back now) :
    RowSuffix l site outer (armedCount l.initial.external) now x := by
  let I (_ : List Decision) (z : State Img.image) := RowStop l site outer z.machine ∧ Agrees Img.instrs.lifting z
  let w : RowWalk l site outer Img.instrs I := {
    safe := fun h => h.1.1.1.2.2
    pipe := fun h => h.1.1.2.2.1
    request := fun h early => (early h.1).elim
    observe := fun h early => (early h.1).elim
    step := fun h early => (early h.1).elim
    budget := armedCount l.initial.external
    externalStep := fun h ext => externalStep h.1 h.2 ext
    reads := fun h early => (early h.1).elim
    calls := fun h early => (early h.1).elim }
  exact ⟨⟨I,w,[],⟨back,ag⟩,Nat.le_refl _⟩,resume back,.boundary boundary⟩

theorem RowSuffix.weaken {l site outer a b now x} (next : RowSuffix l site outer a now x) (room : a≤b) :
    RowSuffix l site outer b now x := by
  obtain ⟨I,w,p,h,bound⟩ := next.walk
  exact ⟨⟨I,w,p,h,Nat.le_trans bound room⟩,weakenExpiry next.expiry room,next.sites⟩

end ProvableZdr.Llama2c.Main.Cleanup
