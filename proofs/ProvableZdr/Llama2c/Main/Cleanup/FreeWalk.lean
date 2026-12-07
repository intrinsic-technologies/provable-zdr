import ProvableZdr.Llama2c.Main.Cleanup.FreeSection

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 12000

variable {l : Launch} {site : Site} {S : CallsSpec false} {c : S.Ctx} {entry : List Decision}
  {start : State Img.image} {stack : List (Frame KernelData)} {cap : Nat}

def FreeRowAt (l : Launch) (site : Site) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (cap : Nat) (p : List Decision) (x : State Img.image) :=
  SectionActive l S c entry start stack cap p x ∨ RowStop l site start.machine x.machine ∧ Agrees Img.instrs.lifting x

/-- The physical obligations at one free. The return proof consumes the native
    output on the same RET whose successor enters the destructor's back cut. -/
structure FreeRowReturn (l : Launch) (site : Site) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) : Prop where
  active : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x →
    Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine
  pop : ∀ {now x acc u o}, AllocatorInterior l Img.instrs entry start stack now x →
    NativeReplies l entry now acc → Agrees Img.instrs.lifting x → Running x l.tid u →
    ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
      ∀ i y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
        Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid → RowStop l site start.machine y.machine

/-- The ranked allocator walk ends at the physical RET. The caller supplies
    the two expiry continuations specific to its own back cut. -/
def FreeRowReturn.walkWith (end_ : FreeRowReturn l site S c entry start stack)
    (atReturn : ∀ {s}, RowStop l site start.machine s →
      ExpiryContinuation l (RowStop l site start.machine) s (armedCount l.initial.external))
    (externalAtReturn : ∀ {x d b}, RowStop l site start.machine x.machine → Agrees Img.instrs.lifting x →
      armedCount l.initial.external≤b → External d →
      Engine.step P x.machine d=.reject ∨ ∃ f a y, d=.trigger f a ∧
        (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [] ∧
        ExpiryContinuation l (RowStop l site start.machine) y.machine b)
    (walked : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (cap : Nat) : RowWalk l site start.machine Img.instrs (FreeRowAt l site S c entry start stack cap) := by
  let Q (_ : List Decision) (x : State Img.image) := RowStop l site start.machine x.machine ∧ Agrees Img.instrs.lifting x
  let suffix : RowWalk l site start.machine Img.instrs Q := {
    safe := fun h => h.1.1.1.2.2
    pipe := fun h => h.1.1.2.2.1
    request := fun h early => (early h.1).elim
    step := fun h early => (early h.1).elim
    observe := fun h early => (early h.1).elim
    budget := armedCount l.initial.external
    externalStep := fun h ext => externalAtReturn h.1 h.2 (Nat.le_refl _) ext
    reads := fun h early => (early h.1).elim
    calls := fun h early => (early h.1).elim }
  let sectionEnd : FreeSectionEnd l S c entry start stack Q := {
    active := end_.active
    pop := fun inside log ag run ret post => by
      obtain ⟨v,pop,back⟩ := end_.pop inside log ag run ret post
      exact ⟨v,pop,fun i y go a r k => ⟨back i y go a r k,a⟩⟩ }
  let joined := sectionEnd.map (R:=fun p x => Q p x ∧
    ExpiryContinuation l (RowStop l site start.machine) x.machine (armedCount l.initial.external))
    (fun h => ⟨h,atReturn h.1⟩)
  exact joined.walk suffix walked forms ranked noExit cap (Nat.le_add_right _ _)

end ProvableZdr.Llama2c.Main.Cleanup
