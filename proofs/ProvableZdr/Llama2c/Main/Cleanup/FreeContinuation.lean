import ProvableZdr.Llama2c.Main.Cleanup.RowSuffixCore
import ProvableZdr.Llama2c.Main.Cleanup.AllocatorScope

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

variable {l : Launch} {site : Site} {outer : KernelState} {S : CallsSpec false} {c : S.Ctx}
  {entry : List Decision} {start : State Img.image} {stack : List (Frame KernelData)} {reserve : Nat}

/-- The first-RET callback supplies the next block's walk, site coverage and
    timer continuation. This constructs all three for the current invocation. -/
theorem FreeSectionEnd.prepend (end_ : FreeSectionEnd l S c entry start stack (RowSuffix l site outer reserve))
    (device : PipeDevice l) (walked : ScratchDepth.Interior.Walked l entry start stack)
    (forms : FreeUserForms l entry start stack) (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c)
    (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (sites : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → SiteFacts l now)
    (before : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x → ¬RowStop l site outer x.machine)
    (ex : (Ladder.trace P l.initial entry).ending=.exhausted) (state : atPrefix l entry=start.machine)
    {n} (initial : AllocatorRank l S c stack n [] start) (cap : Nat)
    (room : n+armedCount start.machine.external≤cap) : RowSuffix l site outer (reserve+cap) entry start := by
  let Q (_ : List Decision) (x : State Img.image) := WalkAt l site outer reserve x
  let joined := end_.map (R:=fun p x => Q p x ∧ ExpiryContinuation l (RowStop l site outer) x.machine reserve)
    (fun k => ⟨k.walk,k.expiry⟩)
  let w := joined.walk WalkAt.walk walked forms ranked noExit cap (Nat.le_add_right _ _)
  let inside : AllocatorInterior l Img.instrs entry start stack entry start := .entryState ex state
  have first : FreeSectionAt l S c entry start stack cap Q [] start := Or.inl
    ⟨n,[],by simpa only [List.append_nil] using inside,by simp only [List.append_nil]; exact .start,initial,room⟩
  let F := rowFrame entry device w
  have held : F.holds start := rowHeldEntry ex state first
  let expiry : FreeExpiryFrame l S c entry start stack (RowStop l site outer) reserve (fun _ _ => True) := {
    safe := fun in_ _ => (end_.active in_).1
    keep := fun _ _ _ _ => trivial
    returned := fun in_ _ => (end_.map (R:=fun _ y => ExpiryContinuation l (RowStop l site outer) y.machine reserve)
      (fun h => h.expiry)).pop in_ }
  let scope : AllocatorScope l S c entry start stack site.back (RowStop l site outer) (reserve+cap)
      (fun _ x => F.holds x) F := {
    held := fun h => h
    keep := fun _ h early edge _ => F.kept h early edge
    observe := fun in_ go => freeObserved walked forms in_ go
    sites := fun in_ _ => sites in_
    boundary := fun in_ _ bad => (before in_ bad).elim
    ranked := ranked
    returns := noExit
    resume := fun in_ _ log ag run ret post => by
      obtain ⟨v,pop,next⟩ := end_.pop in_ log ag run ret post
      refine ⟨v,pop,fun i y _ go a r k => ?_⟩
      have tail := next i y go a r k
      exact ⟨tail.expiry.toCut.weaken (Nat.le_add_right _ _),tail.sites⟩ }
  refine ⟨⟨_,w,[],first,Nat.le_refl _⟩,?_,(scope.toCut inside held .start initial (Nat.le_refl _)).sites⟩
  exact expiry.continuation walked forms ranked noExit inside trivial .start initial (by omega)

end ProvableZdr.Llama2c.Main.Cleanup
