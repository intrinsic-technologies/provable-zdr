import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs
import ProvableZdr.Gate.Census.Prov.CleanupFrames
import ProvableZdr.Gate.Contracts.Cleanup.History

/-! The facts the history inductions carry at every reached prefix: the source invariant, the
machine invariant, the prior transfers and the frame archive, and (for `Hist`) the routed source
predicate there and at every earlier edge. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census.Prov

structure Base (h : List Edge) (s : KernelState) : Prop where
  inv : ∃ w, Invariant installed h s w
  mi : MachineInv s
  prior : PriorTransfers h
  archive : FrameArchive h

structure Hist (Src : List Edge → KernelState → Prop) (h : List Edge) (s : KernelState) : Prop
    extends Base h s where
  src : Src h s
  past : PastSrc Src h

theorem Base.prefix {h s p t} {x : Edge} (b : Base h s) (cut : h = p ++ x :: t) : Base p x.before := by
  obtain ⟨w, inv⟩ := b.inv
  obtain ⟨v, snap⟩ := inv.prefix p.length x (by rw [cut]; simp)
  have eq : h.take p.length = p := by rw [cut]; simp
  rw [eq] at snap
  refine ⟨⟨v, snap⟩, (b.archive p x t cut).1, ?_, ?_⟩
  · intro a e c eq'
    exact b.prior (pre := a) (e := e) (post := c ++ x :: t) (by rw [cut, eq']; simp)
  · intro a e c eq'
    exact b.archive a e (c ++ x :: t) (by rw [cut, eq']; simp)

theorem Base.last {pre s} {e : Edge} (b : Base (pre ++ [e]) s) :
    Base pre e.before ∧ s = e.after ∧ Engine.step P e.before e.decision = .next e.after e.events := by
  obtain ⟨w, inv⟩ := b.inv
  exact ⟨b.prefix (t := []) rfl, (Cleanup.reached_last_source inv.reached).2,
    Cleanup.reached_member_step inv.reached (by simp)⟩

theorem Hist.prefix {Src h s p t} {x : Edge} (b : Hist Src h s) (cut : h = p ++ x :: t) :
    Hist Src p x.before :=
  ⟨b.toBase.prefix cut, b.past cut, PastSrc.prefix b.past cut⟩

theorem Hist.last {Src pre s} {e : Edge} (b : Hist Src (pre ++ [e]) s) :
    Hist Src pre e.before ∧ s = e.after ∧ Engine.step P e.before e.decision = .next e.after e.events :=
  ⟨b.prefix (t := []) rfl, b.toBase.last.2⟩

/-- Split a non-empty history at its last edge. -/
theorem snoc_of_length {h : List Edge} {n : Nat} (len : h.length = n + 1) :
    ∃ pre e, h = pre ++ [e] ∧ pre.length = n := by
  rcases List.eq_nil_or_concat h with rfl | ⟨pre, e, rfl⟩
  · simp at len
  · exact ⟨pre, e, by simp, by simpa using len⟩

end ProvableZdr.Gate.Proof.Sub.MTruncate
