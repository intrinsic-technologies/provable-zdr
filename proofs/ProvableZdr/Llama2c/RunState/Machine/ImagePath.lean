import ProvableZdr.Llama2c.RunState.Machine.Admit
import ProvableZdr.Llama2c.RunState.Machine.Image

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng Musl.Stdio Constructor

set_option maxHeartbeats 1000000

private theorem wordsAfterWrites {m n W} (frame : KeptBytes m n W)
    (above : ∀ r ∈ W, 0x416fe0 ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ Memory.userLimit)
    (image : RodataAtLaunch m) (got : memLoad m 0x416fd8 64 = 0x40ef2c) :
    RodataAtLaunch n ∧ memLoad n 0x416fd8 64 = 0x40ef2c := by
  refine ⟨⟨fun a n lo hi => frame.readable (image.access a n lo hi), ?_, image.inj.of_space frame.space⟩,
    (frame.load_disj (a:=0x416fd8) (n:=64) image.inj (by decide) (fun r hr => ⟨(above r hr).2,Or.inl (above r hr).1⟩)).trans got⟩
  intro a lo hi
  have low : a.toNat + 1 ≤ Memory.userLimit := Nat.le_trans (by omega : a.toNat + 1 ≤ 0x415de8) (by decide)
  apply Eq.trans _ (image.byte a lo hi)
  apply frame.bytes a (by omega)
  intro r hr
  apply image.inj.apart low (above r hr).2
  exact Or.inl (Nat.le_trans (by omega : a.toNat+1 ≤ 0x416fe0) (above r hr).1)

/-- Every constructor prefix preserves the linked read-only segment and the
    fdopen function pointer, including prefixes whose last calloc returned NULL. -/
theorem imageOnPath {l ds H session k v m J g} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (seen : Reached (callerAt l (atPrefix l ds) H session) k v m J g) :
    RodataAtLaunch m ∧ memLoad m 0x416fd8 64 = 0x40ef2c := by
  let p := callerAt l (atPrefix l ds) H session
  have bounds (r) (inWindow : Within r (Llama2c.Calls.windowRange p.call.rsp 1184 p.above)) :
      0x416fe0 ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ Memory.userLimit :=
    ⟨Nat.le_trans (stateWindowFloor cut) inWindow.1,Nat.le_trans inWindow.2 entry.here.window.read.1⟩
  induction seen with
  | start =>
    apply wordsAfterWrites (StackWords.save_kept p.call (savedWords p.call) p.call.mem) _ cut.files.rodata cut.files.gotFdopen
    exact fun r hr => bounds r (Llama2c.Calls.HeapHere.within entry.here.window (savedInside entry.layout hr).1)
  | @returned v w m J g f old at_ args pre o replies K trace post kept allocs access ih =>
    have writes := f.pushFrame v m
    have before := wordsAfterWrites writes (fun r hr => bounds r
      (entry.layout.pieceWithin (writes_piece entry.layout at_.sp at_.obj f r hr))) ih.1 ih.2
    exact imageAfterField cut at_.sp args pre.1.inv post before.1 before.2


private theorem afterGuard {p : Caller} {v m J g} (entry : Entry p) (site : Constructor.At p 17 v m J g)
    (floor : 0x416fe0 ≤ (p.call.rsp-1184).toNat)
    (image : RodataAtLaunch m ∧ memLoad m 0x416fd8 64 = 0x40ef2c) :
    RodataAtLaunch (Guard.finalStore v m) ∧ memLoad (Guard.finalStore v m) 0x416fd8 64 = 0x40ef2c := by
  have piece : Piece p.call (word v 3+120,8) := by
    rw [site.obj]
    exact (Cell.object .valueCache).piece entry.layout
  have range := entry.layout.pieceWithin piece
  have above : ∀ r ∈ [(word v 3+120,8)], 0x416fe0 ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ Memory.userLimit := by
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨Nat.le_trans floor range.1,Nat.le_trans range.2 entry.here.window.read.1⟩
  exact wordsAfterWrites (KeptBytes.store m (word v 3+120) (word v 0)) above image.1 image.2

theorem imageAfterGuard {l ds H session v m J g} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (site : Constructor.At (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (seen : Reached (callerAt l (atPrefix l ds) H session) 17 v m J g) :
    RodataAtLaunch (Guard.finalStore v m) ∧ memLoad (Guard.finalStore v m) 0x416fd8 64 = 0x40ef2c :=
  afterGuard entry site (stateWindowFloor cut) (imageOnPath cut entry seen)

end ProvableZdr.Llama2c.RunState.Machine
