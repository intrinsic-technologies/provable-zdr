import ProvableZdr.Mallocng.ScratchDepth.Interior.Block
import ProvableZdr.Mallocng.ScratchDepth.Interior.Transfer
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry
import ProvableZdr.Mallocng.ScratchDepth.Interior.Reach
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadRspNeutral
import ProvableZdr.Mallocng.ScratchDepth.Interior.EpilogueFp
import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The register and transfer checks a layout owes at each registered
    member block. Displacements are relative to the active native frame. -/
structure CheckedBlockAt (maxDepth : Nat) (depthAt : Sym → Nat → Nat) (member : Sym → Prop)
    (fn : Sym) (b : Nat) (cm : CodeMap)
    (is : InstrsOn KernelData Target Target.sig Reg.count) (ds : List Nat) : Prop where
  depths : Depths is ds
  beginAt : ds.headD 0 = depthAt fn b
  within : ∀ d ∈ ds, d ≤ maxDepth
  terminal : Terminal depthAt member fn cm (ds.getLastD 0) is

abbrev CheckedBlock (depthAt : Sym → Nat → Nat) (member : Sym → Prop) (fn : Sym) (b : Nat)
    (cm : CodeMap) (is : InstrsOn KernelData Target Target.sig Reg.count) (ds : List Nat) : Prop :=
  CheckedBlockAt 248 depthAt member fn b cm is ds

theorem CheckedBlockAt.mono {max₁ max₂ : Nat} {depthAt₁ depthAt₂ : Sym → Nat → Nat}
    {m₁ m₂ : Sym → Prop} {fn : Sym} {b : Nat} {cm : CodeMap}
    {is : InstrsOn KernelData Target Target.sig Reg.count} {ds : List Nat}
    (hmax : max₁ ≤ max₂) (hd : ∀ k, depthAt₁ fn k = depthAt₂ fn k) (hm : ∀ g, m₁ g → m₂ g)
    (h : CheckedBlockAt max₁ depthAt₁ m₁ fn b cm is ds) :
    CheckedBlockAt max₂ depthAt₂ m₂ fn b cm is ds where
  depths := h.depths
  beginAt := h.beginAt.trans (hd b)
  within d hd' := Nat.le_trans (h.within d hd') hmax
  terminal := Terminal.mono hd hm h.terminal

/-- A layout supplies static depth, reachability, dead-RSP neutral, and
    frame-pointer epilogue certificates for every statically reachable
    non-dead block of every member function. -/
structure AllocatorLayout {img : Image KernelData} (G : Image.Instrs engineMachine img) where
  member : Sym → Prop
  depthAt : Sym → Nat → Nat
  maxDepth : Nat
  maxDepthImage : 0x401000 + maxDepth + 8 ≤ 0x412056
  reach : Sym → Nat → Prop := fun _ _ => True
  isNeutral : Sym → Nat → Prop := fun _ _ => False
  isEpilogue : Sym → Nat → Nat → Nat → Prop := fun _ _ _ _ => False
  entryDepth : ∀ f e, member f → img.entry f = some e → depthAt f e.func.entry = 0
  reachClosed : ∀ f e, member f → img.entry f = some e → ReachClosed e.func (reach f)
  retRspLive : ∀ f e, member f → img.entry f = some e → Live e.func.sig.ret 4
  argRspLive : ∀ f e, member f → img.entry f = some e → Live e.func.sig.args 4
  locality : ∀ f e, member f → img.entry f = some e →
    ∀ b, reach f b → ∀ body, e.func.blocks b = some body → ExpiryLocal img.code body
  checked : ∀ f e (found : img.entry f = some e) b,
    member f → reach f b → (e.func.blocks b).isSome = true →
    (4,4) ∈ ((G.fn f e found).instrs b).map → ¬ DeadBlock e.func b →
    ∃ ds, CheckedBlockAt maxDepth depthAt member f b img.code ((G.fn f e found).instrs b) ds
  deadJump : ∀ f e (found : img.entry f = some e) b,
    member f → reach f b → (e.func.blocks b).isSome = true →
    (4,4) ∈ ((G.fn f e found).instrs b).map → ¬ DeadBlock e.func b →
    DeadJumpOk (fun b' => isNeutral f b' ∨ ∃ fpOff fpDelta, isEpilogue f b' fpOff fpDelta)
      img.code ((G.fn f e found).instrs b)
  neutral : ∀ f e (found : img.entry f = some e) b,
    member f → reach f b → (e.func.blocks b).isSome = true → isNeutral f b →
    DeadRspNeutral maxDepth depthAt f b img.code ((G.fn f e found).instrs b)
  epilogue : ∀ f e (found : img.entry f = some e) b fpOff fpDelta,
    member f → reach f b → (e.func.blocks b).isSome = true → isEpilogue f b fpOff fpDelta →
    EpilogueFpBlock maxDepth depthAt member
      (fun b' => isNeutral f b' ∨ ∃ o d, isEpilogue f b' o d)
      f b img.code fpOff fpDelta ((G.fn f e found).instrs b)

/-- Every reachable non-dead classified block has static entry depth `≤ maxDepth`. -/
theorem AllocatorLayout.depth_le_max {img : Image KernelData} {G : Image.Instrs engineMachine img}
    (layout : AllocatorLayout G) {f e b} (found : img.entry f = some e)
    (member : layout.member f) (reach : layout.reach f b) (present : (e.func.blocks b).isSome = true)
    (notDead : ¬ DeadBlock e.func b)
    (hclass : (4,4) ∈ ((G.fn f e found).instrs b).map ∨ layout.isNeutral f b ∨
      ∃ fpOff fpDelta, layout.isEpilogue f b fpOff fpDelta) :
    layout.depthAt f b ≤ layout.maxDepth := by
  rcases hclass with hlive | hneut | ⟨fpOff, fpDelta, hep⟩
  · obtain ⟨ds, tab⟩ := layout.checked f e found b member reach present hlive notDead
    have nonempty : ds ≠ [] := by
      intro empty
      have h := tab.depths.length
      rw [empty, List.length_nil] at h
      have := ((G.fn f e found).instrs b).counts_ne_nil
      exact this (List.length_eq_zero_iff.mp h.symm)
    have small := tab.within (ds.headD 0) (by cases ds <;> simp_all)
    rwa [tab.beginAt] at small
  · exact (layout.neutral f e found b member reach present hneut).within
  · exact (layout.epilogue f e found b fpOff fpDelta member reach present hep).entry_le_max

/-- The physical RSP argument is live at the thread's current block entry. -/
def StartLive {img : Image KernelData} (G : Image.Instrs engineMachine img) (t : Thread KernelData) : Prop :=
  ∀ e (found : img.entry t.fn = some e), (4,4) ∈ ((G.fn t.fn e found).instrs t.label).map

/-- A reachable member block is non-dead and classified as live-RSP,
    `DeadRspNeutral`, or `EpilogueFpBlock`. -/
def BlockAllowed {img : Image KernelData} {G : Image.Instrs engineMachine img}
    (layout : AllocatorLayout G) (t : Thread KernelData) : Prop :=
  layout.reach t.fn t.label →
    ∀ e (found : img.entry t.fn = some e),
      ¬ DeadBlock e.func t.label ∧
      ((4,4) ∈ ((G.fn t.fn e found).instrs t.label).map ∨
       layout.isNeutral t.fn t.label ∨
       ∃ fpOff fpDelta, layout.isEpilogue t.fn t.label fpOff fpDelta)

/-- Caller-supplied frame-pointer invariant at any frame-pointer epilogue entry
    (`t.index = 0` where `layout.isEpilogue t.fn t.label fpOff fpDelta`):
    physical `rbp s` equals `base - fpOff` for the active activation's `base`. -/
def EpilogueFpAt {img : Image KernelData} {G : Image.Instrs engineMachine img}
    (layout : AllocatorLayout G) (entry : BitVec 64) (outer : List (Frame KernelData))
    (t : Thread KernelData) (s : KernelState) : Prop :=
  ∀ base fpOff fpDelta,
    layout.member t.fn →
    layout.isEpilogue t.fn t.label fpOff fpDelta →
    t.index = 0 →
    Frames layout.depthAt entry outer base t.stack →
    rbp s = base - BitVec.ofNat 64 fpOff

/-- Any closure with no frame-pointer epilogue blocks discharges `EpilogueFpAt`
    vacuously. -/
theorem EpilogueFpAt.vacuous {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer t s}
    (noEp : ∀ f b fpOff fpDelta, ¬ layout.isEpilogue f b fpOff fpDelta) :
    EpilogueFpAt layout entry outer t s :=
  fun _ fpOff fpDelta _ hep _ _ => (noEp t.fn t.label fpOff fpDelta hep).elim

end ProvableZdr.Mallocng.ScratchDepth.Interior
