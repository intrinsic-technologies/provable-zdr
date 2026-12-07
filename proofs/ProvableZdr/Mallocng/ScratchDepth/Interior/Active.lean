import ProvableZdr.Mallocng.ScratchDepth.Interior.Layout

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

variable {img : Image KernelData} {G : Image.Instrs engineMachine img}

/-- Which RSP-tracking mode applies to the current residual instruction list:
    standard live-RSP `Depths` + `Terminal` + `DeadJumpOk`, dead-RSP
    `NeutralInstrs`, or instruction 0 of an `EpilogueFpBlock`. -/
inductive ActiveMode (layout : AllocatorLayout G) (fn : Sym) (label index : Nat)
    {n : Nat} (is : InstrsOn KernelData Target Target.sig n) (ds : List Nat)
    (base : BitVec 64) (s : KernelState) : Prop where
  | live
      (depths : Depths is ds)
      (terminal : Terminal layout.depthAt layout.member fn img.code (ds.getLastD 0) is)
      (deadJump : DeadJumpOk
        (fun b' => layout.isNeutral fn b' ∨ ∃ fpOff fpDelta, layout.isEpilogue fn b' fpOff fpDelta)
        img.code is)
      (within : ∀ d ∈ ds, d ≤ layout.maxDepth)
      (atDepth : AtDepth base (ds.headD 0) s) :
      ActiveMode layout fn label index is ds base s
  | neutral
      (isNeut : layout.isNeutral fn label)
      (neutral : NeutralInstrs layout.depthAt fn img.code (layout.depthAt fn label) is)
      (within : layout.depthAt fn label ≤ layout.maxDepth)
      (atDepth : AtDepth base (layout.depthAt fn label) s) :
      ActiveMode layout fn label index is ds base s
  | epilogue {fpOff fpDelta : Nat}
      {is₀ : InstrsOn KernelData Target Target.sig Reg.count}
      (zero : index = 0)
      (same : (⟨Reg.count, is₀⟩ : Σ k, InstrsOn KernelData Target Target.sig k) = ⟨n, is⟩)
      (isEp : layout.isEpilogue fn label fpOff fpDelta)
      (block : EpilogueFpBlock layout.maxDepth layout.depthAt layout.member
        (fun b' => layout.isNeutral fn b' ∨ ∃ o d, layout.isEpilogue fn b' o d)
        fn label img.code fpOff fpDelta is₀)
      (atDepth : AtDepth base (layout.depthAt fn label) s) :
      ActiveMode layout fn label index is ds base s

/-- The depth certificate for the residual selected by this thread's function,
    label, index and scope size. The leading existential layout preserves
    `(base, e, found, is, ds, dropEq, member, ...)` so callers extracting
    `layout.member t.fn` via `obtain ⟨_,_,_,_,_,_,mem,_⟩ := active` continue to
    work across all three `ActiveMode` cases. -/
def Active (layout : AllocatorLayout G) (entry : BitVec 64) (outer : List (Frame KernelData))
    (t : Thread KernelData) (s : KernelState) : Prop :=
  ∃ base e, ∃ (found : img.entry t.fn = some e) (is : InstrsOn KernelData Target Target.sig t.cursor.size) (ds : List Nat),
    ((G.fn t.fn e found).instrs t.label).drop t.index = ⟨_,is⟩ ∧
    layout.member t.fn ∧
    Frames layout.depthAt entry outer base t.stack ∧
    0x401000 + layout.maxDepth + 8 ≤ base.toNat ∧
    layout.reach t.fn t.label ∧
    ReachBody (layout.reach t.fn) is.block ∧
    FrameReach layout.reach outer t.stack ∧
    ActiveMode layout t.fn t.label t.index is ds base s

theorem Active.le {layout : AllocatorLayout G} {entry outer t s}
    (active : Active layout entry outer t s) : (rsp s).toNat ≤ entry.toNat := by
  obtain ⟨_,_,_,_,_,_,_,frames,_,_,_,_,mode⟩ := active
  cases mode with
  | live _ _ _ _ depth => exact frames.physical_le depth
  | neutral _ _ _ depth => exact frames.physical_le depth
  | epilogue _ _ _ _ depth => exact frames.physical_le depth

theorem Active.member {layout : AllocatorLayout G} {entry outer t s}
    (active : Active layout entry outer t s) : layout.member t.fn := by
  obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
  exact mem

theorem Active.reach {layout : AllocatorLayout G} {entry outer t s}
    (active : Active layout entry outer t s) : layout.reach t.fn t.label := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hreach,_⟩ := active
  exact hreach

/-- Start a particular reachable block on the actual caller frame, entering
    live-RSP, `DeadRspNeutral`, or `EpilogueFpBlock` mode according to its
    classification. -/
theorem Active.enterBlock {layout : AllocatorLayout G} {entry outer base f b args m t s stack}
    (enter : Thread.enter img f b args m stack = some t)
    (allowed : BlockAllowed layout t) (member : layout.member f) (reach : layout.reach f b)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (frames : Frames layout.depthAt entry outer base stack)
    (fReach : FrameReach layout.reach outer stack)
    (here : AtDepth base (layout.depthAt f b) s) : Active layout entry outer t s := by
  obtain ⟨F,body,hF,hb,rfl⟩ := Thread.enter_eq_some enter
  cases found : img.entry f with
  | none => simp [Image.func,found] at hF
  | some e =>
    obtain rfl := Option.some.inj ((Image.func_of_entry found).symm.trans hF)
    have present : (e.func.blocks b).isSome = true := by rw [hb]; rfl
    have hrb : ReachBody (layout.reach f) ((G.fn f e found).instrs b).block := by
      rw [((G.fn f e found).block b body hb).block]
      exact (layout.reachClosed f e member found).2 b reach body hb
    obtain ⟨notDead, hclass⟩ := allowed reach e found
    rcases hclass with hlive | hneut | ⟨fpOff, fpDelta, hep⟩
    · obtain ⟨ds,checked⟩ := layout.checked f e found b member reach present hlive notDead
      have dj := layout.deadJump f e found b member reach present hlive notDead
      exact ⟨base,e,found,_,ds,InstrsOn.drop_zero _,member,frames,floor,reach,hrb,fReach,
        .live checked.depths checked.terminal dj checked.within (checked.beginAt.symm ▸ here)⟩
    · have dn := layout.neutral f e found b member reach present hneut
      exact ⟨base,e,found,_,[],InstrsOn.drop_zero _,member,frames,floor,reach,hrb,fReach,
        .neutral hneut dn.neutral dn.within here⟩
    · have ep := layout.epilogue f e found b fpOff fpDelta member reach present hep
      exact ⟨base,e,found,_,[],InstrsOn.drop_zero _,member,frames,floor,reach,hrb,fReach,
        .epilogue rfl rfl hep ep here⟩

/-- Anchor the physical entry of an exported function or a direct tail jump
    to a layout member. An exported invocation uses `Frames.root` and the
    default `FrameReach.root`. -/
theorem Active.enterFn {layout : AllocatorLayout G} {entry outer base f args m t s stack}
    (enter : Thread.enterFn img f args m stack = some t)
    (allowed : BlockAllowed layout t) (member : layout.member f)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (frames : Frames layout.depthAt entry outer base stack)
    (here : AtDepth base 0 s)
    (fReach : FrameReach layout.reach outer stack := by exact .root) : Active layout entry outer t s := by
  obtain ⟨F,body,hF,hb,rfl⟩ := Thread.enterFn_eq_some enter
  cases found : img.entry f with
  | none => simp [Image.func,found] at hF
  | some e =>
    obtain rfl := Option.some.inj ((Image.func_of_entry found).symm.trans hF)
    have hreach : layout.reach f e.func.entry := (layout.reachClosed f e member found).1
    apply Active.enterBlock (Thread.enter_of_blocks (Image.func_of_entry found) hb _ _ _)
      allowed member hreach floor frames fReach
    rw [layout.entryDepth f e member found]
    exact here

end ProvableZdr.Mallocng.ScratchDepth.Interior
