import ProvableZdr.Mallocng.ScratchDepth.Interior.Active

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

variable {img : Image KernelData} {G : Image.Instrs engineMachine img}

/-- When the block entry map marks argument 4 live, the argument supplied
    to that entry is its physical RSP. -/
theorem StartLive.rsp {t} (live : StartLive G t)
    {f b args k stack s root} (enter : Thread.enter img f b args k stack = some t)
    (atThread : ThreadAt G root t s) : Interior.rsp s = args[4].get 64 := by
  obtain ⟨F,body,hF,hb,rfl⟩ := Thread.enter_eq_some enter
  cases found : img.entry f with
  | none => simp [Image.func,found] at hF
  | some e =>
    obtain rfl := Option.some.inj ((Image.func_of_entry found).symm.trans hF)
    have view := atThread.at_knows
    rw [G.knows_of found] at view
    have reg := live e found
    exact congrArg (Value.get 64) (view 4 4 (by
      change (4,4) ∈ (((G.fn f e found).instrs b).drop 0).2.map
      rw [InstrsOn.drop_zero]
      exact reg)).2.symm

theorem StartLive.fnRsp {t} (live : StartLive G t)
    {f args k stack s root} (enter : Thread.enterFn img f args k stack = some t)
    (atThread : ThreadAt G root t s) : Interior.rsp s = args[4].get 64 := by
  obtain ⟨F,body,hF,hb,rfl⟩ := Thread.enterFn_eq_some enter
  exact live.rsp (Thread.enter_of_blocks hF hb _ _ _) atThread

/-- A returning suffix establishes that any reachable member block it visits
    is non-dead and classified as live-RSP, `DeadRspNeutral`, or
    `EpilogueFpBlock`. -/
def Permits (layout : AllocatorLayout G) (t : Thread KernelData) :=
  layout.member t.fn → BlockAllowed layout t

theorem Permits.block {layout : AllocatorLayout G} {t} (h : Permits layout t)
    {f b v k stack} (en : Thread.enter img f b v k stack = some t) (mem : layout.member f) :
    BlockAllowed layout t := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
  exact h mem

theorem Permits.fn {layout : AllocatorLayout G} {t} (h : Permits layout t)
    {f v k stack} (en : Thread.enterFn img f v k stack = some t) (mem : layout.member f) :
    BlockAllowed layout t := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some en
  exact h mem

/-- An interior call records a member function at its return continuation.
    The original caller's stack is opaque. -/
inductive Callers (member : Sym → Prop) (outer : List (Frame KernelData)) : List (Frame KernelData) → Prop where
  | root : Callers member outer outer
  | call {f k pc stack} (returnsTo : member f) (prior : Callers member outer stack) :
      Callers member outer (.call f k pc :: stack)

theorem Callers.top {member outer f k pc stack} (live : Callers member outer (.call f k pc :: stack))
    (nested : outer.length < (.call f k pc :: stack).length) : member f ∧ Callers member outer stack := by
  cases live with
  | root => exact False.elim ((Nat.lt_irrefl _) nested)
  | call hf rest => exact ⟨hf,rest⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
