import ProvableZdr.Mallocng.ScratchDepth.Interior.Active

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

variable {img : Image KernelData} {G : Image.Instrs engineMachine img}
variable {layout : AllocatorLayout G} {entry : BitVec 64} {outer : List (Frame KernelData)}

/-- Look up the active certificate using the residual supplied by the
    actual VM boundary. Dependent scope sizes agree by the image lookup. -/
theorem Active.atResidual {t : Thread KernelData} {s} (active : Active layout entry outer t s)
    {e} (found : img.entry t.fn = some e) {is : InstrsOn KernelData Target Target.sig t.cursor.size}
    (loc : ((G.fn t.fn e found).instrs t.label).drop t.index = ⟨_,is⟩) :
    ∃ base ds, layout.member t.fn ∧ Frames layout.depthAt entry outer base t.stack ∧
      0x401000 + layout.maxDepth + 8 ≤ base.toNat ∧
      layout.reach t.fn t.label ∧ ReachBody (layout.reach t.fn) is.block ∧
      FrameReach layout.reach outer t.stack ∧
      ActiveMode layout t.fn t.label t.index is ds base s := by
  obtain ⟨base,e',found',is',ds,pos,mem,frames,floor,reach,reachBody,fReach,mode⟩ := active
  obtain rfl := Option.some.inj (found'.symm.trans found)
  have eqn := pos.symm.trans loc
  obtain rfl : is' = is := eq_of_heq (Sigma.mk.inj eqn).2
  exact ⟨base,ds,mem,frames,floor,reach,reachBody,fReach,mode⟩

/-- Advance one non-terminal physical instruction and its SSA cursor across
    any `ActiveMode`: standard live-RSP `Depths`, `DeadRspNeutral`, or
    instruction 0 of an `EpilogueFpBlock` (transitioning into live-RSP mode). -/
theorem Active.advanceWithFp {fn label index n m map pc bytes stack}
    {v : Values Value n} {ops : Ops (OpOn KernelData) n m} {tail : InstrsOn KernelData Target Target.sig m}
    {k u : KernelData} {s s' : KernelState} {input e blockCode} {w : Values Value m}
    (active : Active layout entry outer ⟨fn,label,index,⟨v,ops.append tail.block,k⟩,stack⟩ s)
    (fpOk : EpilogueFpAt layout entry outer ⟨fn,label,index,⟨v,ops.append tail.block,k⟩,stack⟩ s)
    (found : img.entry fn = some e)
    (loc : ((G.fn fn e found).instrs label).drop index = ⟨_,.cons map pc bytes ops tail⟩)
    (native : InstrStepOn engineMachine img.code blockCode map pc bytes ops tail.map tail.address)
    (ready : InstrStart engineMachine img.code blockCode map pc (bytes ++ tail.code) v k s)
    (run : ops.eval (dialect img.code) v k = some (w,u))
    (go : Engine.step Machine.Profile.platform s (.run input) = .next s' []) :
    Active layout entry outer ⟨fn,label,index+1,⟨w,tail.block,u⟩,stack⟩ s' := by
  obtain ⟨base,ds,member,frames,floor,reach,reachBody,fReach,mode⟩ := active.atResidual found loc
  have tailReach : ReachBody (layout.reach fn) tail.block := reachBody.append run
  cases mode with
  | live tab term dj short depth =>
    cases tab with
    | @cons _ _ _ _ _ _ _ d next more delta rest =>
      have small := short next (by simp)
      have room : layout.maxDepth + 8 ≤ base.toNat := by omega
      obtain ⟨_,afterStep⟩ := AtDepth.runInstruction delta native ready run go depth (by omega)
      refine ⟨base,e,found,tail,next :: more,InstrsOn.drop_succ loc,member,frames,floor,reach,tailReach,fReach,
        .live rest ?_ dj ?_ afterStep⟩
      · change Terminal _ _ _ _ ((d :: next :: more).getLastD 0) tail at term
        cases more <;> exact term
      · intro a ha
        exact short a (List.mem_cons_of_mem d ha)
  | neutral isN neut within depth =>
    cases neut with
    | cons keep rest =>
      have hrsp : rsp s' = rsp s := keep ready run go
      have afterStep : AtDepth base (layout.depthAt fn label) s' := ⟨hrsp.trans depth.address, depth.room⟩
      exact ⟨base,e,found,tail,[],InstrsOn.drop_succ loc,member,frames,floor,reach,tailReach,fReach,
        .neutral isN rest within afterStep⟩
  | @epilogue fpOff fpDelta is₀ zero same isEp block _ =>
    cases same
    cases block with
    | @mk _ _ _ _ _ _ ds' _ restore tailDepths tailBegin tailWithin tailTerminal tailDeadJump =>
      have hnonempty : ds' ≠ [] := by
        intro empty
        have hlen := tailDepths.length
        rw [empty, List.length_nil] at hlen
        exact tail.counts_ne_nil (List.length_eq_zero_iff.mp hlen.symm)
      have hsmall : fpOff + fpDelta ≤ layout.maxDepth := by
        have hmem : ds'.headD 0 ∈ ds' := by cases ds' <;> simp_all
        rw [← tailBegin]
        exact tailWithin _ hmem
      have hrbp : rbp s = base - BitVec.ofNat 64 fpOff :=
        fpOk base fpOff fpDelta member isEp zero frames
      obtain ⟨_, afterStep⟩ := restore.run hrbp native ready run go (by omega)
      exact ⟨base,e,found,tail,ds',InstrsOn.drop_succ loc,member,frames,floor,reach,tailReach,fReach,
        .live tailDepths tailTerminal tailDeadJump tailWithin (tailBegin.symm ▸ afterStep)⟩

/-- Backwards-compatible wrapper for closures with no frame-pointer epilogues. -/
theorem Active.advance {fn label index n m map pc bytes stack}
    {v : Values Value n} {ops : Ops (OpOn KernelData) n m} {tail : InstrsOn KernelData Target Target.sig m}
    {k u : KernelData} {s s' : KernelState} {input e blockCode} {w : Values Value m}
    (active : Active layout entry outer ⟨fn,label,index,⟨v,ops.append tail.block,k⟩,stack⟩ s)
    (found : img.entry fn = some e)
    (loc : ((G.fn fn e found).instrs label).drop index = ⟨_,.cons map pc bytes ops tail⟩)
    (native : InstrStepOn engineMachine img.code blockCode map pc bytes ops tail.map tail.address)
    (ready : InstrStart engineMachine img.code blockCode map pc (bytes ++ tail.code) v k s)
    (run : ops.eval (dialect img.code) v k = some (w,u))
    (go : Engine.step Machine.Profile.platform s (.run input) = .next s' [])
    (noEp : ∀ f b fpOff fpDelta, ¬ layout.isEpilogue f b fpOff fpDelta := by intro _ _ _ _ h; exact h) :
    Active layout entry outer ⟨fn,label,index+1,⟨w,tail.block,u⟩,stack⟩ s' :=
  active.advanceWithFp (EpilogueFpAt.vacuous noEp) found loc native ready run go

end ProvableZdr.Mallocng.ScratchDepth.Interior
