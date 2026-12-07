import ProvableZdr.Mallocng.ScratchDepth.Interior.Entered

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {layout : AllocatorLayout G}

/-- A native RET strictly inside the invocation enters the corresponding
    caller's saved block (whether live-RSP, `DeadRspNeutral`, or
    `EpilogueFpBlock`), using the physical RSP delivered by the callee's
    return signature (`layout.retRspLive`). -/
theorem nestedRet {entry outer base stack s s' t'} {out : Output Value KernelData Reg.count}
    (allowed : Permits layout t') (frames : Frames layout.depthAt entry outer base stack)
    (callers : Callers layout.member outer stack)
    (fReach : FrameReach layout.reach outer stack)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (here : AtDepth base 0 s)
    (hrsp : rsp s' = out.values[4].get 64)
    (value : out.values[4].get 64 = rsp s + 8)
    (inside : stack ≠ outer) (returns : Thread.ret img stack out = .next t') :
    Active layout entry outer t' s' ∧ Callers layout.member outer t'.stack := by
  cases frames with
  | root => exact (inside rfl).elim
  | @call parent rest f k pc parentFrames room =>
    have nested : outer.length < (.call f k pc :: rest).length := by
      rcases parentFrames.root_or_nested with ⟨_,rfl⟩ | lt <;> simp_all <;> omega
    obtain ⟨member,prior⟩ := callers.top nested
    obtain ⟨contReach,priorReach⟩ := fReach.top nested
    rw [Thread.ret_call] at returns
    split at returns
    · change Thread.Outcome.ofOption (Thread.enter img f k out.values out.store rest) = _ at returns
      cases enter : Thread.enter img f k out.values out.store rest with
      | none => rw [enter] at returns; contradiction
      | some thread =>
        rw [enter] at returns
        cases returns
        have known := allowed.block enter member
        have physical : rsp s' = rsp s + 8 := hrsp.trans value
        have down := (Frames.call (Frames.root (entry := parent) (outer := rest)) (pc := pc) room).base_le
        have restored : AtDepth parent (layout.depthAt f k) s' := by
          refine ⟨?_,by omega⟩
          rw [physical,here.address,BitVec.sub_zero,BitVec.ofNat_add]
          bv_omega
        refine ⟨Active.enterBlock enter known member contReach (Nat.le_trans floor down) parentFrames priorReach restored,?_⟩
        rw [Thread.enter_stack_eq enter]
        exact prior
    · contradiction

end ProvableZdr.Mallocng.ScratchDepth.Interior
