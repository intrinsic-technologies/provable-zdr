import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotOwn

/-! The step of the child-slot invariant across every accepted decision that is not a PID-1
instruction: PID 1's visible context is kept or is a completed syscall entry. A completed fork
opens the fork window for its positive result; a completed wait4 fails or collects the child. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine CallSetup Census Census.Prov

theorem CtxPos.keep {head : Option CallFrame} {s u : KernelState} {tid : Tid} {ctx : Ctx}
    (P : CtxPos head s tid ctx)
    (keep : ∀ a, ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a) :
    CtxPos head u tid ctx := by
  refine ⟨P.alive, fun t f => ?_, fun t f l => (P.mem t f l).keep keep, P.facts⟩
  have W := P.fork t f
  exact ⟨W.rax, W.rbx, (keep _ (.inl rfl)).trans W.active, W.frame, W.tested, W.signed⟩

theorem complete_rbx (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).get .rbx = entry.context.get .rbx := by
  simp only [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by decide)

private theorem rows400270 : ∀ r ∈ Coverage.syscallRows, r.1 = 0x400270 → r.2 = 61 := by decide +kernel

private theorem syscall_small' : ∀ p ∈ syscallPCs.map BitVec.toNat, p < 0x407000 := by decide +kernel

/-- The child-slot invariant across a decision that is not a PID-1 instruction. -/
theorem other_step_src {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge}
    (b : Hist Src (pre ++ [e]) e.after) (old : G pre e.before)
    (notOwn : ∀ i, e.decision = .run i → ¬ Control.selected e.before) : G (pre ++ [e]) e.after := by
  obtain ⟨b0, -, step⟩ := b.last
  obtain ⟨w, inv0⟩ := b0.inv
  obtain ⟨w', inv'⟩ := b.inv
  have handlers : Pid1HandlerPremises :=
    ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept, Pid1Phase.start_kept,
      Pid1Phase.resume_kept⟩
  obtain ⟨frame, keepStack⟩ := nonPid1Frame_step handlers inv0 b0.mi step notOwn
  have cs : callStack (pre ++ [e]) = callStack pre := by
    rw [callStack_snoc]
    change adjustStack (callStack pre) (stackChange ⟨e.before, e.decision, e.after, e.events⟩) = _
    rw [keepStack]; rfl
  have keep := slot_keep_src R b (fun i d on => (notOwn i d on).elim)
  refine ⟨bounds_of_inv inv', ?_, ?_, ?_⟩
  · intro task entry found carry rp
    obtain ⟨old', was, held⟩ := frame.carries task entry found carry
    obtain ⟨rbx, act, head⟩ := old.pend old' entry was held rp
    exact ⟨rbx, (keep _ (.inl rfl)).trans act, cs ▸ head⟩
  · intro tid live ctx vis
    rw [cs]
    rcases frame.visible ctx vis with held | ⟨old', entry, v, was, carry, rfl⟩
    · have quiet : ∀ c, e.call = some c → c.tid = pid1 → False := by
        intro c call who
        obtain ⟨task, entry, found, carry, _⟩ := pid1_record_entry call who
        exact scrub_not_carries held found carry
      have l0 : Live pre tid := by
        rcases live_snoc live with l0 | ⟨c, _, call, who, _⟩
        · exact l0
        · exact (quiet c call who).elim
      exact (old.ctx tid l0 ctx held).keep keep
    · obtain ⟨pc, site, back, row, regs⟩ := entry_row b0.mi was carry
      have small := syscall_small' _ (List.mem_map_of_mem site)
      have rp : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
        change entry.returnPoint.rip.toNat = _
        rw [back]
        change (pc.toNat + 2) % 2^64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have value : Contracts.Attempt.callValue e.after pid1 = some ((entry.complete v).get .rax) :=
        scrub_callValue vis
      rcases live_snoc live with l0 | ⟨c, n, call, who, nr, res, pos, rfl⟩
      · have E := old.entry tid l0 old' entry was carry
        have rpE : entry.returnPoint.rip.toNat = pc.toNat + 2 := rp
        by_cases f : pc.toNat + 2 = 0x400216
        · exact (E.notFork (rpE.trans f)).elim
        by_cases o : pc.toNat + 2 = 0x4003e8
        · exact (E.notOpen (rpE.trans o)).elim
        by_cases wt : pc.toNat + 2 = 0x400272
        · have at270 : pc.toNat = 0x400270 := by omega
          have nr61 := rows400270 _ row at270
          have nrB : Engine.syscallNumber entry.context = 61 := BitVec.eq_of_toNat_eq nr61
          obtain ⟨c, call, who⟩ := wait_record_at R.pending inv0 (R.blocked inv0 b0.src) (machines_of_archive b0.archive)
            b0.mi step was carry nrB vis
          obtain ⟨task', entry', found', carry', cnr, cargs, cres⟩ := pid1_record_entry call who
          cases Option.some.inj (found'.symm.trans was)
          have same : entry' = entry := carries_unique carry' carry
          rw [same] at cnr cargs
          rw [value] at cres
          have arg1 : c.args.arg1 = BitVec.ofNat 64 tid.val := by rw [cargs]; exact E.wait (rpE.trans wt)
          have arg3 : c.args.arg3 = 0 := by rw [cargs]; exact (regs.wait nr61).1
          have cnr' : c.nr = 61 := by rw [cnr]; exact nr61
          have bd := bounds_of_inv inv0 tid l0.1
          by_cases neg : ((entry.complete v).get .rax).toInt < 0
          · exact (live.2 (failedOn_snoc call who cnr' cres neg arg1)).elim
          · have got := R.exact inv0 b0.src step call who cnr' arg1 arg3 bd.1 bd.2 cres (by omega)
            have gone := collected_snoc l0.1 call who cnr' (cres.trans (congrArg some got)) arg1 arg3
            rw [live.1] at gone; cases gone
        by_cases tl : pc.toNat + 2 = 0x4000b0
        · exact ctxPos_tailAt (rp.trans tl) rfl
        have sp : special (pc.toNat + 2) = false := by
          cases c : special (pc.toNat + 2)
          · rfl
          · have := syscall_returns _ (List.mem_map_of_mem site) c
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            omega
        have pp := plainPC_of sp
        have nb0 : entry.returnPoint.rip.toNat ≠ 0x4000b0 := fun eq => tl (rpE.symm.trans eq)
        have n272 : entry.returnPoint.rip.toNat ≠ 0x400272 := fun eq => wt (rpE.symm.trans eq)
        exact ctxPos_plain (rp ▸ pp) ((E.mem n272 nb0).keep keep)
      · obtain ⟨task', entry', found', carry', cnr, _, cres⟩ := pid1_record_entry call who
        cases Option.some.inj (found'.symm.trans was)
        have same : entry' = entry := carries_unique carry' carry
        rw [same] at cnr
        rw [value, res] at cres
        have nInt : n = ((entry.complete v).get .rax).toInt := Option.some.inj cres
        have at214 : pc.toNat = 0x400214 := fork_row (by rw [← cnr, nr] at row; exact row)
        have rpE : entry.returnPoint.rip.toNat = 0x400216 := by
          have := rp; rw [at214] at this; exact this
        obtain ⟨rbx, act, f, head, floc⟩ := old.pend old' entry was carry rpE
        have upc : (entry.complete v).RIP.toNat = 0x400216 := rpE
        refine ctxPos_fork 0x400216 upc rfl rfl rfl ⟨?_, ?_, (keep _ (.inl rfl)).trans act,
          fun _ => ⟨f, head, floc⟩, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
          (facts_none rfl rfl rfl (by decide) (by decide))
        · rw [nInt]; exact (tidV_of_result (nInt ▸ pos)).symm
        · rw [complete_rbx]; exact rbx
  · intro tid live task entry found carry
    obtain ⟨old', was, held⟩ := frame.carries task entry found carry
    rcases live_snoc live with l0 | ⟨c, n, call, who, _, res, _⟩
    · have E := old.entry tid l0 old' entry was held
      exact ⟨E.notFork, E.notOpen, E.wait, fun a b => (E.mem a b).keep keep⟩
    · obtain ⟨_, _, _, _, _, _, cres⟩ := pid1_record_entry call who
      rw [res] at cres
      cases value : Contracts.Attempt.callValue e.after pid1 with
      | none => rw [value] at cres; cases cres
      | some v => exact (value_not_carries value found carry).elim

end ProvableZdr.Gate.Proof.Sub.MTruncate
