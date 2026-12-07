import ProvableZdr.Gate.Proof.Sub.Kept.OverflowRow
import ProvableZdr.Gate.Proof.Sub.Kept.AnchorStep
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.ReadySealCaller
import ProvableZdr.Gate.Census.Prov.OlderFrames
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp

/-! # PID 1's call chain at the overflow cleanup `0x40398d`

`overflow_chain`: when PID 1 is at `0x40398d` in `gate_phase`'s clock arm, its live frames are
`gate_phase` called by `record_phase` (`0x400020`), called by `gate_main` at `0x400eca`, called at
boot (`0x40000a`). This is the `OverflowChain` premise of `Cleanup.C1.CleanupIssuedPc`
(`chainOf (callStack h) = [0x400020, 0x400eca, 0x40000a]`, with `chainOf` the CALL PCs).

* `overflow_frames`: the frames, from the top-slot chain (`Pid1Chain`) and the RSP table. The top
  slot at `0x40398d` is `RSP + 0x628 = 0x447ff8`, pushed by the CALL `0x400020`, the only CALL row
  whose RSP interval holds `0x448000` (`site_of_rsp`). Below it lies the `record_phase` caller
  (`recordCaller_at_pivot`: one of `gate_main`'s six CALLs), whose slot is `0x44bf98`, and below
  that the slot `0x44bff8` pushed by the boot CALL `0x40000a`, whose spec is `.empty`.
* `overflow_never`: under the chains of the five other callers PID 1 is never on row
  `overflowArm` (`OverflowRow.lean`). Its last anchor step is the JE `0x4012b3`; not taken it goes
  to `0x4012b9`, off the row, and taken to `0x402bdf` it has the REP caller's frames
  (`reply_branch_caller_frames`), against the chain. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge

namespace Sub.Kept

namespace Overflow

/-! ## The frames -/

/-- A live frame whose slot is `r - 8` comes from the only CALL row whose RSP interval holds `r`. -/
theorem site_of_rsp {h s w} (inv : Invariant installed h s w)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1RspBounds pre x.before)
    {f : CallFrame} (mem : f ∈ callStack h) {r c : Nat} (slot : f.slot.toNat + 8 = r)
    (only : gateCallSites.all (fun row =>
      !(decide ((Sub.Pid1Stack.rspIn row.pc.toNat).1 ≤ r) &&
        decide (r ≤ (Sub.Pid1Stack.rspIn row.pc.toNat).2)) || row.pc.toNat == c) = true) :
    f.edge.before.RIP.toNat = c := by
  obtain ⟨rowOk, lo, hi⟩ := Sub.Pid1Stack.frame_source inv arch mem
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
  obtain ⟨row, listed, ip, _⟩ := gateCallSite_of_length len
  have lo8 : 0x408008 ≤ (Sub.Pid1Stack.rspIn f.edge.before.RIP.toNat).1 := by
    simp only [Sub.Pid1Stack.callRowOk, Bool.and_eq_true, decide_eq_true_eq] at rowOk
    exact rowOk.1.1.1.1.2
  have slotN : f.slot.toNat = (X86Proofs.stackPtr f.edge.before).toNat - 8 :=
    Sub.Pid1Stack.sub8_toNat (by omega)
  have chk := List.all_eq_true.mp only row listed
  rw [← ip] at chk
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_iff_eq] at chk
  rcases chk with (out | out) | eq
  · omega
  · omega
  · exact eq

private theorem record_sources :
    gateDirectSources 0x400014 = [0x400d48, 0x400dbe, 0x400e45, 0x400e9d, 0x400eca, 0x400fce] := by
  decide +kernel

private theorem record_tops :
    ∀ c ∈ gateDirectSources 0x400014, Sub.Pid1Stack.topSpec c = .offs [0x58] := by
  rw [record_sources]
  decide +kernel

/-- PID 1's frames at `0x40398d`: the pivot CALL, a `record_phase` caller and the boot CALL. -/
theorem overflow_frames {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x40398d) :
    ∃ f g b, callStack h = [f, g, b] ∧ f.edge.before.RIP.toNat = 0x400020 ∧
      g.edge.before.RIP.toNat ∈ gateDirectSources 0x400014 ∧ b.edge.before.RIP.toNat = 0x40000a := by
  have src := inv.sourceFacts
  obtain ⟨_, rspB, chain, _, _⟩ := src.extra.pid1Frames
  have scrub := Control.activeContext sel.1 sel.2
  have ripC : (Machine.ThreadContext.capture s).RIP.toNat = 0x40398d := pc
  have rsp := (rspB.visible _ scrub).1 0x4479d0 0x4479d0 (by rw [ripC]; decide +kernel)
  have top := chain.visible _ scrub
  unfold Sub.Pid1Stack.TopOk at top
  rw [ripC, show Sub.Pid1Stack.topSpec 0x40398d = .offs [0x628] by decide +kernel] at top
  obtain ⟨f, tail, cs, d, dm, slotF⟩ := top
  rw [List.mem_singleton] at dm
  subst dm
  have fSlot : f.slot.toNat = 0x447ff8 := by rw [slotF]; omega
  have arch : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1RspBounds pre x.before :=
    fun split => (src.past split).1.2.pid1Frames.2.1
  have fmem : f ∈ callStack h := cs ▸ List.mem_cons_self
  -- The top frame returns to `0x400025` (`AlignedAt`), which only the pivot CALL `0x400020` does
  -- (`callRowOk`).
  have fSite : f.edge.before.RIP.toNat = 0x400020 := by
    have aligned := src.extra.stack.toSS.visible _ scrub
    unfold AlignedAt at aligned
    rw [ripC, show FrameTable.frameOf 0x40398d = .rel 18446744073709550040 .phase by
      decide +kernel] at aligned
    obtain ⟨f', tail', stack', _, isPhase, _, _, _⟩ := aligned
    obtain ⟨_, _, _, cont, _, _, _⟩ := isPhase rfl
    rw [cs] at stack'
    cases (List.cons.inj stack').1
    obtain ⟨rowOk, _, _⟩ := Sub.Pid1Stack.frame_source inv arch fmem
    have e := BitVec.toNat_add (w := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)
    have contN : (f.edge.before.RIP.toNat + f.length % 18446744073709551616) %
        18446744073709551616 = 0x400025 := by
      have c2 := congrArg BitVec.toNat cont
      unfold CallFrame.continuation at c2
      rw [show (BitVec.add (n := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)).toNat = _
        from e, BitVec.toNat_ofNat] at c2
      exact c2
    have lt := f.edge.before.RIP.isLt
    simp only [Sub.Pid1Stack.callRowOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Bool.or_eq_true, beq_iff_eq] at rowOk
    have small := rowOk.1.1.1.1.1
    rcases rowOk.2 with ne | eq
    · exact absurd (by omega) ne
    · exact eq
  have link := chain.linked
  rw [cs] at link
  cases tail with
  | nil =>
    obtain ⟨empty, _⟩ := link
    unfold Sub.Pid1Stack.callPC at empty
    rw [fSite] at empty
    exact absurd empty (by decide +kernel)
  | cons g t =>
    obtain ⟨⟨ds, spec, d, dm, gSlot⟩, link⟩ := link
    unfold Sub.Pid1Stack.callPC at spec
    rw [fSite, show Sub.Pid1Stack.topSpec 0x400020 = .offs [0x3f98] by decide +kernel] at spec
    cases spec
    rw [List.mem_singleton] at dm
    subst dm
    -- The `record_phase` caller, at the pivot CALL.
    obtain ⟨_, i, _, selF, _, _⟩ := callStack_origin fmem
    obtain ⟨pre, post, split, _, below, _⟩ :=
      callStack_interval (above := []) (h := h) (f := f) (below := g :: t) (by rw [cs]; rfl)
    obtain ⟨v, prior⟩ := inv.prefix pre.length f.edge (by simp [split])
    have before : Invariant installed pre f.edge.before v := by simpa [split] using prior
    have earlier : PriorTransfers pre := by
      intro a e b eq
      exact src.extra.transfers (pre := a) (post := b ++ f.edge :: post) (by simp [split, eq])
    have machines : ∀ e ∈ pre, MachineInv e.before :=
      fun e mem => src.prefixMachine e (split ▸ List.mem_append_left _ mem)
    obtain ⟨m, head, _, gSite⟩ := Census.Prov.recordCaller_at_pivot before earlier machines
      ⟨_, Control.activeContext selF.1 selF.2, BitVec.eq_of_toNat_eq fSite⟩
    rw [below] at head
    cases Option.some.inj head
    cases t with
    | nil =>
      obtain ⟨empty, _⟩ := link
      unfold Sub.Pid1Stack.callPC at empty
      rw [record_tops _ gSite] at empty
      cases empty
    | cons b t =>
      obtain ⟨⟨ds, spec, d, dm, bSlot⟩, link⟩ := link
      unfold Sub.Pid1Stack.callPC at spec
      rw [record_tops _ gSite] at spec
      cases spec
      rw [List.mem_singleton] at dm
      subst dm
      have bmem : b ∈ callStack h := by rw [cs]; simp
      have bSite : b.edge.before.RIP.toNat = 0x40000a :=
        site_of_rsp inv arch bmem (r := 0x44c000) (by omega) (by decide +kernel)
      cases t with
      | nil => exact ⟨f, g, b, cs, fSite, gSite, bSite⟩
      | cons x t =>
        obtain ⟨⟨ds, spec, _⟩, _⟩ := link
        unfold Sub.Pid1Stack.callPC at spec
        rw [bSite, show Sub.Pid1Stack.topSpec 0x40000a = .empty by decide +kernel] at spec
        cases spec

/-! ## The other callers never reach the clock arm -/

/-- A taken REP discriminator under the chain `[0x400020, c]` names `c = 0x400eca`. -/
theorem rep_frames_site {h : List Edge} {c : Nat} (chain : [0x400020, c] <+: callSites h)
    (frames : [0x400025, 0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat))
    (len5 : gateCallLength c = some 5) : c = 0x400eca := by
  obtain ⟨t, ht⟩ := chain
  obtain ⟨t', ht'⟩ := frames
  unfold callSites at ht
  cases hc : callStack h with
  | nil => rw [hc] at ht; simp at ht
  | cons f1 rest =>
    cases rest with
    | nil => rw [hc] at ht; simp at ht
    | cons f2 rest =>
      rw [hc] at ht ht'
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht ht'
      have f2mem : f2 ∈ callStack h := by rw [hc]; simp
      obtain ⟨_, _, _, _, _, len⟩ := callStack_origin f2mem
      have site : f2.edge.before.RIP.toNat = c := ht.2.1.symm
      rw [site, len5] at len
      have l5 : f2.length = 5 := (Option.some.inj len).symm
      have cont : f2.continuation.toNat = (c + 5) % 18446744073709551616 := by
        have e := BitVec.toNat_add (w := 64) f2.edge.before.RIP (BitVec.ofNat 64 f2.length)
        unfold CallFrame.continuation
        rw [show (BitVec.add (n := 64) f2.edge.before.RIP (BitVec.ofNat 64 f2.length)).toNat = _
          from e, BitVec.toNat_ofNat, site, l5]
      have key : (c + 5) % 18446744073709551616 = 0x400ecf := cont.symm.trans ht'.2.1.symm
      have lt : c < 18446744073709551616 := site ▸ f2.edge.before.RIP.isLt
      omega

/-- PID 1 is never on row `overflowArm`: its last anchor step was the JE at `0x4012b3`, which
under the chain of a non-REP caller neither falls through onto the row nor is taken. -/
theorem overflow_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ overflowArm.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs overflowArm overflowArm_closed (by simp [overflowArm]) rfl
    (by simp [overflowArm]) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ overflowArm.anchors,
      onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [overflowArm] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have ip0 : e0.before.RIP = 0x4012b3 := by
    have both : p.lo = 0x4012b3 ∧ p.hi = 0x4012b3 := by
      simp only [overflowArm, List.mem_cons, List.not_mem_nil, or_false] at pm
      rcases pm with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    apply BitVec.eq_of_toNat_eq
    change p.lo ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
    change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ p.hi at hi
    rw [both.1] at lo
    rw [both.2] at hi
    exact Nat.le_antisymm hi lo
  have other : ∃ c, p.chain = [0x400020, c] ∧ c ≠ 0x400eca ∧ gateCallLength c = some 5 := by
    simp only [overflowArm, List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, by decide, by decide +kernel⟩
  obtain ⟨c, pchain, ne, len5⟩ := other
  rw [pchain] at chain
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (anchor_after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) m0 sel0
    (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
  change e0.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
    (JumpForm.jcc32 4 0x1926).target e0.before.RIP
    else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
  have selU : Control.selected e0.after :=
    Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])
  cases flag : condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) with
  | false =>
    rw [flag, ip0] at dest
    have dest' : e0.after.RIP = 0x4012b9 := dest.trans (by decide +kernel)
    obtain ⟨g, q, qm, qon⟩ :=
      after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
    exact not_on_of_all (L := overflowArm.live ++ overflowArm.anchors) (pc := 0x4012b9)
      (by decide) (by show e0.after.RIP.toNat = _; rw [dest']; rfl) ⟨q, qm, qon⟩
  | true =>
    rw [flag, ip0] at dest
    have dest' : e0.after.RIP = 0x402bdf := dest.trans (by decide +kernel)
    have frames := reply_branch_caller_frames Coverage.gateTransferCoverage_local
      (fun inv => (parts_of_inv inv).machine) Receive.pid1VisibleKept_closed inv0 sel0 ip0 step0
      ⟨_, Control.activeContext selU.1 selU.2, dest'⟩
    exact ne (rep_frames_site chain frames len5)

/-! ## The chain -/

/-- At the overflow cleanup `0x40398d`, PID 1's live frames are the REP caller chain
`[0x400020, 0x400eca, 0x40000a]` (CALL PCs, innermost first). -/
theorem overflow_chain {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x40398d) :
    (callStack h).map (fun f => f.edge.before.RIP.toNat) = [0x400020, 0x400eca, 0x40000a] := by
  obtain ⟨f, g, b, cs, fSite, gSite, bSite⟩ := overflow_frames inv sel pc
  rw [cs]
  simp only [List.map_cons, List.map_nil, fSite, bSite, List.cons.injEq, and_true, true_and]
  apply Classical.byContradiction
  intro ne
  rw [record_sources] at gSite
  have live : ∃ p ∈ overflowArm.live, onSpan h (Machine.ThreadContext.capture s) p := by
    have sites : callSites h = [0x400020, g.edge.before.RIP.toNat, 0x40000a] := by
      unfold callSites
      rw [cs]
      simp [fSite, bSite]
    refine ⟨⟨0x40398d, 0x40398d, [0x400020, g.edge.before.RIP.toNat]⟩, ?_,
      by show 0x40398d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40398d; omega,
      by rw [sites]; exact ⟨[0x40000a], rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at gSite
    rcases gSite with e | e | e | e | e | e
    all_goals first
      | exact absurd e ne
      | (rw [e]; simp [overflowArm])
  exact overflow_never inv (parts_of_inv inv) (past_of_inv inv) (here_capture sel) live

end Overflow

end Sub.Kept
end ProvableZdr.Gate.Proof
