import ProvableZdr.Gate.Proof.Sub.Kept.EngineZMirror
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecryptTightSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CryptoStoreBounds
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqStateRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.RequestFailSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc

/-! # Row `reqKeep`: the static block from the REQ marker to the FAIL path's jumps

`Pid1Entries.State.reqState` (`ReqStateRow.lean`: anchored at the REQ/END marker `0x400e89`, live
on the REQ arm, `record_phase`, `gate_phase`'s prologue and REQ/END handler, `gate_stop` and the
FAIL path `0x401005 .. 0x40105a`; its 36 dead positions are `State.dead_neverP`) with the static
block `Pid1Entries.Static` as bytes. The census places every store at a live position off those
bytes except two loops, which are `byHand`:
* the receive-buffer scrub of the FAIL path (`SlotLoops.scrubPCs 0x40100c`): it writes inside
  `[0x4510c0, 0x5510d0)` (`reqScrub_withinS`, from `SlotLoops.ScrubS`'s `r14 ≤ 0x100010`);
* `gate_phase`'s decrypt-failure wipe (`PhaseLoops.DecryptTightS.storePCs`): it writes inside
  `[0x4510c8, 0x5510d0)` (`DecryptTightS.decrypt_withinS`).
No span holds a SYSCALL; the one crypto CALL on them, the AES-GCM open `0x401256`, writes
`[0x4510c8, 0x4510c8 + r9)` with `r9 ≤ 0x100008` (`reqCrypto_src`, the open's case of
`ConfigCalls.cfgCrypto_src` on `Pid1Stack.cryptoOutputRegistersSrc`).
These bounds need the source facts at the step, so the row runs on the mirror engine
`Sub.Kept.ZMirror` (`EngineZMirror.lean`), whose `byHand` stores, dead spans and call obligations
see them (`reqKeep_holds`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.ReqKeep
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup
open Census Census.Prov Sub.Kept

/-- From the REQ marker to the FAIL path's jumps, keeping the static block. -/
def reqKeep : Row where
  anchors := [⟨0x400e89, 0x400e89, []⟩]
  live := Pid1Entries.State.reqState.live
  dead := Pid1Entries.State.reqState.dead
  bytes := [(0x451040, 0x4510c0), (0x5510d0, 0x5510e1)]
  byHand := SlotLoops.scrubPCs 0x40100c ++ PhaseLoops.DecryptTightS.storePCs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reqKeep_closed : reqKeep.closed = true := by kept_closed reqKeep

/-! ### The row's bytes -/

theorem keep_bounds {a : Nat} (q : reqKeep.Q a) :
    (0x451040 ≤ a ∧ a < 0x4510c0) ∨ (0x5510d0 ≤ a ∧ a < 0x5510e1) := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [reqKeep, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨lo, hi⟩
  · exact .inr ⟨lo, hi⟩

theorem keep_q {a : Nat} (st : Pid1Entries.Static a) : reqKeep.Q a := by
  rcases st with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ⟨(0x451040, 0x4510c0), by simp [reqKeep], lo, hi⟩
  · exact ⟨(0x5510d0, 0x5510e1), by simp [reqKeep], lo, hi⟩

/-! ### The receive-buffer scrub -/

private theorem within_at {pc k : Nat} {rP : X86.Syntax.Reg} (small : pc < 2 ^ 64) (hk : k < 8)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    (bound : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP.toNat = pc →
      0x4510c0 ≤ (s.regValue rP).toNat + k ∧ (s.regValue rP).toNat + k + 1 ≤ 0x5510d0) :
    PhaseLoops.StoreWithinOf SourceFacts pc 0x4510c0 0x5510d0 := by
  have pcN : (BitVec.ofNat 64 pc).toNat = pc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w : PhaseLoops.StoreWithinOf SourceFacts (BitVec.ofNat 64 pc).toNat 0x4510c0 0x5510d0 :=
    PhaseLoops.within_regDisp_of (F := SourceFacts) spec
    (fun inv sf sel at_ => by
      rw [SlotLoops.gpr_eq, kk]
      exact bound inv sf sel (by rw [at_, pcN]))
    (by decide)
  rwa [pcN] at w

/-- Every store of one scrub lies in the receive buffer `[0x4510c0, 0x5510d0)`. -/
theorem reqScrub_withinS {b : Nat} {rP rC : X86.Syntax.Reg} (F : SlotLoops.ScrubS b rP rC) :
    ∀ pc ∈ SlotLoops.scrubPCs b, PhaseLoops.StoreWithinOf SourceFacts pc 0x4510c0 0x5510d0 := by
  have sm := F.small
  have word : ∀ (pc k : Nat), k < 8 → b + 40 ≤ pc → pc ≤ b + 67 →
      WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1) →
      PhaseLoops.StoreWithinOf SourceFacts pc 0x4510c0 0x5510d0 := fun pc k hk lo hi spec =>
    within_at (by omega) hk spec fun inv sf sel ip => by
      obtain ⟨⟨c1, c2, _⟩, c4⟩ :=
        SlotLoops.c_end_indS F _ (Nat.le_refl _) inv sf sel (by omega) (by omega)
      omega
  intro pc mem
  simp only [SlotLoops.scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact within_at (by omega) (by decide) F.w16 fun inv sf sel ip => by
      obtain ⟨a1, a2, a3, a4⟩ := SlotLoops.a_atS F inv sf sel ip
      omega
  · exact word _ 0 (by decide) (by omega) (by omega) F.w40
  · exact word _ 1 (by decide) (by omega) (by omega) F.w43
  · exact word _ 2 (by decide) (by omega) (by omega) F.w47
  · exact word _ 3 (by decide) (by omega) (by omega) F.w51
  · exact word _ 4 (by decide) (by omega) (by omega) F.w55
  · exact word _ 5 (by decide) (by omega) (by omega) F.w59
  · exact word _ 6 (by decide) (by omega) (by omega) F.w63
  · exact word _ 7 (by decide) (by omega) (by omega) F.w67

/-- The `byHand` stores keep the static block, on the source facts. -/
theorem reqKeep_hand : ∀ pc ∈ reqKeep.byHand, ZMirror.OwnStepKeepsSrc reqKeep pc := by
  intro pc mem h s w i u es src inv _ _ sel at_ _ step a q
  have b := keep_bounds q
  rcases List.mem_append.mp mem with sc | dc
  · exact reqScrub_withinS
      (SlotLoops.scrub_40100cS (SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)) pc sc
      inv src sel at_ step a (by omega)
  · exact PhaseLoops.DecryptTightS.decrypt_withinS pc dc inv src sel at_ step a (by omega)

/-! ### The crypto open -/

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- The crypto CALL of `gate_phase`'s span, the AES-GCM open `0x401256`, writes the receive buffer
`[0x4510c8, 0x4510c8 + r9)`, `r9 ≤ 0x100008`, off the static block. The other crypto CALLs lie
outside the span. -/
theorem reqCrypto_src {h w im e ret} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (parts : Parts h e.before)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (call : CryptoCall im e ret)
    (lo : 0x4011a0 ≤ (ThreadContext.capture e.before).RIP.toNat)
    (hi : (ThreadContext.capture e.before).RIP.toNat ≤ 0x4012a8) :
    ∀ a, reqKeep.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro a addr out
  replace addr := keep_bounds addr
  obtain ⟨s, d, u, es⟩ := e
  change 0x4011a0 ≤ s.RIP.toNat at lo
  change s.RIP.toNat ≤ 0x4012a8 at hi
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  have scalar : s.RIP ≠ 0x401547 := fun eq => by
    have p1 : s.RIP.toNat = 0x401547 := by rw [eq]; rfl
    omega
  have gate := gateInstruction_in_gate inv.endpoint.refined.machine active bounds.1 bounds.2
  have R := Sub.Pid1Stack.cryptoOutputRegistersSrc inv src parts.machine parts.stack
    parts.liveFrames parts.frames (fun sp => (past sp).frames) active gate scalar step im ret call
  unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
  dsimp only at R
  rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
    ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
    ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
    ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
  all_goals first
    | (exfalso; omega)
    | skip
  all_goals
    rw [p1] at R
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
  all_goals
    obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
    simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
    simp only [pR .r8 (by decide), pR .r9 (by decide)] at out
    try simp at out
    first
      | (have hl' := hl _ rfl; omega)
      | omega

/-! ### The calls at live positions -/

theorem reqKeep_calls :
    ∀ p ∈ reqKeep.live, ZMirror.CallMissesZ (fun h s => SourceFacts h s) reqKeep p := by
  intro p mem
  simp only [reqKeep, Pid1Entries.State.reqState, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZMirror.CallMisses.toZ (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) _
  · exact ZMirror.CallMisses.toZ (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) _
  · exact ZMirror.CallMisses.toZ (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) _
  · exact {
      pending := fun _ _ parts _ call on => by
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        exact (PhaseSrc.sys_off (by decide +kernel) parts.machine found (Or.inl phase) on).elim
      blocked := fun _ _ parts _ task entry wait found phase on =>
        (PhaseSrc.sys_off (by decide +kernel) parts.machine found
          (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
      crypto := fun inv src parts past call on a q =>
        reqCrypto_src inv src parts past call on.1 on.2.1 a q }
  · exact ZMirror.CallMisses.toZ (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) _
  · exact ZMirror.CallMisses.toZ (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) _
  · exact ZMirror.CallMisses.toZ (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) _

/-! ### The row holds -/

/-- `reqKeep` at every state with source facts. -/
theorem reqKeep_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    reqKeep.Holds h s :=
  ZMirror.Row.holds_srcZ reqKeep reqKeep_closed reqKeep_hand reqKeep_calls
    (fun p m => ZMirror.Never.on (Pid1Entries.State.dead_neverP p m) _) inv src

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.ReqKeep
