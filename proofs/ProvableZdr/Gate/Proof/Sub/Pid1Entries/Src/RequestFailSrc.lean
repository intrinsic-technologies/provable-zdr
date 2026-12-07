import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqState
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.StateSrcDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Dead
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # `RequestFailState` at a state with source facts

`State.requestFailState_of` (`ReqState.lean`) without its global premises:

* the dead positions of `reqState` are `Never` from the engine's parts alone (`dead_neverP`):
  `ReqArm.RInv` along the history (`ReqArm.rinv_of_parts`) takes the record's kind at each
  earlier source from `ReqAtFormat.kindAtRequest` (the transfer classification along one history)
  in place of the global `GateTransferCoverage`, as `ReqAtFormat.deadExits` does;
* the row holds by `Row.holds_regs_src`, the byte is kept since the anchor by `since_byteS` with
  `StateStepS`, and the walk at the anchor is `walk_src` on the archived source facts there. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Census.Prov
open Sub.Kept
open LinuxUser.Machine (ThreadContext)
open Sub.Pid1OpenSites.Launch.ReqArm (reqPCs proPCs PTag rinv_of_parts)

/-- PID 1 is never at a dead position of `reqState`, from the engine's parts (`dead_never` with
the record's kind from `ReqAtFormat.kindAtRequest` in place of the transfer coverage). -/
theorem dead_neverP : ∀ p ∈ reqState.dead, Never p := by
  intro p mem h s w inv parts past ctx here on
  have c := List.all_eq_true.mp dead_ok p mem
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
  obtain ⟨⟨⟨⟨hlo, hch⟩, nreq⟩, npro⟩, reached⟩ := c
  obtain ⟨lo, hi, pre⟩ := on
  have rip : ctx.RIP.toNat = p.lo := by omega
  rw [hch] at pre
  obtain ⟨tail, eq⟩ := pre
  cases cs : callStack h with
  | nil => simp [callSites, cs] at eq
  | cons g r1 =>
    cases r1 with
    | nil => simp [callSites, cs] at eq
    | cons f rest =>
      simp only [callSites, cs, List.map_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at eq
      obtain ⟨pg, pf, _⟩ := eq
      have top := fnTop_of_parts inv parts past
      obtain ⟨b, rfl⟩ := stack_three inv top cs pf.symm
      have rinv := rinv_of_parts inv parts past (fun {front x back} split => by
        obtain ⟨v, inv'⟩ := inv_cut inv split
        exact fun active atPC noChild => Sub.ChildSetup.ReqAtFormat.kindAtRequest inv'
          (fun {pre' x' tail'} split' =>
            past (tail := tail' ++ x :: back) (by rw [split, split']; simp))
          active atPC noChild)
      rcases rinv.phase g f b cs pg.symm pf.symm ctx here (rip ▸ reached) with tag | inReq
      · have m : proPCs.contains p.lo = true := List.contains_iff_mem.mpr (rip ▸ tag.mem)
        rw [m] at npro
        cases npro
      · have m : reqPCs.contains p.lo = true := List.contains_iff_mem.mpr (rip ▸ inReq)
        rw [m] at nreq
        cases nreq

/-- **`RequestFailState`** at a state with source facts, from `StateStepS`. -/
theorem requestFailStateS (step : StateStepS) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40100a ∨ s.RIP = 0x40102b ∨ s.RIP = 0x40105a) :
    Control.gateByte s 0x5510e0 = some 3 := by
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have rip : s.RIP.toNat = 0x40100a ∨ s.RIP.toNat = 0x40102b ∨ s.RIP.toNat = 0x40105a := by
    rcases pc with e | e | e <;> simp [e]
  have onLive : ∃ p ∈ reqState.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x401005, 0x40105a, []⟩, by simp [reqState], ?_, ?_, List.nil_prefix⟩
    · show 0x401005 ≤ s.RIP.toNat
      omega
    · show s.RIP.toNat ≤ 0x40105a
      omega
  have holds := Row.holds_regs_src reqState reqState_closed (fun _ m => by simp [reqState] at m)
    rfl dead_neverP inv src
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, _, sel0, anch, byte⟩ :=
    since_byteS reqState_off step inv src (holds _ here onLive)
  have src0 : SourceFacts h0 e0.before := src_prefix src eq
  have pc0 : e0.before.RIP.toNat = 0x400e89 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [reqState, List.mem_singleton] at mem
      subst mem
      change 0x400e89 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400e89 at hi
      omega
    · simp [reqState] at mem
  have state0 : Control.gateByte e0.before stateAddr = some 3 := by
    have vis := (walk_src inv0 src0).live sel0
    rw [pc0] at vis
    unfold Vis at vis
    rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, state⟩ := vis.1
    exact state
  have stepE : Engine.step P e0.before e0.decision = .next e0.after e0.events :=
    Cleanup.reached_member_step inv.reached (by rw [eq]; simp)
  have keep := step inv0 src0 stepE (fun _ _ _ wr => by rw [pc0] at wr; simp [writerPCs] at wr)
  rw [byte, keep, state0]

end ProvableZdr.Gate.Proof.Pid1Entries.State
