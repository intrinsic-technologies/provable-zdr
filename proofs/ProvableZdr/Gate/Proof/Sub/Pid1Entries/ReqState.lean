import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqStateRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSince
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAt
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkArrive
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArm
import ProvableZdr.Gate.Contracts.Cleanup.History

/-! # `RequestFailState`: state 3 on the FAIL path entered from the REQ arm

At the FAIL path's jumps `0x40100a`, `0x40102b`, `0x40105a` the state byte is 3.

Row `reqState` (`ReqStateRow.lean`) holds there: PID 1's last anchor step was at the REQ/END
marker `0x400e89`, and it has stayed on the REQ arm, `record_phase` and `gate_phase`'s REQ/END
handler since. At the marker the walk's clause `ReqAt` gives state 3 (`ReqAt.state`), the marker's
step keeps it, and so does every later edge (`since_byte`, from `StateStep`).

The row's `dead` positions are `gate_phase` PCs outside its prologue and REQ/END handler, under
the chain `[0x400020, 0x400e9d]`. PID 1 is never there (`dead_never`): the frames below that
`gate_phase` frame are exactly the REQ arm's CALL and `gate_main`'s frame (`stack_three`: the
frames are linked by function, `FnTop.linked`; `gate_main` is called only from the entry stub,
which no CALL targets), so `ReqArm.RInv.phase` applies: PID 1 is on the
prologue (`PTag`) or in `reqPCs`.

Premises: `StateStep` (`StateDefs.lean`), the transfer coverage and the engine's parts (both main-proof facts,
as in `ReqArm.rinv_of_inv`), and the read-section walk at every state (`walkAt`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Census.Prov
open Sub.Kept
open LinuxUser.Machine (ThreadContext)
open Sub.Pid1OpenSites.Launch.ReqArm (reqPCs proPCs PTag)

/-! ### The stack under the REQ arm's CALL -/

/-- Every CALL to `gate_main` lies in the entry stub. -/
theorem main_caller {p c : Nat} (mem : (p, Flow.call 0x400980 c) ∈ successors) :
    fnOf p = 0x400000 := by
  have all : successors.all (fun r => match r.2 with
      | .call t _ => t != 0x400980 || fnOf r.1 == 0x400000
      | _ => true) = true := by decide +kernel
  have := List.all_eq_true.mp all _ mem
  simpa using this

theorem fnOf_e9d : fnOf 0x400e9d = 0x400980 := by decide +kernel

/-- Below a frame of the REQ arm's CALL `0x400e9d` there is exactly one frame. -/
theorem stack_three {h s w} (inv : Invariant installed h s w) (top : FnTop h s) {g f : CallFrame}
    {rest : List CallFrame} (cs : callStack h = g :: f :: rest)
    (pf : Sub.Pid1Stack.callPC f = 0x400e9d) : ∃ b, rest = [b] := by
  have linked := top.linked
  rw [cs] at linked
  obtain ⟨_, atF, linkedRest⟩ := linked
  rw [pf, fnOf_e9d] at atF
  cases rest with
  | nil => exact absurd (show (0x400980 : Nat) ∈ rootFns from atF) (by decide)
  | cons b rest2 =>
    have memB : b ∈ callStack h := by rw [cs]; simp
    obtain ⟨t, target, flow⟩ := frame_flow inv memB
    have t9 : t = 0x400980 := Option.some.inj (target.symm.trans atF)
    subst t9
    have fb : fnOf (Sub.Pid1Stack.callPC b) = 0x400000 := main_caller flow
    obtain ⟨atB, _⟩ := linkedRest
    rw [fb] at atB
    cases rest2 with
    | nil => exact ⟨b, rfl⟩
    | cons c _ =>
      have memC : c ∈ callStack h := by rw [cs]; simp
      exact absurd atB (frame_not_entry inv memC)

/-! ### The dead positions -/

theorem dead_ok : reqState.dead.all (fun p => p.lo == p.hi && p.chain == [0x400020, 0x400e9d] &&
    !(reqPCs.contains p.lo) && !(proPCs.contains p.lo) && ReleasePC.reached p.lo) = true := by
  decide +kernel

/-- PID 1 is never at a dead position of `reqState`. -/
theorem dead_never (coverage : GateTransferCoverage)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) :
    ∀ p ∈ reqState.dead, Never p := by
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
      have rinv := Sub.Pid1OpenSites.Launch.ReqArm.rinv_of_inv coverage partsOf inv
      rcases rinv.phase g f b cs pg.symm pf.symm ctx here (rip ▸ reached) with tag | inReq
      · have m : proPCs.contains p.lo = true := List.contains_iff_mem.mpr (rip ▸ tag.mem)
        rw [m] at npro
        cases npro
      · have m : reqPCs.contains p.lo = true := List.contains_iff_mem.mpr (rip ▸ inReq)
        rw [m] at nreq
        cases nreq

/-! ### `RequestFailState` -/

theorem reqState_off : WritersOff reqState = true := by decide +kernel

/-- **`RequestFailState`** from `StateStep`, the transfer coverage, the engine's parts and the
walk. -/
theorem requestFailState_of (step : StateStep) (coverage : GateTransferCoverage)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) : RequestFailState := by
  intro h s w inv sel pc
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have rip : s.RIP.toNat = 0x40100a ∨ s.RIP.toNat = 0x40102b ∨ s.RIP.toNat = 0x40105a := by
    rcases pc with e | e | e <;> simp [e]
  have onLive : ∃ p ∈ reqState.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x401005, 0x40105a, []⟩, by simp [reqState], ?_, ?_, List.nil_prefix⟩
    · show 0x401005 ≤ s.RIP.toNat
      omega
    · show s.RIP.toNat ≤ 0x40105a
      omega
  have holds := Row.holds_of_regs reqState reqState_closed (fun _ m => by simp [reqState] at m) rfl
    (dead_never coverage partsOf) inv (partsOf inv) (past_parts partsOf inv)
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, _, sel0, anch, byte⟩ :=
    since_byte reqState_off step partsOf inv (holds _ here onLive)
  have pc0 : e0.before.RIP.toNat = 0x400e89 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [reqState, List.mem_singleton] at mem
      subst mem
      change 0x400e89 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400e89 at hi
      omega
    · simp [reqState] at mem
  have state0 : Control.gateByte e0.before stateAddr = some 3 := by
    have vis := (walk inv0).live sel0
    rw [pc0] at vis
    unfold Vis at vis
    rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, state⟩ := vis.1
    exact state
  have stepE : Engine.step P e0.before e0.decision = .next e0.after e0.events :=
    Cleanup.reached_member_step inv.reached (by rw [eq]; simp)
  have keep := step inv0 (partsOf inv0) (past_parts partsOf inv0) stepE
    (fun _ _ _ wr => by rw [pc0] at wr; simp [writerPCs] at wr)
  rw [byte, keep, state0]

end ProvableZdr.Gate.Proof.Pid1Entries.State
