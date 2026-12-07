import ProvableZdr.Gate.Proof.Sub.Kept.Row
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestSpans
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArm
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.DeadKind

/-! # The two exits of `gate_phase` that the REQ/END caller never reaches

`gate_phase`'s epilogue `0x4057e4` has five predecessors: the negative exit `0x4057dd`, the REQ/END
handler's two exits `0x4030e6` and `0x40310c`, and the unconditional jumps `0x4030db` and
`0x402bda` that end two other handlers of its jump table. Under the REQ/END caller
`chain = [0x400020, 0x400e9d]` the last two are never executed. A row that walks back from the
launch header through the epilogue lists them as dead spans, which the engine asks to be `Never`.

`Never p` (`Sub/Kept/Row.lean`) is stated from the engine's parts: it takes the invariant,
`Parts h s`, and `Parts` at the source of every earlier edge, so it can be used below the history
induction (`Row.holds_src`).

`gate_phase` is entered under this chain only by `record_phase`'s call at `0x400020`, itself
called from `gate_main` at `0x400e9d` with `%edx = %r12d`, the record's kind, which is 2 (REQ) or
6 (END) on the arm `0x400e89 .. 0x400e9d` (`kindAtRequest`, `Launch/DeadKind.lean`). The dispatch
`0x4011b4 .. 0x4011c0` sends the indices 1 and 5 to the REQ/END handler `0x4011c7`, and the jumps
at `0x4030db` and `0x402bda` are not reachable from it.

The forward invariant `ReqArm.RInv` holds along one history from the engine's parts
and the record's kind at each earlier edge (`ReqArm.rinv_of_parts`). Its clause `phase` says that
under the chain PID 1 is on `gate_phase`'s prologue or in `reqPCs`, the closure of `0x4011c7`.
The frames below the `gate_phase` frame are exactly the REQ arm's CALL and `gate_main`'s frame
(`stack_three`). The proof is `State.dead_never` (`Sub/Pid1Entries/ReqState.lean`),
which takes the parts of every invariant state as a premise and so sits above the induction. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Census.Prov
open Sub.Kept
open LinuxUser.Machine (ThreadContext)
open Pid1Entries.Request (chain)
open Sub.Pid1OpenSites.Launch.ReqArm (reqPCs proPCs PTag rinv_of_parts)

/-! ### The stack under the REQ arm's CALL -/

/-- Copy of `Pid1Entries.State.main_caller`: every CALL to `gate_main` lies in the entry stub. -/
theorem main_caller {p c : Nat} (mem : (p, Flow.call 0x400980 c) ∈ successors) :
    fnOf p = 0x400000 := by
  have all : successors.all (fun r => match r.2 with
      | .call t _ => t != 0x400980 || fnOf r.1 == 0x400000
      | _ => true) = true := by decide +kernel
  have := List.all_eq_true.mp all _ mem
  simpa using this

theorem fnOf_e9d : fnOf 0x400e9d = 0x400980 := by decide +kernel

/-- Copy of `Pid1Entries.State.stack_three`: below a frame of the REQ arm's CALL `0x400e9d` there
is exactly one frame. -/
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

/-! ### The dead exits -/

theorem dead_ok : [Span.at 0x4030db chain, Span.at 0x402bda chain].all (fun p =>
    p.lo == p.hi && p.chain == [0x400020, 0x400e9d] &&
    !(reqPCs.contains p.lo) && !(proPCs.contains p.lo) && ReleasePC.reached p.lo) = true := by
  decide +kernel

/-- Under the REQ/END caller `[0x400020, 0x400e9d]`, PID 1 is never at `0x4030db` or at
`0x402bda`. Copy of `Pid1Entries.State.dead_never`, with `ReqArm.RInv` along this history
(`ReqArm.rinv_of_parts`, the record's kind from `kindAtRequest`). -/
theorem deadExits : ∀ p ∈ [Span.at 0x4030db chain, Span.at 0x402bda chain], Never p := by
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
        obtain ⟨v, inv'⟩ := Receive.inv_step_source inv split
        exact fun active atPC noChild => kindAtRequest inv'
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

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
