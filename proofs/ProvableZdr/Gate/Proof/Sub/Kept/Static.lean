import ProvableZdr.Gate.Proof.Sub.Kept.Row
import ProvableZdr.Gate.Census.Prov.Check

/-! # Static data of the "kept since" engine

Two facts about PID 1's own instructions that the engine takes from elsewhere, stated here so
that they can be proved independently of it.

* `FnTop`: the function of PID 1's PC is the target of its top frame's CALL. The engine uses it
  at a RET: the instruction that returns to the continuation of a CALL lies in the function that
  CALL entered, so the closure check need only look at that function's RETs.
* `RegSpec`: the registers one instruction may assign. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

namespace Sub.Kept

/-- The entries of the functions of the measured gate text, in decreasing order: the entry point
and every measured CALL target. -/
def fnEntries : List Nat := [
  0x406820, 0x4067f0, 0x406720, 0x4066d0, 0x4065d0, 0x406580, 0x406578, 0x406520, 0x406410,
  0x4063b0, 0x406310, 0x4062b0, 0x406060, 0x406010, 0x405e70, 0x405e60, 0x405e49, 0x405e40,
  0x405e30, 0x405e1f, 0x4011a0, 0x400980, 0x4005f0, 0x400560, 0x400510, 0x400400, 0x4003f0,
  0x4003d0, 0x4003b0, 0x400390, 0x400370, 0x400350, 0x400330, 0x400310, 0x4002e0, 0x4002c0,
  0x4002a0, 0x400280, 0x400260, 0x400240, 0x400220, 0x400200, 0x4001e0, 0x4001c0, 0x4001a0,
  0x400180, 0x400160, 0x400140, 0x400120, 0x400100, 0x4000e0, 0x4000c0, 0x400083, 0x400047,
  0x400014, 0x400000]

/-- The function of a gate PC: the greatest entry at or below it. -/
def fnOf (pc : Nat) : Nat := (fnEntries.find? (· ≤ pc)).getD 0

/-- The measured control flow of the instruction at `pc`. -/
def flowAt (pc : Nat) : Option Flow := (successors.find? (·.1 == pc)).map (·.2)

/-- The static target of the CALL at `pc`. -/
def callTarget (pc : Nat) : Option Nat :=
  match flowAt pc with
  | some (.call target _) => some target
  | _ => none

/-- The functions PID 1 runs with no live frame: the entry stub, and `gate_stop` after it has
retired the stack. -/
def rootFns : List Nat := [0x400000, 0x400083]

/-- The function `fn` runs on top of the stack `cs`. -/
def FnAt : List CallFrame → Nat → Prop
  | [], fn => fn ∈ rootFns
  | f :: _, fn => callTarget (Sub.Pid1Stack.callPC f) = some fn

/-- Each frame's CALL lies in the function the frame below entered. -/
def FnLinked : List CallFrame → Prop
  | [] => True
  | f :: below => FnAt below (fnOf (Sub.Pid1Stack.callPC f)) ∧ FnLinked below

/-- The function of PID 1's PC is the target of its top frame's CALL, and the live frames are
nested the same way. Nothing is claimed while PID 1 is outside the measured gate text. -/
structure FnTop (h : List Edge) (s : KernelState) : Prop where
  top : ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true →
    FnAt (callStack h) (fnOf ctx.RIP.toNat)
  linked : FnLinked (callStack h)

/-- PID 1's own instruction at `pc`, which is not a SYSCALL, keeps every register outside
`assigned`. -/
def RegSpec (pc : Nat) (assigned : List X86.Syntax.Reg) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ reg, reg ∉ assigned → u.regValue reg = s.regValue reg

end Sub.Kept
end ProvableZdr.Gate.Proof
