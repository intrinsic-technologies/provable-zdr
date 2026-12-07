import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- A straight-line block with a fixed RSP and no live outgoing flags.
Each memory operand is a verified slice of the nested callee's stack. -/
inductive StackBlock {text} (tbl : BodyTable text) (depth reserve : Nat) : Nat → BitVec 64 → BitVec 64 → Prop where
  | stop {pc} : StackBlock tbl depth reserve 0 pc pc
  | reg {n pc next stop} : RegisterEffect.DeadRow tbl pc next → StackBlock tbl depth reserve n next stop →
      StackBlock tbl depth reserve (n+1) pc stop
  | load {n stop} (x : ScalarLoad) (disp : Nat) : x.Registered tbl →
      (∀ r : RamState, x.addr r = stackPtr r+BitVec.ofNat 64 disp) → disp ≤ depth →
      x.bits/8 ≤ depth-disp+8 → RegisterEffect.PreservesStack tbl x.pc →
      StackBlock tbl depth reserve n (x.pc+BitVec.ofNat 64 x.length) stop →
      StackBlock tbl depth reserve (n+1) x.pc stop
  | store {n stop} (x : ScalarStore) {value : StoreSource x.bits} (disp : Nat) : x.Registered tbl →
      x.op = .move value → (∀ r : RamState, x.addr r = stackPtr r+BitVec.ofNat 64 disp) → disp ≤ depth →
      x.bits/8 ≤ depth-disp+8 → 0 < x.bits/8 → RegisterEffect.PreservesStack tbl x.pc →
      StackBlock tbl depth reserve n (x.pc+BitVec.ofNat 64 x.length) stop →
      StackBlock tbl depth reserve (n+1) x.pc stop

namespace StackBlock
scoped macro "stack_reg " next:term : tactic => `(tactic|
  apply StackBlock.reg (next := $next) (RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl))

scoped macro "stack_load " x:term " at " disp:term : tactic => `(tactic|
  apply StackBlock.load $x $disp (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    (by decide) (by decide) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

scoped macro "stack_store " x:term " at " disp:term : tactic => `(tactic|
  apply StackBlock.store $x $disp (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
    (fun _ => rfl) (by decide) (by decide) (by decide) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

end StackBlock

/-- Execute a measured block at the callee's fixed frame offset, for every
interleaving of the parent process. -/
theorem StackBlock.runWithin {h e ret state initial f g n m first tick s depth reserve pc stop count live}
    {w : Wrapper} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (stack : Stack.Valid s reserve)
    (inside : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a)
    (avoids : (Stack.region s reserve).Avoids (fun a => P256.Spec.Program.Routines.InProgram a ∨ P256.Spec.Program.Routines.InPageTables a))
    (fits : depth ≤ reserve) (small : depth < 2^64)
    (checked : StackBlock (keyBodyTable w key) depth reserve count pc stop)
    (past : first ≤ tick) (base : StackAt (w := w) (key := key) v s tick pc live depth) :
    StackAt (w := w) (key := key) v s (tick+count) stop (fun _ => False) depth := by
  induction checked generalizing tick live with
  | stop => exact ⟨nestedEntry base.atPC,base.position⟩
  | reg row _ ih =>
    have next := StackAt.deadBlock key v rc ep call machine valid fp src (.last row) base
    simpa only [Nat.add_comm 1,Nat.add_assoc] using ih (by omega) next
  | load x disp row addr within extent keeps _ ih =>
    have next := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered past stack inside x row
      base.atPC (offset := depth-disp) (fun here => (addr _).trans
        (ScalarFrame.scalar_stack_address (base.position here) small within))
      (by omega) extent
    have loc := StackAt.mk next (RegisterEffect.AtPC.keepRegister (reg := 4) src base.atPC next base.position keeps)
    simpa only [Nat.add_comm 1,Nat.add_assoc] using ih (by omega) loc
  | store x disp row move addr within extent pos keeps _ ih =>
    have next := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered past stack inside x row
      move base.atPC (offset := depth-disp) (fun here => (addr _).trans
        (ScalarFrame.scalar_stack_address (base.position here) small within)) avoids (by omega) extent pos
    have loc := StackAt.mk next (RegisterEffect.AtPC.keepRegister (reg := 4) src base.atPC next base.position keeps)
    simpa only [Nat.add_comm 1,Nat.add_assoc] using ih (by omega) loc

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
