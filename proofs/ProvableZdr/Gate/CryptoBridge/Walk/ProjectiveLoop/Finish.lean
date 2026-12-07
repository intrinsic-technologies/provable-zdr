import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Return
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Copies
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks
import P256.Proofs.Projective.Multiply.Machine.Loop.Finish

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply P256.Proofs.Projective.Multiply.Machine Loop Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private theorem outputArgs : StackBlock table 376 1400 4 0x103425 0x103437 := by
  stack_reg 0x10342a
  stack_reg 0x10342f
  stack_load ⟨0x10342f,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  stack_reg 0x103437
  exact .stop

theorem finishRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Loop.Pre s (returnBoundary initial)) {points : Fin 8 → Projective} (stateT : Round.LoopState s t points 64)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (dest : ∀ a, (registerRegion s .rdi 96).Contains a → p256Owned w e a)
    {length : Nat} (elapsed : start+length = tick) (run : Advances (returnBoundary initial) length s t)
    (base : P256At image v tick 0x103425 (fun _ => False)) :
    ∃ n u, Advances (returnBoundary initial) n s u ∧ CalleeResult s u (returnBoundary initial) 96 1400 ∧
      ProjectiveAt u (s.regValue .rdi) (ProjectiveLoop.linearCombination points (Round.digits s)) ∧
      P256At image v (start+n) (returnBoundary s).rip (fun _ => False) := by
  subst tick
  obtain ⟨a,four,frame,ip,si,di,count,point⟩ := finish_copy pre stateT
  have p4 := frameBlock image v rc ep call machine valid fp cursor entry pre inside past path stateT.toFrameState outputArgs base
  obtain ⟨ready,b,twelve,fb,ipB,value,_⟩ := transfer_marked pre frame ip si di count point
  have p16 := copyPoint image v rc ep call machine valid fp cursor (path.trans four) pre
    (off := 0x3437) (by decide) ip p4 ready
    (by rw [si]; exact stackWatched v rc ep call fp cursor pre.stack inside (by decide) (by decide))
    (by intro j hj; rw [di]; exact dest _ (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hj))
  rw [show Extracted.textAddress+BitVec.ofNat 64 0x3437+3 = 0x10343a from by decide] at p16
  have toB := (run.trans four).trans twelve
  obtain ⟨u,eight,result,mem,pEnd⟩ := returnRows image v rc ep call machine valid fp cursor entry toB pre fb ipB inside
    (by simpa only [Nat.add_assoc] using p16)
  exact ⟨length+4+12+8,u,toB.trans eight,result,value.of_bytes_eq (fun i hi => by rw [mem]),
    by simpa only [Nat.add_assoc] using pEnd⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
