import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Round.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Round.Control
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Round.Digit
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Round.Lookup
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.PointDouble
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.PointAdd
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Copies

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply P256.Proofs.Projective.Multiply.Machine Loop Loop.Round
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : Loop.Pre s (returnBoundary initial))
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rsi 768))
    (digits : v.Covers (registerRegion s .rcx 65))
    (lookup : LookupRows) (doubleRows : DoubleRows) (multiply : Sec1.FieldMultiplyRows)

include rc ep call machine valid fp src entered pre inside covered digits lookup doubleRows multiply in
theorem steps : RoundSteps s s (returnBoundary initial) (fun n pc => P256At image v (first+n) pc (fun _ => False)) where
  frame := by
    intro tick off count stop t mem path frame base
    have paired := frameBlock (tick := first+tick) image v rc ep call machine valid fp src entered pre inside
      (Nat.le_add_right _ _) (entered.trans path) frame (regularBlock mem) base
    simpa only [Nat.add_assoc] using paired
  double := by
    intro tick t point site sites path frame base ip di input
    obtain ⟨n,u,run,result,returned⟩ := pointDouble image v rc ep call machine valid fp src entered (Nat.le_add_right _ _)
      (entered.trans path) pre frame inside doubleRows site sites base ip di input
    exact ⟨n,u,run,by simpa only [Nat.add_assoc] using returned,result⟩
  add := by
    intro tick t left right path frame base ip di si lhs rhs
    obtain ⟨n,u,run,result,returned⟩ := pointAdd image v rc ep call machine valid fp src entered (Nat.le_add_right _ _)
      (entered.trans path) pre frame inside multiply roundAdd (.inr rfl) base ip di si lhs rhs
    rw [show roundAdd.returnRip = 0x1033ad from by decide] at returned
    exact ⟨n,u,run,by simpa only [Nat.add_assoc] using returned,result⟩
  copy := by
    intro tick off a b t mem path ip ready si di base
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals
      have next := copyPoint image v rc ep call machine valid fp src (entered.trans path) pre (by decide) ip base ready
        (by rw [si]; exact stackWatched v rc ep call fp src pre.stack inside (by decide) (by decide))
        (by intro j hj; rw [di]; exact inside _ (ScalarFrame.stack_contains pre.toCalleePre (by decide) (by decide) ⟨j,hj,rfl⟩))
      simpa only [Nat.add_assoc] using next
  digit := by
    intro tick t n point path state base
    have next := readDigit image v rc ep call machine valid fp src entered (Nat.le_add_right _ _) (entered.trans path)
      pre state inside digits base
    simpa only [Nat.add_assoc] using next
  lookup := by
    intro tick t points digit path frame base ip di si input choice
    obtain ⟨n,u,run,returned,result⟩ := roundLookup image v rc ep call machine valid fp src entered (Nat.le_add_right _ _)
      (entered.trans path) pre frame inside covered base lookup ip di si input choice
    exact ⟨n,u,run,by simpa only [Nat.add_assoc] using returned,result⟩
  skip := by
    intro tick t u path frame base branch ip
    have next := skipTable image v rc ep call machine valid fp src entered (Nat.le_add_right _ _) (entered.trans path)
      pre frame inside base branch ip
    simpa only [Nat.add_assoc] using next
  branch := by
    intro tick remaining t u path frame base branch ip
    have next := branchRound image v rc ep call machine valid fp src entered (Nat.le_add_right _ _) (entered.trans path)
      pre frame inside base branch ip
    simpa only [Nat.add_assoc] using next

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
