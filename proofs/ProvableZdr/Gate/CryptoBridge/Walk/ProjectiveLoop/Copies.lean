import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Copy
import P256.Proofs.Projective.Multiply.Machine.Loop.Interface
import P256.Proofs.Projective.Constants

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply.Machine.Loop
attribute [local instance] bodyBindings

private def copySites : List Nat := [0x327d,0x32c5,0x32ff,0x338b,0x33bb,0x3437]

private theorem copySite {off} (member : off ∈ copySites) :
    CopyRepeat.CopyRepeatRow table .words (Extracted.textAddress+BitVec.ofNat 64 off) ∧ off+3 < 118431 := by
  simp only [copySites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨⟨_,rfl,rfl,rfl,rfl⟩,by decide⟩

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
  {h e ret state initial f g n m} (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include image fp valid in
theorem identityWatched : ∀ j < 96, v.watch (0x202490 + BitVec.ofNat 64 j) := by
  have loaded : Routines.ProgramLoaded initial := by
    have saved := keyLoadedAtEntry valid
    cases w <;> first | exact saved | contradiction
  intro j bound
  have rd := Projective.Constants.identity_readable loaded
  have small : ((0x202490 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x202490+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by change 0x202490+j < 2^64; omega)]
    rfl
  exact fp.ram _ (by rw [small]; omega) (.inr (by rw [small]; omega)) (rd.mem j bound)

include rc ep call fp src in
theorem stackWatched {s : RamState} {offset reserve len : Nat} (stack : Stack.Valid s reserve)
    (inside : ∀ a, (Stack.region s reserve).Contains a → p256Owned w e a)
    (fits : offset ≤ reserve) (extent : len ≤ offset+8) :
    ∀ j < len, v.watch (stackPtr s-BitVec.ofNat 64 offset+BitVec.ofNat 64 j) := by
  intro j hj
  have hit := stack_buffer_contains stack fits extent
    (memoryRegion_contains_add (stack_buffer_bounded stack fits extent) (Nat.le_refl _) (Nat.le_refl _) hj)
  apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp) _ _ (inside _ hit)
  have bounds := stack_bounds stack
  have upper := hit.2
  rw [stack_region_end] at upper
  omega

include rc ep call machine valid fp src in
/-- Pair a measured point copy with the twelve raw MOVSQ iterations. -/
theorem copyPointAt {tick t live off} (path : Advances (returnBoundary initial) tick initial t)
    (outer : ¬ Routines.InProgram (returnBoundary initial).rip)
    (row : CopyRepeat.CopyRepeatRow table .words (Extracted.textAddress+BitVec.ofNat 64 off))
    (bound : off+3 < 118431)
    (ip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 off)
    (base : P256At image v tick (Extracted.textAddress+BitVec.ofNat 64 off) live)
    (ready : P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12)
    (fromBytes : ∀ j < 96, v.watch (t.regValue .rsi+BitVec.ofNat 64 j))
    (toBytes : ∀ j < 96, p256Owned w e (t.regValue .rdi+BitVec.ofNat 64 j).toNat) :
    P256At image v (tick+12) (Extracted.textAddress+BitVec.ofNat 64 off+3) live := by
  have later : Extracted.textAddress+BitVec.ofNat 64 off+3 = Extracted.textAddress+BitVec.ofNat 64 (off+3) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  exact CopyRepeat.copyPhasePrefix (p256Key image) v rc ep call machine valid fp src .words
    (forWrapper image (fun b => CopyRepeat.CopyRepeatRow b .words _) row) base path ip
    ready.counter (fun _ => ready) (boundary_ne_program outer (inProgram_of_textOffset off (by omega)))
    (boundary_ne_program outer (by
      rw [show _ + BitVec.ofNat 64 CopySite.words.length = _ from later]
      exact inProgram_of_textOffset _ bound)) fromBytes toBytes

include rc ep call machine valid fp src in
/-- Each of the six MOVSQ sites copies a whole projective point in twelve iterations. -/
theorem copyPoint {tick s t live off} (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) (site : off ∈ copySites)
    (ip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 off)
    (base : P256At image v tick (Extracted.textAddress+BitVec.ofNat 64 off) live)
    (ready : P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12)
    (fromBytes : ∀ j < 96, v.watch (t.regValue .rsi+BitVec.ofNat 64 j))
    (toBytes : ∀ j < 96, p256Owned w e (t.regValue .rdi+BitVec.ofNat 64 j).toNat) :
    P256At image v (tick+12) (Extracted.textAddress+BitVec.ofNat 64 off+3) live := by
  obtain ⟨row,bound⟩ := copySite site
  exact copyPointAt image v rc ep call machine valid fp src path pre.outerBoundary row bound ip base ready fromBytes toBytes

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
