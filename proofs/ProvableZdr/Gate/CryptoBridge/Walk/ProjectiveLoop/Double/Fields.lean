import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Push
import P256.Proofs.Projective.Double.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Rows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Double
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation
import ProvableZdr.Gate.CryptoBridge.Walk.FieldAddition
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Spec P256.Proofs.Field P256.Proofs.Projective.Double P256.Proofs.Program.FieldCall
attribute [local instance] bodyBindings

private theorem binaryPush {off : Nat} {target : BitVec 64}
    (site : (off,target.toNat) ∈ binarySites) : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off)
      target (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)) := by
  simp only [binarySites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
  rcases site with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩
  all_goals
    have h := congrArg (BitVec.ofNat 64) eq
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
    rw [h]
    exact StackPush.register rfl rfl rfl

private theorem doublePush {off : Nat} (site : off ∈ doublingSites) :
    StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x1137f0
      (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)) := by
  simp only [doublingSites,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact StackPush.register rfl rfl rfl

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : CalleePre s (returnBoundary initial) 0x105d80 0 96 1016 .rdi)
    (inside : ∀ a, (Stack.region s 1016).Contains a → p256Owned w e a)

include rc ep call fp src pre inside in
private theorem readStackField {c : RamState} {reg off}
    (addr : c.regValue reg = stackPtr s-BitVec.ofNat 64 off)
    (bounded : (registerRegion c reg 32).Bounded) (fits : off ≤ 1016) (extent : 32 ≤ off+8) :
    v.Covers (registerRegion c reg 32) :=
  ownedRegisterCovers w v rc ep call fp src bounded (fun a hit => inside a (nestedRegisterRegion pre.stack addr fits extent hit))

include rc ep call machine valid fp src entered pre inside in
theorem binaryField {tick target reserve op x y t} (multiply : Sec1.FieldMultiplyRows)
    (operation : FieldOperation target reserve op) (site : BinaryCallSite 1016 728 target reserve)
    (mem : (site.codeOffset,target.toNat) ∈ binarySites)
    (path : Advances (returnBoundary initial) tick s t) (frame : FrameState s t 96 1016 728)
    (base : P256At image v (first+tick) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) (fun _ => False)) :
    BinaryContinuation s t (returnBoundary initial) site x y op (fun n _ => P256At image v (first+(tick+n))
      (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) := by
  have p := pushAt image v rc ep call machine valid fp src entered pre inside path frame (binaryPush mem) base
  have provider : Sec1.BinaryFieldRows target reserve (fun _ => True) op := by
    cases operation with
    | multiply => exact multiply
    | add => exact fieldAdditionRows
    | subtract => exact PointAdd.fieldSubRows
  intro c one sp retEq si dx di _ cp lhs rhs
  have la := site.layout.inputAbove
  have ra := site.rightAbove
  have out := site.layout.outputAbove
  have cap := site.layout.capacity
  rw [site.stack] at la out cap
  obtain ⟨n,u,run,result,value,returned⟩ := provider x y w image args v rc ep call machine valid fp src
    ((entered.trans path).trans one) p ⟨cp,trivial,lhs,rhs⟩ (by
      intro region member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact readStackField v rc ep call fp src pre inside si cp.inputBounded (by omega) site.layout.inputEnd
      · exact readStackField v rc ep call fp src pre inside dx cp.rightBounded (by omega) site.rightEnd)
    (fun a hit => inside a (hit.elim (nestedRegisterRegion pre.stack di (by omega) site.layout.outputEnd)
      (nestedSubframe pre.stack sp cap)))
  exact ⟨n,u,run,result,value,by simpa only [retEq,Nat.add_assoc] using returned⟩

include rc ep call machine valid fp src entered pre inside in
theorem doubleField {tick off x t} (layout : StackCallLayout 1016 32 32 16) (mem : off ∈ doublingSites)
    (path : Advances (returnBoundary initial) tick s t) (frame : FrameState s t 96 1016 728)
    (base : P256At image v (first+tick) (Extracted.textAddress+BitVec.ofNat 64 off) (fun _ => False))
    {c} (one : Advances (returnBoundary initial) 1 t c)
    (effect : (callEffect (fun _ => 0x1137f0) (Extracted.textAddress+BitVec.ofNat 64 off+5) t).Holds t c)
    (sp : stackPtr c = stackPtr s-736) (si : c.regValue .rsi = stackPtr s-BitVec.ofNat 64 layout.inputOffset)
    (di : c.regValue .rdi = stackPtr s-BitVec.ofNat 64 layout.outputOffset)
    (cp : CalleePre c (returnBoundary initial) 0x1137f0 32 32 16) (field : MontgomeryAt c (c.regValue .rsi) x) :
    ∃ n u, Advances (returnBoundary initial) n c u ∧ CalleeResult c u (returnBoundary initial) 32 16 ∧
      MontgomeryAt u (c.regValue .rdi) ((x+x)%Operations.domain.p) ∧ P256At image v (first+(tick+(1+n)))
        (Extracted.textAddress+BitVec.ofNat 64 off+5) (fun _ => False) := by
  have p := pushAt image v rc ep call machine valid fp src entered pre inside path frame (doublePush mem) base
  have cap := layout.capacity
  have la := layout.inputAbove
  have out := layout.outputAbove
  have read := readStackField v rc ep call fp src pre inside si cp.inputBounded (by omega) layout.inputEnd
  obtain ⟨n,u,run,result,value,returned⟩ := PointAdd.fieldDoubleRows x w image args v rc ep call machine valid fp src
    ((entered.trans path).trans one) p ⟨cp,field⟩ (by simpa only [List.mem_singleton,forall_eq] using read)
    (fun a hit => inside a (hit.elim (nestedRegisterRegion pre.stack di (by omega) layout.outputEnd)
      (nestedSubframe pre.stack sp (by decide))))
  have retEq : (returnBoundary c).rip = Extracted.textAddress+BitVec.ofNat 64 off+5 := (callEffect_stack effect).1
  exact ⟨n,u,run,result,value,by simpa only [retEq,Nat.add_assoc] using returned⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
