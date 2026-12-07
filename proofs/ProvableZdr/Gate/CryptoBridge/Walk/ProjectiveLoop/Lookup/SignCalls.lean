import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.Select
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Negate
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.LookupCall
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelect

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup
open Scanning Finishing
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1044a0 768 96 496)
    (inside : ∀ a, (Stack.region s 496).Contains a → p256Owned w e a)

include rc ep call machine valid fp src entered pre inside in
theorem selectStack {tick t}
    {x y : Nat} {select : Bool}
    (frame : FrameState s t)
    (site : BinaryCallSite 0x114380 128)
    (member : site.codeOffset ∈ signSelectSites) (path : Advances (returnBoundary initial) tick s t)
    (atSite : atRow image v (first+tick) site.codeOffset) (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y)
    (choice : t.regValue .rcx = if select then 1 else 0) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧ atRow image v (first+(tick+fuel)) (site.codeOffset+5) ∧ FrameState s u ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (if select then y else x) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 360 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) := by
  have row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x114380
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)) := by
    generalize eq : site.codeOffset = off at member ⊢
    simp only [signSelectSites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact StackPush.register rfl rfl rfl
  have pushed := pushAt image v rc ep call machine valid fp src entered pre inside path frame row atSite
  apply binary_call_tracked (op := fun x y => if select then y else x)
    (fun n => atRow image v (first+(tick+n)) (site.codeOffset+5)) pre frame site ?_ rip input right output hx hy
  intro c one child retEq si dx di cp control lv rv
  have owns := fun a (hit : (registerRegion c .rdx 32).Contains a) =>
    inside a (nestedRegisterRegion pre.stack dx (by have := site.rightAbove; omega) site.rightEnd hit)
  obtain ⟨n,u,run,result,value,returned⟩ := selectChild image v rc ep call machine valid fp src pre inside site.toStackCallSite
    ((entered.trans path).trans one) pushed child.rsp retEq si di cp (control.trans choice) lv rv
    (ownedRegisterCovers w v rc ep call fp src cp.rightBounded owns)
  refine ⟨n,u,run,result,value,?_⟩
  have stopEq : Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5 =
      Extracted.textAddress+BitVec.ofNat 64 (site.codeOffset+5) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [stopEq] at returned
  simpa only [atRow,Nat.add_assoc] using returned

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
