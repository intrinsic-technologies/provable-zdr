import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinary
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.BinaryEntry
import P256.Proofs.Sec1.Affine.State
import P256.Proofs.Program.CalleeStackRegion

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Field P256.Proofs.Program.FieldCall
open P256.Proofs.Program.ScalarFrame (workRegion)
attribute [local instance] bodyBindings

theorem affineStackCovers {h e ret state initial f g n m s bytes}
    {w : Wrapper} (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (region : MemoryRegion) (sub : ∀ a, region.Contains a → (Stack.region s 3360).Contains a) : v.Covers region := by
  intro i
  let a := region.start+i.val
  have regionHit := sub a ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
  have high := regionHit.2
  rw [stack_region_end] at high
  have lim := (stack_bounds pre.stack).2
  have eq : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
  · rw [eq]; omega
  · rw [eq]; exact inside _ regionHit

/-- Pair the actual CALL and its callee's RET for an affine field operation.
The frame-preservation result records the bytes needed at later field calls. -/
theorem affineBinary {entry reserve control op} (operationRows : BinaryFieldRows entry reserve control op)
    (site : BinaryCallSite 3360 760 entry reserve)
    {h e ret state initial f g n m first j s t bytes x y live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) (frame : Frame s t)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (left : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y)
    (mode : control (t.regValue .rcx))
    (base : BodyAt w key v j (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) live)
    (checked : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) entry
      (.imm (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + 5))) :
    let resume := Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + 5
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Frame s u ∧ u.RIP = resume ∧
      MontgomeryAt u (stackPtr s-BitVec.ofNat 64 site.layout.outputOffset) (op x y) ∧
      (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = t.regValue r) ∧
      (∀ off len : Nat, off ≤ 760 → len ≤ off+8 → (off+32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset+len ≤ off) →
        ∀ i < len, u.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]? =
          t.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3360] ∧ BodyAt w key v (j+count) resume (fun _ => False) := by
  intro resume
  obtain ⟨c,step,cp,flag,vx,vy,si,dx,di,sp,retC,finish⟩ :=
    Uncompressed.Curve.binary_entry pre.toCalleePre frame site rip left right dst hx hy
  have loc : StackAt (w := w) (key := key) v s j (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact frame.rsp⟩
  have push := StackAt.push key v rc ep call machine valid fp src entered past loc
    (forWrapper image (fun tbl => StackPush.Registered tbl _ _ _) checked) pre.stack
    (fun a hit page => pre.avoids _ (by simp) a hit (.inr page)) inside (by decide) (by decide)
  have subset := site.layout.regions_within pre.stack sp si di
  have readR : v.Covers (registerRegion c .rdx 32) := by
    apply affineStackCovers v rc ep call fp src pre inside
    intro a hit
    have above := site.rightAbove
    apply stack_buffer_contains pre.stack (offset := site.rightOffset) (len := 32) (by omega) site.rightEnd
    simpa only [registerRegion,dx] using hit
  obtain ⟨n,u,ran,res,value,atU⟩ := operationRows x y w image args v rc ep call machine valid fp src
    (toT.trans step) (nestedEntry push.atPC) ⟨cp,by rwa [flag],vx,vy⟩ (by
      intro region hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact affineStackCovers v rc ep call fp src pre inside _ (subset _ (by simp))
      · exact readR) (by
      intro a hit
      apply inside
      rcases hit with dst | stack
      · exact subset _ (by simp) _ dst
      · exact subset _ (by simp) _ stack)
  obtain ⟨st,ip,raw,abi,kept,writes⟩ := finish res value
  rw [retC] at atU
  exact ⟨1+n,u,step.trans ran,st,ip,raw,abi,kept,writes,by simpa only [Nat.add_assoc] using atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
