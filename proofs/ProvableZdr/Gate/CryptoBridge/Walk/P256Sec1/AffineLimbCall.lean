import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.LimbRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineZero
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.LimbCall

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse P256.Proofs.Field
open P256.Proofs.Program.ScalarFrame (workRegion)
attribute [local instance] bodyBindings

/-- The affine parser uses an in-place selector at each of its two limb
calls. Both operands and the nested return slot lie in its original frame. -/
theorem affineLimbCall (y : Bool) {h e ret state initial f g n m first j s t bytes x live} {select : Bool}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) (frame : Frame s t)
    (rip : t.RIP = if y then 0x11078b else 0x11095a)
    (counts : t.regValue .rsi = 4 ∧ t.regValue .rcx = 4) (source : t.regValue .rdx = stackPtr s-744)
    (dest : t.regValue .rdi = stackPtr s-BitVec.ofNat 64 (if y then 592 else 384))
    (zero : MontgomeryAt t (t.regValue .rdi) 0) (value : MontgomeryAt t (stackPtr s-744) x)
    (choice : t.regValue .r8 = if select then 1 else 0)
    (base : BodyAt w key v j (if y then 0x11078b else 0x11095a) live) :
    let output := if y then 592 else 384
    let resume : BitVec 64 := if y then 0x110790 else 0x11095f
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Frame s u ∧ u.RIP = resume ∧
      MontgomeryAt u (stackPtr s-BitVec.ofNat 64 output) (if select then x else 0) ∧
      (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = t.regValue r) ∧
      (∀ off len : Nat, off ≤ 760 → len ≤ off+8 → (off+32 ≤ output ∨ output+len ≤ off) → ∀ i < len,
        u.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]? =
          t.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3360] ∧ BodyAt w key v (j+count) resume (fun _ => False) := by
  intro output resume
  let site := if y then 0x1078b else 0x1095a
  let disp : BitVec 32 := if y then 0x8a30 else 0x8861
  have retAddr : Extracted.textAddress + BitVec.ofNat 64 site + 5 = resume := by cases y <;> rfl
  obtain ⟨c,one,cp,flag,si,di,sp,retC,finish⟩ := limb_entry pre frame (out := output)
    (by cases y <;> decide) (by cases y <;> decide) site disp (by cases y <;> decide)
    (by cases y <;> decide +kernel) (by cases y <;> decide) (by cases y <;> exact rip)
    counts source dest (dest ▸ zero) value choice
  have location : StackAt (w := w) (key := key) v s j (if y then 0x11078b else 0x11095a) live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact frame.rsp⟩
  have checked : StackPush.Registered table (if y then 0x11078b else 0x11095a) 0x1191c0 (.imm resume) := by
    cases y <;> exact StackPush.register rfl rfl rfl
  have pushed := StackAt.push key v rc ep call machine valid fp src entered past location
    (forWrapper image (fun tbl => StackPush.Registered tbl _ _ _) checked) pre.stack
    (fun addr hit page => pre.avoids _ (by simp) addr hit (.inr page)) inside (by decide) (by decide)
  have srcRegion (a : Nat) (hit : (registerRegion c .rdx 32).Contains a) : (Stack.region s 3360).Contains a := by
    apply stack_buffer_contains pre.stack (offset := 744) (len := 32) (by decide) (by decide)
    change (MemoryRegion.mk (c.regValue .rdx).toNat 32).Contains a at hit
    rw [si] at hit
    exact hit
  have dstRegion (a : Nat) (hit : (registerRegion c .rdi 32).Contains a) : (Stack.region s 3360).Contains a := by
    apply stack_buffer_contains pre.stack (offset := output) (len := 32) (by cases y <;> decide) (by cases y <;> decide)
    simpa only [registerRegion,di] using hit
  have read (region : MemoryRegion) (contained : ∀ a, region.Contains a → (Stack.region s 3360).Contains a) : v.Covers region := by
    intro i
    let addr := region.start+i.val
    have hit := contained addr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
    have lim := (stack_bounds pre.stack).2
    have high := hit.2
    rw [stack_region_end] at high
    have eq : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
    apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
    · rw [eq]; omega
    · rw [eq]; exact inside _ hit
  obtain ⟨n,u,ran,res,selected,pair⟩ := limbRows select w image args v rc ep call machine valid fp src
    (toT.trans one) (nestedEntry pushed.atPC) ⟨cp,flag⟩ (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact read _ srcRegion
      · exact read _ dstRegion) (by
      intro a hit
      apply inside
      rcases hit with dest | tmp
      · exact dstRegion _ dest
      · have pos : (stackPtr c).toNat = (stackPtr s).toNat-768 := by rw [sp]; exact stack_sub_toNat pre.stack (by decide : 768 ≤ 3360)
        change (stackPtr c).toNat-80 ≤ a ∧ a < (Stack.region c 80).start+(Stack.region c 80).size at tmp
        rw [stack_region_end,pos] at tmp
        change (stackPtr s).toNat-3360 ≤ a ∧ a < (Stack.region s 3360).start+(Stack.region s 3360).size
        rw [stack_region_end]
        constructor <;> omega)
  obtain ⟨st,ip,raw,regs,kept,writes⟩ := finish res selected
  rw [retC,retAddr] at pair
  exact ⟨1+n,u,one.trans ran,st,ip.trans retAddr,raw,regs,kept,writes,by simpa only [Nat.add_assoc] using pair⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
