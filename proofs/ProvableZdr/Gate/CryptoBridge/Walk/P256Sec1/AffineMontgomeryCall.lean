import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineConversion
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.ConversionCall
import P256.Proofs.Program.CalleeStackRegion

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse
open P256.Proofs.Field P256.Proofs.SecretKeyFromBytes.Scalar
open P256.Proofs.Program.ScalarFrame (workRegion)
attribute [local instance] bodyBindings

private theorem coversConstant {e : Edge} {initial im} (v : EntryView e.after initial)
    (fp : Footprint v im) (loaded : ProgramLoaded initial) (address : BitVec 64)
    (fixed : address = 0x202d88 ∨ address = 0x202dc8) :
    v.Covers ⟨address.toNat, 32⟩ := by
  intro i
  have bound := Decompress.Convert.constant_region_bounded fixed
  have small : address.toNat + i.val < 2^32 := by
    change address.toNat + 32 < 2^32 at bound
    have := i.isLt
    change i.val < 32 at this
    omega
  have eq : (BitVec.ofNat 64 (address.toNat + i.val)).toNat = address.toNat + i.val :=
    Nat.mod_eq_of_lt (by omega)
  apply fp.ram
  · rwa [eq]
  · right
    rw [eq]
    have low : 0x3000 ≤ address.toNat := by rcases fixed with rfl | rfl <;> decide
    omega
  · obtain ⟨byte, found⟩ := Decompress.Convert.constant_region_allocated loaded fixed
      (BitVec.ofNat 64 (address.toNat+i.val)) (by
        rw [eq]
        exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩)
    exact Option.isSome_iff_exists.mpr ⟨byte,found⟩

private def coordinateLayout : StackCallLayout 3360 32 32 160 :=
  ⟨768,592,744,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- Pair either direct conversion CALL through the multiplier's RET, keeping
the decoder frame, its saved registers and the bytes outside the output. -/
theorem affineConversionCall (multiply : CoordinateMontgomeryRows) {h e ret state initial f g n m first j s t bytes x live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) (frame : Frame s t)
    (y : Bool) (rip : t.RIP = if y then 0x11072b else 0x1108fc)
    (source : t.regValue .rsi = stackPtr s - 592) (dest : t.regValue .rdi = stackPtr s - 744)
    (raw : Nat256At t (stackPtr s - 592) x) (right : t.regValue .rdx = 0x202dc8)
    (modulus : t.regValue .rcx = 0x202d88) (inverse : t.regValue .r8 = 1)
    (base : BodyAt w key v j (if y then 0x11072b else 0x1108fc) live) :
    let pc : BitVec 64 := if y then 0x110730 else 0x110901
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Frame s u ∧ u.RIP = pc ∧
      MontgomeryAt u (stackPtr s - 744) (x % Operations.domain.p) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ off len : Nat, off ≤ 760 → len ≤ off + 8 → (off + 32 ≤ 744 ∨ 744 + len ≤ off) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 off + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 off + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3360] ∧ BodyAt w key v (j+count) pc (fun _ => False) := by
  intro pc
  let off : Nat := if y then 0x1072b else 0x108fc
  let disp : BitVec 32 := if y then 0xffff8840 else 0xffff866f
  have resume : Extracted.textAddress + BitVec.ofNat 64 off + 5 = pc := by cases y <;> rfl
  obtain ⟨c,one,cp,vx,si,di,sp,retC,finish⟩ := conversion_entry pre frame off disp
    (by cases y <;> decide) (by cases y <;> decide +kernel) (by cases y <;> decide)
    (by cases y <;> exact rip) source dest raw right modulus inverse
  have loc : StackAt (w := w) (key := key) v s j (if y then 0x11072b else 0x1108fc) live 760 :=
    ⟨base,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
      exact frame.rsp⟩
  have measured : StackPush.Registered table (if y then 0x11072b else 0x1108fc) 0x108f70 (.imm pc) := by
    cases y <;> exact StackPush.register rfl rfl rfl
  have pushed := StackAt.push key v rc ep call machine valid fp src entered past loc
    (forWrapper image (fun tbl => StackPush.Registered tbl _ 0x108f70 (.imm pc)) measured)
    pre.stack (fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)) inside (by decide) (by decide)
  have subset := coordinateLayout.regions_within pre.stack sp si di
  have stackRead : v.Covers (registerRegion c .rsi 32) := by
    intro i
    let addr := (registerRegion c .rsi 32).start+i.val
    have stack := subset (registerRegion c .rsi 32) (by simp) addr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
    have high := stack.2
    rw [stack_region_end] at high
    have limit := (stack_bounds pre.stack).2
    have eq : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
    apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
    · rw [eq]; omega
    · rw [eq]; exact inside _ stack
  have loaded : ProgramLoaded initial := by
    have h := keyLoadedAtEntry valid
    cases w <;> first | exact h | contradiction
  have read {r} (hr : r ∈ [registerRegion c .rsi 32,registerRegion c .rdx 32,registerRegion c .rcx 32]) : v.Covers r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact stackRead
    · unfold registerRegion
      rw [cp.right]
      exact coversConstant v fp loaded _ (.inr rfl)
    · unfold registerRegion
      rw [cp.modulus]
      exact coversConstant v fp loaded _ (.inl rfl)
  obtain ⟨n,u,run,res,value,paired⟩ := multiply x w image args v rc ep call machine valid fp src
    (toT.trans one) (nestedEntry pushed.atPC) ⟨cp,vx⟩ (fun _ hr => read hr) (by
      intro a hit
      apply inside
      rcases hit with dst | tmp
      · exact subset (registerRegion c .rdi 32) (by simp) _ dst
      · exact subset (Stack.region c 160) (by simp) _ tmp)
  obtain ⟨frameU,ipU,rawU,abi,memory,writes⟩ := finish res value
  rw [retC,resume] at paired
  exact ⟨1+n,u,one.trans run,frameU,ipU.trans resume,rawU,abi,memory,writes,by
    simpa only [Nat.add_assoc] using paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
