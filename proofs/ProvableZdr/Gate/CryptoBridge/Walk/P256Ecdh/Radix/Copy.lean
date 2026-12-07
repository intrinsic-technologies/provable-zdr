import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Memcpy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerReturn
import P256.Proofs.Projective.Multiply.Machine.Radix.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested

namespace ProvableZdr.Gate.CryptoBridge.P256Body.RadixWalk
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Radix
open Sec1 (BodyAt outerFrame memcpyWithin)
attribute [local instance] bodyBindings

private theorem copyArguments (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 3 0x10ba6c live 0x10ba79 live := by
  apply RegisterEffect.Sequence.cons (target := 0x10ba71) (after := live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10ba76) (after := live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Follow the indirect memcpy, including its alignment-dependent instruction count. -/
theorem copyRows {h e ret state initial f g n m j s t d live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (toT : Advances (returnBoundary initial) j initial t)
    (pre : CalleePre s (returnBoundary initial) 0x10b720 32 65 136)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 136).Contains a → outerFrame w e a)
    (digits : DigitsState s t d) (out : t.regValue .rbx = s.regValue .rdi)
    (base : BodyAt w key v j 0x10ba6c live) :
    ∃ u count, Advances (returnBoundary initial) count t u ∧
      BodyAt w key v (j+count) 0x10ba7f (fun _ => False) ∧
      P256.Proofs.Projective.Multiply.Machine.Radix.State s u ∧ u.RIP = 0x10ba7f ∧
      u.regValue .rbx = s.regValue .rdi ∧
      Bytes u.external (s.regValue .rdi) 65
        (fun i => UInt8.ofBitVec (P256.Proofs.Projective.Multiply.ProjectiveRadix.digitByte d i)) := by
  apply copy_correct_with (after := fun count _ => BodyAt w key v (j+count) 0x10ba7f (fun _ => False)) pre digits out
  intro a three frame _ c one cp spC source destination count back
  have four := three.trans one
  have p3 := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 3 0x10ba6c live 0x10ba79 live) (copyArguments live)) base
  have checked : (IndirectCall.Site.mk 0x10ba79 0xf8a79 0x11c930).Checked table .p256 :=
    IndirectCall.p256_checked (by decide)
  have row := forWrapper (key := key) image (fun tbl => IndirectCall.Registered tbl 0x10ba79 0xf8a79) checked.1
  have word : IndirectCall.MeasuredWord (operation w).2.image (IndirectCall.slot 0x10ba79 0xf8a79) 0x11c930 := by
    rw [image]
    exact checked.2.1
  have push : pushAddr a = stackPtr s - 128 := by rw [pushAddr,frame.rsp,BitVec.sub_sub]; rfl
  have rawWrite := writable_of_grow (stack_sub_writable8 pre.stack
    (fun addr hit page => pre.avoids _ (by simp) addr hit (.inr page)) (offset := 128) (by decide) (by decide)) frame.agrees.grow
  have p4 : BodyAt w key v (j+4) 0x11c930 live := by
    apply p3.advance src
    intro r q k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans three))
    obtain ⟨_,_,_,_,cursor⟩ := here.cursor src
    obtain ⟨u,z,l,owned,ready,ip,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
      (cursor.fullCPU.rip.symm.trans (p3.rip here)) word (p3.paired.2 here)
      (push ▸ ⟨rawWrite.low,rawWrite.mem,rawWrite.tables⟩)
      (fun addr hit => inside _ (.inr (ScalarFrame.stack_contains pre (offset := 128) (by decide) (by decide) (push ▸ hit)))) i
    exact ⟨u,z,l,owned,ready,ip⟩
  have srcInside (i : Nat) (hi : i < 65) :
      (Stack.region s 136).Contains (c.regValue .rsi + BitVec.ofNat 64 i).toNat := by
    rw [source]
    exact ScalarFrame.stack_contains pre (offset := 112) (len := 65) (by decide) (by decide) ⟨i,hi,rfl⟩
  have stack (addr : Nat) (hit : (Stack.region c 8).Contains addr) : outerFrame w e addr := by
    apply inside _ ∘ Or.inr
    have sp : (stackPtr c).toNat = (stackPtr s).toNat - 128 := by
      rw [spC]; exact stack_sub_toNat pre.stack (by decide : 128 ≤ 136)
    change (stackPtr c).toNat - 8 ≤ addr ∧ addr < (Stack.region c 8).start + (Stack.region c 8).size at hit
    rw [stack_region_end,sp] at hit
    change (stackPtr s).toNat - 136 ≤ addr ∧ addr < (Stack.region s 136).start + (Stack.region s 136).size
    rw [stack_region_end]
    constructor <;> omega
  obtain ⟨z,ran,result,paired,copied,agrees⟩ := memcpyWithin image key v rc ep call machine valid fp src p4 (toT.trans four)
    cp count (by decide) (fun i hi => by
      have hit := srcInside i hi
      have limit := (stack_bounds pre.stack).2
      have upper := hit.2
      rw [stack_region_end] at upper
      exact ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp) (c.regValue .rsi + BitVec.ofNat 64 i) (by omega) (inside _ (.inr hit)))
    (fun i hi => by rw [destination]; exact inside _ (.inl (memoryRegion_contains_add pre.outputBounded
      (Nat.le_refl _) (Nat.le_refl _) hi))) stack
  rw [back] at paired
  exact ⟨_,z,ran,by simpa only [← Nat.add_assoc] using nestedEntry paired,result,copied,agrees⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.RadixWalk
