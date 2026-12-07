import P256.Proofs.Ecdh.Initial.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Coordinates
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.InitialCopy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open Ecdh.Initial ScalarFrame
attribute [local instance] bodyBindings

private theorem copySetup (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 3 0x10013a live 0x10014a live := by
  apply RegisterEffect.Sequence.cons (target := 0x100142) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100147) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10014a) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

/-- Place the selected projective value into the first entry of the eight-point table. -/
theorem ecdh_first_table_point {h e ret outer initial args f g n m tick s t point live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x10013a live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (state : Selected s t point) :
    ∃ u, Advances (returnBoundary initial) 15 t u ∧ Ecdh.Initial s u point ∧ EcdhAt v (tick+15) 0x10014d live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨u,run,result⟩ := copy_correct_exact pre state
  obtain ⟨a,three,frame,effect,_⟩ := registers_counted (offset := 0x13a) (bytes := copySetupBytes) (effect := copySetupEffect)
    state.toFrameState (copy_setup_checked (returnBoundary initial) pre.outerBoundary _ (_root_.Crypto.BlockRow.ignore copySetupRows).checked)
    (by decide) (by decide +kernel) state.rip (by simp [copySetupEffect,Effect.components,Component.Covers])
    (by simp [copySetupEffect,Effect.components]) (by simp [copySetupEffect,Effect.components])
    (by simp [copySetupEffect,Effect.components]) (by simp [copySetupEffect,Effect.components])
  have src : a.regValue .rsi = stackPtr s-272 := effect.writes.2.2.trans (state.r15.trans (frame_address s 1784 (by decide)))
  have dst : a.regValue .rdi = stackPtr s-1040 := effect.writes.1.trans (scalar_stack_address state.rsp (by decide) (by decide))
  have reads : MemReadable a (a.regValue .rsi) 96 := by
    rw [src]
    exact readable_of_grow (stack_sub_readable pre.stack (offset := 272) (by decide) (by decide)) frame.allocated
  have apart : (a.regValue .rsi).toNat+96 ≤ (a.regValue .rdi).toNat ∨ (a.regValue .rdi).toNat+96 ≤ (a.regValue .rsi).toNat := by
    rw [src,dst]
    have bounds := stack_bounds pre.stack
    change (stackPtr s-272#64).toNat+96 ≤ (stackPtr s-1040#64).toNat ∨ (stackPtr s-1040#64).toNat+96 ≤ (stackPtr s-272#64).toNat
    rw [stack_sub_toNat pre.stack (by decide : 272≤3464),stack_sub_toNat pre.stack (by decide : 1040≤3464)]
    right; omega
  have address : a.regValue .rsi = stackPtr initial-784 := by rw [src,start,BitVec.sub_sub]; rfl
  have cover := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 96) (offset := 784) address (by decide) (by decide)
  have atA := (copySetup live).run key v rc ep call machine valid fp cursor base
  refine ⟨u,run,result,ecdh_projective_copy v rc ep call machine valid fp cursor (off := 0x14a) (destination := 1040)
    (by decide) atA (path.trans three) pre start frame effect.rip dst (by decide) (by decide) effect.writes.2.1 reads apart ?_⟩
  intro j hj
  have h := cover ⟨j,hj⟩
  simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h

/-- From the inner CALL through projective conversion and the first table entry. -/
theorem ecdh_dh_initial {h e ret outer initial args f g n m tick s point live}
    (provider : EcdhFieldSelectRows) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before outer) (call : CryptoCall .p256 e ret) (machine : MachineReady initial)
    (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x100000 live) (path : Advances (returnBoundary initial) tick initial s)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (arg : s.regValue .rdx = stackPtr initial-336) (peer : Sec1.AffineAt s (s.regValue .rdx) point)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    ∃ k u, Advances (returnBoundary initial) k s u ∧ Ecdh.Initial s u point ∧ EcdhAt v (tick+k) 0x10014d (fun _ => False) := by
  obtain ⟨a,head,fa,atA⟩ := ecdh_dh_initial_copy v rc ep call machine valid fp cursor base path pre start arg peer grow
  obtain ⟨n,b,mid,fb,atB⟩ := ecdh_select_coordinates provider v rc ep call machine valid fp cursor atA (path.trans head)
    path (by omega) pre start fa
  obtain ⟨u,tail,initialPoint,atU⟩ := ecdh_first_table_point v rc ep call machine valid fp cursor atB
    ((path.trans head).trans mid) pre start fb
  exact ⟨58+n+15,u,(head.trans mid).trans tail,initialPoint,by simpa only [Nat.add_assoc] using atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
