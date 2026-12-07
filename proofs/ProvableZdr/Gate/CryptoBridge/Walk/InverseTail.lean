import ProvableZdr.Gate.CryptoBridge.Walk.InverseStackBlocks
import ProvableZdr.Gate.CryptoBridge.Walk.InverseChoice
import ProvableZdr.Gate.CryptoBridge.Walk.InverseLimbCall
import ProvableZdr.Gate.CryptoBridge.Walk.InverseOutput
import P256.Proofs.Field.Inverse.Tail

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Inverse
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret _state initial f g n m first s tick t}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before _state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (ran : Advances (returnBoundary initial) tick s t)
    (pre : Pre s (returnBoundary initial)) (state : FrameState s t)
    (stack : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 40).Contains a → p256Owned w e a)
    (rip : t.RIP = 0x11411e) {select : Bool}
    (flag : t.external[stackPtr s - 136]? = some (if select then 1 else 0))
    (base : P256At image v (first+tick) 0x11411e (fun _ => False))
include image v rc ep call machine valid fp src entered ran pre state stack output rip flag base

private theorem valueRows {beta : Nat} (input : Nat256At t (stackPtr s - 168) beta) :
    ∃ count u, Advances (returnBoundary initial) count s u ∧ CalleeResult s u (returnBoundary initial) 40 880 ∧
      Nat256At u (s.regValue .rdi) (if select then beta else 0) ∧
      u.external[s.regValue .rdi + 32]? = some (if select then 1 else 0) ∧
      P256At image v (first+count) (returnBoundary s).rip (fun _ => False) := by
  have pc1 : P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset false) = 0x114196 := rfl
  have pc2 : P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset true) = 0x1141ff := rfl
  have ret1 : P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset false) + 5#64 = 0x11419b := rfl
  have ret2 : P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (selectCallOffset true) + 5#64 = 0x114204 := rfl
  obtain ⟨t1,run1,state1,rip1,candidate1,agrees1⟩ := FirstCopy.copy_stage_exact pre state rip input
  have flag1 : t1.external[stackPtr s - 136]? = some (if select then 1 else 0) := by
    have h := copy_byte (destination := 112) (offset := 32) (by decide) (by decide)
      (.inl (by decide)) agrees1
    have addr : stackPtr t + 32#64 = stackPtr s - 136 := state.stack_address 32
    rw [addr] at h
    exact h.trans flag
  obtain ⟨t2,run2,state2,rip2,di2,mem2⟩ := choice_prepare_flag (select := select) pre state1 rip1 flag1
  have candidate2 : Nat256At t2 (stackPtr s - 56) beta :=
    nat256At_copy candidate1 (fun i hi => congrArg (fun m : Ram => m[_]?) mem2)
  have to2 := (ran.trans run1).trans run2
  have at2 := stackBlock image v rc ep call machine valid fp src entered (by omega) (entered.trans ran) pre stack state
    candidateAndFlag base
  have at3 := choice image v rc ep call machine valid fp src entered (by omega) (entered.trans to2) pre stack state2 rip2
    (by simpa only [Nat.add_assoc] using at2)
  obtain ⟨t3,run3,state3,rip3,ax3,bytes3⟩ := choice_stage pre state2 rip2
  have ax3' : t3.regValue .rax = (if select then 1 else 0) := by
    change t3.regValue .rax = ((t2.regValue .rdi).setWidth 8).setWidth 64 at ax3
    rw [di2] at ax3
    cases select <;> exact ax3
  have candidate3 : Nat256At t3 (stackPtr s - 56) beta :=
    nat256At_copy candidate2 (bytes3 (by decide) (by decide))
  obtain ⟨t4,run4,state4,rip4,candidate4⟩ := first_prepare_selected_exact (select := select) pre state3 rip3 ax3' candidate3
  have to3 := to2.trans run3
  have to4 := to3.trans run4
  have at4 := stackBlock image v rc ep call machine valid fp src entered (by omega) (entered.trans to3) pre stack state3
    firstArguments (by simpa only [Nat.add_assoc] using at3)
  obtain ⟨n5,t5,run5,state5,rip5,bp5,candidate5,at5⟩ :=
    limbCall image v rc ep call machine valid fp src entered (by omega) (entered.trans to4) pre stack
      state4 (by decide) false rip4 candidate4 (by simpa only [Nat.add_assoc,pc1] using at4)
  obtain ⟨t6,run6,state6,rip6,candidate6,agrees6⟩ :=
    SecondCopy.copy_stage_exact pre state5 rip5 candidate5
  have bp6 : t6.regValue .rbp = (if select then 1 else 0) :=
    (agrees6.read (r := 5) (n := 64) (by simp [copyComponents])).trans bp5
  obtain ⟨t7,run7,state7,rip7,candidate7⟩ := second_prepare_selected_exact (select := select) pre state6 rip6 bp6 candidate6
  have to5 := to4.trans run5
  have to7 := (to5.trans run6).trans run7
  have at7 := stackBlock image v rc ep call machine valid fp src entered (by omega) (entered.trans to5) pre stack state5
    secondArguments (by simpa only [Nat.add_assoc,ret1] using at5)
  obtain ⟨n8,t8,run8,state8,rip8,bp8,candidate8,at8⟩ :=
    limbCall image v rc ep call machine valid fp src entered (by omega) (entered.trans to7) pre stack
      state7 (by decide) true rip7 candidate7 (by simpa only [Nat.add_assoc,pc2,Nat.reduceAdd] using at7)
  have candidate8' : Nat256At t8 (stackPtr s - 168) (if select then beta else 0) := by
    cases select <;> exact candidate8
  obtain ⟨u,run,result,bytes,flagOut,paired⟩ := outputRows image v rc ep call machine valid fp src entered (to7.trans run8)
    pre state8 stack output rip8 bp8 candidate8' (by simpa only [Nat.add_assoc,ret2] using at8)
  exact ⟨_,u,run,result,bytes,flagOut,paired⟩

theorem selectedRows {value : Nat} (candidate : select = true → Nat256At t (stackPtr s - 168) value) :
    ∃ count u, Advances (returnBoundary initial) count s u ∧ CalleeResult s u (returnBoundary initial) 40 880 ∧
      Nat256At u (s.regValue .rdi) (if select then value else 0) ∧
      u.external[s.regValue .rdi + 32]? = some (if select then 1 else 0) ∧
      P256At image v (first+count) (returnBoundary s).rip (fun _ => False) := by
  have raw := nat256At_readLimbs (s := t) (address := stackPtr s - 168)
    (fun i hi => state.allocated _ ((stack_sub_readable pre.stack (offset := 168) (len := 32)
      (by decide) (by decide)).mem i hi))
  obtain ⟨count,u,steps,result,bytes,flagOut,paired⟩ := valueRows image v rc ep call machine valid fp src entered ran
    pre state stack output rip flag base raw
  refine ⟨count,u,steps,result,?_,flagOut,paired⟩
  cases hs : select with
  | false => simpa only [hs, Bool.false_eq_true, ↓reduceIte] using bytes
  | true => simpa only [hs, ↓reduceIte, readLimbs_toNat (candidate hs)] using bytes

end
end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
