import ProvableZdr.Gate.CryptoBridge.Walk.InverseTail
import ProvableZdr.Gate.CryptoBridge.Walk.InverseParameters
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointInverse
import P256.Proofs.Field.Inverse.Setup.CoreResult

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Operations P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Inverse Standards.SECG.ECC
open P256.Proofs.Projective.Algebra (modulus_pos inverse_zero)
attribute [local instance] bodyBindings

/-- The inverse wrapper passes two measured constants and the caller's input
to SafeGcd. On zero the caller only uses the flag. -/
abbrev CoreRows : Prop :=
  ∀ z : Nat, NestedRows 0x111b70 40 704 (fun c => [registerRegion c .rsi 32,registerRegion c .rdx 32,registerRegion c .r8 32])
    (fun c b => SafeGcdPre c b ∧ (returnBoundary c).rip = 0x11411e ∧ MontgomeryAt c (c.regValue .rsi) z)
    (fun c u => (z ≠ 0 → MontgomeryAt u (c.regValue .rdi) (Curve.inverse domain.p z)) ∧
      u.external[c.regValue .rdi+32]? = some (if z = 0 then 0 else 1))

private theorem inverseFlag (z : Nat) :
    (if z = 0 then (0 : UInt8) else 1) = (if decide (z ≠ 0) then 1 else 0) := by
  by_cases h : z = 0 <;> simp [h]

private theorem inverseBytes (z : Nat) :
    (if decide (z ≠ 0) then Curve.inverse domain.p z * 2^256 % domain.p else 0) =
      Curve.inverse domain.p z * 2^256 % domain.p := by
  by_cases h : z = 0
  · subst z
    rw [inverse_zero,Nat.zero_mul,Nat.zero_mod]
    rfl
  · rw [ite_eq_left (decide_eq_true h)]

private theorem normalizeTail {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first count s t z}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (ran : Advances (returnBoundary initial) count s t)
    (pre : Pre s (returnBoundary initial)) (frame : FrameState s t)
    (stack : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 40).Contains a → p256Owned w e a)
    (ip : t.RIP = 0x11411e) (value : z ≠ 0 → MontgomeryAt t (stackPtr s-168) (Curve.inverse domain.p z))
    (flag : t.external[stackPtr s-136]? = some (if z = 0 then 0 else 1))
    (pair : P256At image v (first+count) 0x11411e (fun _ => False)) :
    ∃ size u, Advances (returnBoundary initial) size s u ∧ CalleeResult s u (returnBoundary initial) 40 880 ∧
      P256.Proofs.PublicPoint.Normalize.InverseOutput z u (s.regValue .rdi) ∧
      P256At image v (first+size) (returnBoundary s).rip (fun _ => False) := by
  let take := decide (z ≠ 0)
  have candidate (on : take = true) := (value (of_decide_eq_true on)).2
  have choice := flag.trans (congrArg some (inverseFlag z))
  obtain ⟨size,u,steps,res,bytes,finished,paired⟩ := selectedRows image v rc ep call machine valid fp src entered
    ran pre frame stack output ip (select := take) choice pair candidate
  change P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At u (s.regValue .rdi)
    (if decide (z ≠ 0) then Curve.inverse domain.p z * 2^256 % domain.p else 0) at bytes
  rw [inverseBytes] at bytes
  exact ⟨size,u,steps,res,⟨⟨P256.Proofs.Projective.Algebra.inverse_lt z,bytes⟩,
    finished.trans (congrArg some (inverseFlag z).symm)⟩,paired⟩

theorem fieldInverseOfCore (core : CoreRows) : PublicInverseRows := by
  intro z w image args h e ret state initial f g n m tick s v
  dsimp only
  intro rc ep call machine valid fp src entered base hp reads inside
  obtain ⟨pre,input⟩ := hp
  have stack := fun a (hit : (Stack.region s 880).Contains a) => inside a (.inr hit)
  have output := fun a (hit : (registerRegion s .rdi 40).Contains a) => inside a (.inl hit)
  obtain ⟨c,steps,cp,sp,bx,si,di,dx,r8,word,agrees,saved⟩ := inverse_safeGcd_arguments pre
  have atCore := inverseParameters image v rc ep call machine valid fp src entered pre stack base
  have source : MontgomeryAt c (c.regValue .rsi) z := ⟨input.1,by rw [si]; exact safeGcd_call_input pre agrees input.2⟩
  obtain ⟨count,t,run,result,post,pair⟩ := core z w image args v rc ep call machine valid fp src (entered.trans steps)
    atCore ⟨cp,word,source⟩ (by
      intro region member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · simpa only [registerRegion,si] using reads (registerRegion s .rsi 32) (by simp)
      · exact ownedRegisterCovers w v rc ep call fp src cp.modulusRegion.bounded (fun a hit =>
          stack a (nestedRegisterRegion pre.stack (offset := 128) dx (by decide) (by decide) hit))
      · exact ownedRegisterCovers w v rc ep call fp src cp.adjusterRegion.bounded (fun a hit =>
          stack a (nestedRegisterRegion pre.stack (offset := 96) r8 (by decide) (by decide) hit))) (by
      intro a hit
      rcases hit with out | region
      · exact stack a (nestedRegisterRegion pre.stack (offset := 168) di (by decide) (by decide) out)
      · exact stack a (nestedSubframe pre.stack (depth := 176) sp (by decide) region))
  have st := safeGcd_call_state pre cp agrees bx saved
  obtain ⟨frame,ip⟩ := safeGcd_result_state pre st sp di word result
  rw [word] at pair
  have address : stackPtr s - 168 + 32 = stackPtr s - 136 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  obtain ⟨value,flag⟩ := post
  rw [di] at value flag
  rw [address] at flag
  exact normalizeTail image v rc ep call machine valid fp src entered (steps.trans run) pre frame stack output
    ip value flag (by simpa only [Nat.add_assoc] using pair)

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
