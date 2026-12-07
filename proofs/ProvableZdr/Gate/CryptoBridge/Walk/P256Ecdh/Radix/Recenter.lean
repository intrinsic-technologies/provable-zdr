import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixDigits.Block
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.Projective.Multiply.Machine.Radix.Recenter.Finish

namespace ProvableZdr.Gate.CryptoBridge.P256Body.RadixWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Radix
open EcdhRegisters
open Sec1.Coordinate (At)
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
variable {h e ret state initial f g n m first s}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
  (entry : Advances (returnBoundary initial) first initial s)
  (pre : CalleePre s (returnBoundary initial) 0x10b720 32 65 136)
  (mem : Memory (w := w) v s RadixDigits.layout)

include rc ep call machine valid fp src entry pre mem in
private theorem iteration {j t d k} (bound : k < 32) (past : first ≤ j)
    (path : Advances (returnBoundary initial) j initial t) (loop : Recenter.LoopState s t d k)
    (base : P256At image v j 0x10ba30 (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) 18 t u ∧ Recenter.LoopState s u d (k+1) ∧
      AgreesExcept (P256.Proofs.Projective.Multiply.Machine.Radix.digitComponents s) t u ∧
      P256At image v (j+18) (if k+1 < 32 then 0x10ba30 else 0x10ba6c) (fun _ => False) := by
  let key := p256Key image
  have atStart : At image v (s := s) j (RadixDigits.point k 0x10ba30) :=
    ⟨base,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      exact RadixDigits.factsOf loop.rsp loop.counter⟩
  have body := (RadixDigits.digitBlock k bound).run image v rc ep call machine valid fp src entry mem past atStart
  have p16 : P256At image v (j+16) 0x10ba66 (fun _ => False) := body.atPC.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  have p17 : P256At image v (j+17) 0x10ba6a GuardOp.live := p16.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  obtain ⟨u,run,next,ag⟩ := Recenter.loop_iteration_exact pre loop bound
  refine ⟨u,run,next,ag,nestedEntry (p17.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 2 (-60))
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨u,path.trans run,next.rip⟩)⟩

include rc ep call machine valid fp src entry pre mem in
theorem recenterRows {j t d} (past : first ≤ j) (path : Advances (returnBoundary initial) j initial t)
    (start : NibbleState s t d) (base : P256At image v j 0x10ba30 (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) 576 t u ∧ DigitsState s u d ∧
      AgreesExcept (P256.Proofs.Projective.Multiply.Machine.Radix.digitComponents s) t u ∧
      P256At image v (j+576) 0x10ba6c (fun _ => False) := by
  have partials : ∀ k, k ≤ 32 → ∃ u, Advances (returnBoundary initial) (18*k) t u ∧
      Recenter.LoopState s u d k ∧ AgreesExcept (P256.Proofs.Projective.Multiply.Machine.Radix.digitComponents s) t u ∧
      P256At image v (j+18*k) (if k<32 then 0x10ba30 else 0x10ba6c) (fun _ => False) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨t,.refl _,Recenter.loop_initial start,.refl _ _,base⟩
    | succ k ih =>
      intro limit
      have less : k < 32 := by omega
      obtain ⟨a,run,loop,ag,atA⟩ := ih (by omega)
      rw [ite_eq_left less] at atA
      obtain ⟨u,more,next,frame,rows⟩ := iteration image v rc ep call machine valid fp src entry pre mem less
        (by omega) (path.trans run) loop atA
      refine ⟨u,by simpa only [Nat.mul_succ] using run.trans more,next,(ag.trans frame).mono (by simp),?_⟩
      simpa only [Nat.mul_succ,Nat.add_assoc] using rows
  obtain ⟨u,run,loop,ag,after⟩ := partials 32 (by decide)
  exact ⟨u,run,Recenter.loop_final loop,ag,after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.RadixWalk
