import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerIteration

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

/-- Select all 65 bytes of the SEC1 representation. An affine point keeps its
uncompressed encoding, while infinity selects the zeroed buffer. -/
theorem serializerSelection {h e ret state initial f g n m first j s t bytes infinity live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (entry : SelectionEntry s t (returnBoundary initial) bytes infinity) (base : BodyAt w key v j 0x1111a0 live) :
    ∃ u, Advances (returnBoundary initial) 650 t u ∧ SelectionExit s u (returnBoundary initial) (selectionBytes infinity bytes) ∧
      BodyAt w key v (j+650) 0x1111ce (fun _ => False) := by
  have loop : ∀ i, i ≤ 65 → ∃ u, Advances (returnBoundary initial) (10*i) t u ∧
      Selection.LoopState s u (returnBoundary initial) (fun k => bytes[k]!) infinity i ∧
      BodyAt w key v (j+10*i) (if i < 65 then 0x1111a0 else 0x1111ce) (fun _ => False) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨t,rfl,selection_start entry,nestedEntry base⟩
    | succ i ih =>
      intro hi
      obtain ⟨u,prior,prev,paired⟩ := ih (by omega)
      have short : i < 65 := by omega
      rw [if_pos short] at paired
      obtain ⟨a,ten,step,endAt⟩ := serializerIteration image key v rc ep call machine valid fp src entered (by omega)
        (toT.trans prior) pre inside prev short paired
      exact ⟨a,by simpa only [Nat.mul_succ] using prior.trans ten,step,by
        simpa only [Nat.mul_succ,Nat.add_assoc] using nestedEntry endAt⟩
  obtain ⟨u,run,exit,paired⟩ := loop 65 (by decide)
  exact ⟨u,run,selection_end entry exit,paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
