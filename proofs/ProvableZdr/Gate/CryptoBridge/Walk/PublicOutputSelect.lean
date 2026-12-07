import ProvableZdr.Gate.CryptoBridge.Walk.PublicNormalizationCall
import P256.Proofs.PublicPoint.Normalize.Finish.Select

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.PublicPoint.Normalize
attribute [local instance] bodyBindings

private theorem selectFirstSetup : RegisterEffect.Sequence table 3 0x10eab9 (fun _ => False)
    0x10eac1 (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x10eabc) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10eabf) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10eac1) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

private theorem selectSecondSetup : RegisterEffect.Sequence table 4 0x10eac6 (fun _ => False)
    0x10eadc (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x10eace) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10ead6) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10eada) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10eadc) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

/-- Both field selections write directly to the outer result. The raw selected
coordinates and the paired return refer to the same state and instruction count. -/
theorem publicOutputSelect (select : PublicSelectRows) {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10eab9 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (prepared : Finish.Prepared s t (returnBoundary initial) point)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Finish.Selected s u (returnBoundary initial) point ∧
      P256At image v (tick+count) 0x10eae1 (fun _ => False) := by
  let atStep (j : Nat) (r : RamState) := P256At image v (tick+j) r.RIP (fun _ => False)
  obtain ⟨count,u,steps,result,mark⟩ := Finish.select_tracked (atStep := atStep) pre prepared
    (fun a _ ip => by
      change P256At image v (tick+3) a.RIP (fun _ => False)
      rw [ip]
      exact RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
        (forWrapper image (fun b => RegisterEffect.Sequence b 3 0x10eab9 (fun _ => False) 0x10eac1
          (fun _ => False)) selectFirstSetup) base)
    (fun elapsed b c _ arrived before _ after => by
      dsimp only [atStep] at arrived ⊢
      rw [before] at arrived
      rw [after,← Nat.add_assoc]
      exact RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
        (forWrapper image (fun body => RegisterEffect.Sequence body 4 0x10eac6 (fun _ => False) 0x10eadc
          (fun _ => False)) selectSecondSetup) arrived)
    (by
      intro lastSite elapsed a x y flag
      dsimp only
      intro run mark ip sp c push calleeSP word rsi rdx rdi cp left right choice
      dsimp only [atStep] at mark
      rw [ip] at mark
      cases lastSite with
      | false =>
        obtain ⟨k,u,steps,frame,value,paired⟩ := NormalizeFieldSite.run .selectX
          (control := fun rcx => rcx.setWidth 8 = if flag then 1 else 0)
          (select flag x y) image v rc ep call machine valid fp src outer (by omega) (path.trans run) mark
          pre sp push cp choice left right calleeSP word rsi rdx rdi inside
        refine ⟨k,u,steps,frame,value,?_⟩
        dsimp only [atStep]
        rw [frame.rip,word]
        simp only [Nat.add_assoc] at paired
        exact paired
      | true =>
        obtain ⟨k,u,steps,frame,value,paired⟩ := NormalizeFieldSite.run .selectY
          (control := fun rcx => rcx.setWidth 8 = if flag then 1 else 0)
          (select flag x y) image v rc ep call machine valid fp src outer (by omega) (path.trans run) mark
          pre sp push cp choice left right calleeSP word rsi rdx rdi inside
        refine ⟨k,u,steps,frame,value,?_⟩
        dsimp only [atStep]
        rw [frame.rip,word]
        simp only [Nat.add_assoc] at paired
        exact paired)
  dsimp only [atStep] at mark
  rw [result.rip] at mark
  exact ⟨count,u,steps,result,mark⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
