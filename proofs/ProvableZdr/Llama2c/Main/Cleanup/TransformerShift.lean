import ProvableZdr.Llama2c.Main.Cleanup.TransformerRetime
import ProvableZdr.Llama2c.Main.Cleanup.TransformerPrefix

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Llama2c.RunState Mallocng

/-- Recover a store before the spill and CALL with exactly the expiries that
    occurred during the physical block. The pushes then give the actual VM store. -/
theorem pullExpiries {F : KernelData → KernelData}
    (files : ∀ m, (F m).openFiles=m.openFiles)
    (commute : ∀ m f st dl tm, F (expiredKernel m f st dl tm)=expiredKernel (F m) f st dl tm)
    {m z} (timers : TimersExpired (F m) z) :
    ∃ k, TimersExpired m k ∧ F k=z := by
  generalize eqn : F m=a at timers
  induction timers generalizing m with
  | refl => exact ⟨m,.refl _,eqn⟩
  | @expire a b file opened st dl tm found kind armed _ ih =>
    obtain ⟨k,history,actual⟩ := ih (m:=expiredKernel m file st dl tm) (by rw [commute,eqn])
    exact ⟨k,.expire tm (by rw [←files m,eqn]; exact found) kind armed history,actual⟩

private theorem savedExpiry (i v m f st dl tm) :
    Free.saved i v (expiredKernel m f st dl tm)=expiredKernel (Free.saved i v m) f st dl tm := by
  unfold Free.saved
  split
  · exact memStore_expiredKernel ..
  · rfl

theorem pulledCall {k : Free.Owner} {i v m z} (timers : TimersExpired (k.pushed i v m) z) :
    ∃ a, TimersExpired m a ∧ k.pushed i v a=z := by
  apply pullExpiries (F:=k.pushed i v) _ _ timers
  · intro a; obtain ⟨b,h⟩ := (Free.pushedFrame k i v a).eq
    rw [h]
  · intro a f st dl tm
    unfold Free.Owner.pushed
    rw [savedExpiry,memStore_expiredKernel]

theorem retimedLoad {m z} (timers : TimersExpired m z) (addr : BitVec 64) (n : Nat) :
    memLoad z addr n=memLoad m addr n := by
  induction timers with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih.trans (memLoad_expiredKernel ..)

theorem BeforeOrdinal.retime {outer i v m z} (old : BeforeOrdinal outer i v m) (timers : TimersExpired m z) :
    BeforeOrdinal outer i v z := by
  unfold BeforeOrdinal at *
  by_cases h : i=0
  · rw [ite_eq_left h] at old ⊢
    exact ⟨old.1,(retimedLoad timers ..).trans old.2⟩
  · rw [ite_eq_right h] at old ⊢
    obtain ⟨f,object_,df⟩ := old
    exact ⟨{ f with pc := (retimedLoad timers ..).trans f.pc, bx := (retimedLoad timers ..).trans f.bx },object_,df⟩

theorem OrdinalAt.retime {l s base keep pages fd outer fields initial i v m z H}
    (old : OrdinalAt l s base keep pages fd outer fields initial i v m H)
    (timers : TimersExpired m z) : OrdinalAt l s base keep pages fd outer fields initial i v z H :=
  ⟨old.retained.retime timers,old.bank.retime timers,old.balance⟩

theorem retimedArgs {k i v m w z} (args : Free.Args k i v m w) (timers : TimersExpired m z) :
    Free.Args k i v z w := by
  have live : TimersExpired (Free.saved i v m) (Free.saved i v z) := by
    apply timers.mapKernel (Free.saved i v)
    · intro a
      unfold Free.saved
      split
      · obtain ⟨b,eqn⟩ := (KeptBytes.store a (word v 4-8) (word v 3)).eq; rw [eqn]
      · rfl
    · intro a f st dl tm; exact ⟨tm,savedExpiry ..⟩
  exact {args with ptr:=args.ptr.trans (retimedLoad live ..).symm}

theorem retimedEntry {args s t m f} (enter : Thread.enterFn Img.image f args m s=some t) (z : KernelData) :
    Thread.enterFn Img.image f args z s=some (t.withStore z) := by
  obtain ⟨fn,body,found,block,rfl⟩ := Thread.enterFn_eq_some enter
  simp only [Thread.enterFn,found]
  exact Thread.enter_of_blocks found block ..

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
