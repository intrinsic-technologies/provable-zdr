import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

variable (tsc : BitVec 64) (pf : Bool)

private theorem ctlView_finishDecoded (p : Bool) (s : KernelState) :
    ctlView (finishDecoded p s) = ctlView s := by
  cases p <;> rfl

private theorem completeDecoded_keepsCtl (p : Bool)
    (a : PartialSpecM X86.Exception KernelState Unit) (s t : KernelState)
    (r : Except (Error X86.Exception) Unit)
    (ha : ∀ r' t', a.run s = some (r', t') → NotEnded r' → ctlView t' = ctlView s)
    (hrun : (completeDecoded p a).run s = some (r, t)) (hne : NotEnded r) :
    ctlView t = ctlView s := by
  cases h : a.run s with
  | none =>
    rw [completeDecoded_run_none p a h] at hrun
    cases hrun
  | some pr =>
    rcases pr with ⟨r', t'⟩
    cases r' with
    | ok _ =>
      have hc := ha _ t' h (notEnded_ok _)
      rw [completeDecoded_run_ok p a h] at hrun
      have ht : t = finishDecoded p t' := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]
      exact (ctlView_finishDecoded p t').trans hc
    | error e =>
      rw [completeDecoded_run_error p a h] at hrun
      have hr : r = .error e := (congrArg Prod.fst (Option.some.inj hrun)).symm
      have hc := ha _ t' h (hr ▸ hne)
      have ht : t = t' := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]
      exact hc

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
