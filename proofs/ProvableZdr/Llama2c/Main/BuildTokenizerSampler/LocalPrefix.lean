import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData}

/-- A prefix still inside its initial basic block has the same function and
label, and its remaining operations inherit expiry commutation. -/
theorem localInsideBlock {u t : Thread KernelData} {n F}
    (path : StepsN img n u t) (fn : img.func u.fn=some F)
    (short : u.index+n<(F.counts u.label).length) (loc : ExpiryLocal img.code u.cursor.body) :
    t.fn=u.fn ∧ t.label=u.label ∧ t.index=u.index+n ∧ ExpiryLocal img.code t.cursor.body := by
  induction path with
  | zero => exact ⟨rfl,rfl,rfl,loc⟩
  | @succ j u mid t first rest ih =>
    have inside : u.index+1<(F.counts u.label).length := by omega
    rw [Thread.step_inside fn inside] at first
    split at first
    · rename_i c moved
      cases first
      have cursor := (loc.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1
      obtain ⟨sameFn,sameBlock,ix,last⟩ := ih fn (by change u.index+1+j<(F.counts u.label).length; omega) cursor
      exact ⟨sameFn,sameBlock,by change t.index=u.index+1+j at ix; omega,last⟩
    · cases first

/-- Commute a trigger past the executed prefix. The pending CALL's destination
is unrestricted since the final thread is only an endpoint of this proof. -/
theorem expiredPath {u t : Thread KernelData} {n} (path : StepsN img n u t)
    (locality : ∀ {j v}, StepsN img j u v → j<n → ExpiryLocal img.code v.cursor.body)
    (f : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    StepsN img n (u.withStore (expiredKernel u.cursor.store f st dl tm))
      (t.withStore (expiredKernel t.cursor.store f st dl tm)) := by
  induction path with
  | zero => exact .zero _
  | @succ j u mid t first rest ih =>
    apply StepsN.succ (stepExpiredOfLocal (locality (.zero _) (by omega)) first f st dl tm)
    exact ih (fun pre within => locality (.succ first pre) (by omega))

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
