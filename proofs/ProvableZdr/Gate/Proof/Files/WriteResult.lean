import ProvableZdr.Gate.Proof.Files.WriteActions

namespace ProvableZdr.Gate.Proof.Files.WriteActions
open LinuxUser LinuxUser.Syscalls

/-- Postcondition indexed by the actual syscall result. A bound for a short
write is needed only at the count the accepted packet returned. -/
def KernelReturns (pre : KernelData → Prop) (post : BitVec 64 → KernelData → Prop) (act : SysM Outcome) : Prop :=
  ∀ {ctx last out}, pre ctx.kernel → act.run ctx = .ok (out,last) →
    ∃ value, out = .returns value ∧ post value last.kernel

abbrev Returns (pre : FileProperty) (post : BitVec 64 → FileProperty) (act : SysM Outcome) :=
  KernelReturns (holdsAt pre) (fun value => holdsAt (post value)) act

namespace KernelReturns
variable {pre : KernelData → Prop} {post : BitVec 64 → KernelData → Prop}

theorem pureResult (value : BitVec 64) (keep : ∀ k, pre k → post value k) :
    KernelReturns pre post (pure (.returns value)) := by
  rintro ctx last out old ⟨⟩
  exact ⟨_,rfl,keep _ old⟩

theorem reject (err : Stop) : KernelReturns pre post (throw err) := by
  rintro _ _ _ _ ⟨⟩

theorem before {α} {act : SysM α} {tail : α → SysM Outcome}
    (step : KernelKeeps pre act) (rest : ∀ x, KernelReturns pre post (tail x)) :
    KernelReturns pre post (act >>= tail) := by
  intro ctx last out prior result
  rw [StateT.run_bind] at result
  cases ran : act.run ctx with
  | error err => rw [ran] at result; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [ran] at result
    exact rest v (step prior ran) result

theorem effect (e : LinuxUser.Syscalls.Effect) (valid : post e.value e.kernel) :
    KernelReturns pre post (Outcome.returns <$> applyEffect e) := by
  rintro _ _ _ _ ⟨⟩
  exact ⟨_,rfl,valid⟩

end KernelReturns

namespace Returns
variable {pre : FileProperty} {post : BitVec 64 → FileProperty}

end Returns
end ProvableZdr.Gate.Proof.Files.WriteActions
