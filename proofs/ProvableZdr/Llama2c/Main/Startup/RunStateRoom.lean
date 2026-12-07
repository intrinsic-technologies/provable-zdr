import ProvableZdr.Llama2c.RunState.Constructor.Walk
import ProvableZdr.Mallocng.Budget.Release

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng ProvableZdr.Llama2c.RunState
open ProvableZdr.Llama2c.RunState.Constructor

/-- The suffix starts at the real block label, one through sixteen. -/
def runStateRemaining (label : Nat) : Nat :=
  ((Field.all.drop (label-1)).map (fun f => Budget.need f.bytes)).sum

private theorem remainingAt (f : ProvableZdr.Llama2c.RunState.Field) :
    runStateRemaining f.label=Budget.need f.bytes+runStateRemaining (f.label+1) := by
  cases f <;> rfl

private theorem roomAfterWrites {m m' H n ws} (room : DataRoom m H n) (writes : KeptBytes m m' ws) :
    DataRoom m' H n := by
  obtain ⟨back,rfl⟩ := writes.eq
  exact room

/-- Charge each actual returned calloc, including a null result after metadata
    growth. Retain the unused allowance for later main calls. -/
theorem runStateRoomAt {p : Caller} {k v m H g tail}
    (entry : DataRoom p.call.mem p.initial (runStateRemaining 1+tail)) (walk : Reached p k v m H g) :
    DataRoom m H (runStateRemaining k+tail) := by
  induction walk with
  | start => exact roomAfterWrites entry (StackWords.save_kept p.call (savedWords p.call) p.call.mem)
  | @returned v w m H g f old atSite args pre o rs H' trace post kept allocs access ih =>
    have before := roomAfterWrites ih (f.pushFrame v m)
    have size {u w : Regs} (a : f.Args u w) : payload w=some f.bytes := by
      unfold payload
      rw [a.count,a.size]
      cases f <;> rfl
    have charged := post.charge
    rw [size args] at charged
    rw [remainingAt f,Nat.add_assoc] at before
    exact Budget.residualRoom before post.frame.kernel.currentProcess post.dataBase charged.1

/-- At each of the sixteen nested entries, the full product fits before the
    allocation runs, independently of the eventual returned pointer. -/
theorem runStateSiteRoom {p : Caller} {tail : Nat}
    (entry : DataRoom p.call.mem p.initial (runStateRemaining 1+tail)) : SiteRoom p := by
  intro f v m H g walk
  have before := roomAfterWrites (runStateRoomAt entry walk) (f.pushFrame v m)
  apply Budget.prefixRoom before rfl rfl
  rw [remainingAt f]
  omega

end ProvableZdr.Llama2c.Main.Startup
