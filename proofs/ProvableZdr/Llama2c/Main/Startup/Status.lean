import LinuxUserProofs.VM.PendingCall

namespace ProvableZdr.Llama2c.Main.Startup.Status

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The physical instruction step, with the x87 status register carried between its
    actual processor states, including the exception summary and TOP. -/
def machine : InstrMachine KernelData where
  Ready := engineMachine.Ready
  Step code s Q := engineMachine.Step code s fun u =>
    u.FP87_Status = s.FP87_Status ∧ Q u
  mono h next := engineMachine.mono h fun _ result => ⟨result.1, next _ result.2⟩

/-- Upgrade an instruction's original engine certificate using its checked write footprint. -/
theorem ofEffect {code blockCode p ib L pre e}
    (run : engineMachine.RunsEffect code blockCode p ib L pre e)
    (kept : ∀ s, Component.fsw ∉ (e s).components ∧ Component.fcc ∉ (e s).components) :
    machine.RunsEffect code blockCode p ib L pre e := by
  intro t rip ready image bytes block real operands writes
  exact engineMachine.mono (run t rip ready image bytes block real operands writes)
    fun u h => ⟨h.2.2.1.agrees.fswAll (kept t).1 (kept t).2, h⟩

theorem ofFacts {code blockCode p ib L pre e R F cs}
    (facts : InstrFacts (σ := KernelData) p pre e R F cs) (clear : Component.fsw ∉ cs ∧ Component.fcc ∉ cs)
    (run : engineMachine.RunsEffect code blockCode p ib L pre e) :
    machine.RunsEffect code blockCode p ib L pre e :=
  ofEffect run fun s =>
    ⟨fun h => clear.1 ((facts.components s .fsw rfl).mp h),
     fun h => clear.2 ((facts.components s .fcc rfl).mp h)⟩

theorem ofBranch {code blockCode p ib L pre e}
    (run : engineMachine.RunsEffect code blockCode p ib L pre e)
    (writes : ∀ s, (e s).writes = []) (flags : ∀ s, (e s).flags = none) :
    machine.RunsEffect code blockCode p ib L pre e :=
  ofEffect run fun s => by rw [components_of_branch (writes s) (flags s)]; decide

end ProvableZdr.Llama2c.Main.Startup.Status
