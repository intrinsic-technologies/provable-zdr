import ProvableZdr.Llama2c.CallLegs.LinkedReentry

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM

theorem runningAt {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {x : State img} {tid : Tid} {t : Thread KernelData}
    (agree : Agrees G.lifting x) (run : Running x tid t) :
    t.cursor.store = x.machine.external ∧ ThreadAt G 0 t x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  have store := ((agree.tasks tid _ run.position).user found user).2.2.2.2.2
  have physical := agree.instrRel run.current run.position found user
  rw [Thread.withStore_eq_self store] at physical
  exact ⟨store, physical.boundary.congr (by rw [install_rip]; rfl)
    (fun r => (Reg.read_install r _ default).symm)⟩

/-- The current native scope agrees with the captured argument vector on every live register. -/
theorem physicalReg {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {x : State img} {tid : Tid} {t : Thread KernelData} (agree : Agrees G.lifting x)
    (run : Running x tid t) {i : Nat} (small : i < Reg.count) (live : (i,i) ∈ G.knows t) :
    ∃ hi : i < t.cursor.size, t.cursor.scope[i] = (argsOf (ThreadContext.capture x.machine))[i] := by
  obtain ⟨hi, value⟩ := (runningAt (G := G) agree run).2.at_knows i i live
  exact ⟨hi, value.trans ((Reg.ofContext_capture _ _).symm.trans ((argsOf_get _ i small).symm))⟩

/-- A register enabled by the lifted live map has its physical captured value. -/
theorem physicalGpr {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {x : State img} {tid : Tid} {t : Thread KernelData} (agree : Agrees G.lifting x)
    (run : Running x tid t) {i : Nat} (small : i < 16) (live : (i,i) ∈ G.knows t) :
    ∃ hi : i < t.cursor.size, t.cursor.scope[i] = ⟨64, (ThreadContext.capture x.machine).GPR[i]⟩ := by
  obtain ⟨hi, value⟩ := physicalReg (G := G) agree run (by unfold Reg.count; omega) live
  exact ⟨hi, value.trans (argsOf_gpr _ i small)⟩

end ProvableZdr.Llama2c.Composition.CallLegs
