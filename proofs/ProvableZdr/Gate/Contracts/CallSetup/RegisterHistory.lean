import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge X86

/-- Replay a register-preserving instruction trace from a singleton parent.
The frame on each recorded parent step retains the singleton task tables, and
every interleaved non-run decision has the kernel's same-CPU projection. -/
theorem solo_register_history (reg : Syntax.Reg) (atPC : BitVec 64 → Prop)
    (code : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → atPC s.RIP →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ u.regValue reg = s.regValue reg)
    {s rest t} (path : DispatcherPath s rest t) (solo : Solo pid1 s)
    (machines : ∀ e ∈ rest, ∃ h, Control.MachineControl h e.before)
    (allowed : ∀ pc ∈ rest.filterMap parentInstruction, atPC pc) : t.regValue reg = s.regValue reg := by
  induction path with
  | nil => rfl
  | @cons s d u es tail t step _ rest ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have here : e ∈ e :: tail := List.mem_cons_self
    have later := fun f (mem : f ∈ tail) => machines f (List.mem_cons_of_mem _ mem)
    have valid : ∀ pc ∈ tail.filterMap parentInstruction, atPC pc := by
      intro pc mem
      exact allowed pc (by rw [List.filterMap_cons]; cases parentInstruction e <;> simp_all)
    by_cases executed : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := executed
      obtain ⟨task,found,phase⟩ := solo.user
      have sel : Control.selected s := ⟨solo.current,by simp [found,phase,Task.Phase.isUser]⟩
      have recorded : parentInstruction e = some s.RIP := by simp [e,parentInstruction,sel.1,sel.2]
      obtain ⟨h,m⟩ := machines e here
      obtain ⟨tables,kept⟩ := code m sel (allowed _ (List.mem_filterMap.mpr ⟨e,here,recorded⟩)) step
      exact (ih (solo.of_tables tables) later valid).trans kept
    · obtain view | bad := solo.interleaving (fun _ _ => False) (fun i h => (executed ⟨i,h⟩).elim) step
      · exact (ih (view.solo solo) later valid).trans ((congrArg (fun k : KernelState => k.regValue reg) view.cpu).trans rfl)
      · contradiction

end ProvableZdr.Gate.Proof.CallSetup
