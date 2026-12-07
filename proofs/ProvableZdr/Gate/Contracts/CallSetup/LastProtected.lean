import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge

private theorem recorded_idle_view {s tail t} (path : DispatcherPath s tail t) (solo : Solo pid1 s)
    (quiet : ∀ e ∈ tail, parentInstruction e = none) : SameProcessView s t := by
  apply intervening path solo
  intro e mem i choice
  induction path with
  | nil => simp at mem
  | @cons a d b es rest t step _ restPath ih =>
    let first : Edge := ⟨a,d,b,es⟩
    have sel : Control.selected a := by
      obtain ⟨task,found,phase⟩ := solo.user
      exact ⟨solo.current,by simp [found,phase,Task.Phase.isUser]⟩
    have idle (j : StepInputs) (eq : d = .run j) : False := by
      have no := quiet first List.mem_cons_self
      simp [first,parentInstruction,eq,sel.1,sel.2] at no
    rcases List.mem_cons.mp mem with rfl | later
    · exact idle i choice
    · obtain view | bad := solo.interleaving (fun _ _ => False) (fun j eq _ => idle j eq) step
      · exact ih (view.solo solo) (fun f mf => quiet f (List.mem_cons_of_mem _ mf)) later
      · contradiction

/-- Recover the previous instruction on a protected path at any reached
position, with the exact suffix and the CPU and backing frame across its idle
decisions whenever the measured instruction preserves the kernel tables. -/
theorem ExceptionalIncoming.last_step {p : InstructionPath}
    {h s w} (safe : ¬ ExceptionalIncoming h p) (inv : Invariant installed h s w) (j : Fin p.steps) (seen : parentAt s (p.pc (j+1)))
    (away : p.pc (j+1) ≠ 0x400000) (outside : ¬ChildWindow (p.pc j).toNat) :
    ∃ pre e tail c i, h = pre ++ e :: tail ∧ Invariant installed pre e.before c ∧
      e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = p.pc j ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∀ f ∈ tail, idleAt f (p.pc (j+1))) ∧
      (KernelTables e.before e.after → SameProcessView e.after s) := by
  obtain ⟨pre,e,tail,c,rfl,src,step,pos,changed,quiet,_⟩ := last_arrival inv away seen
  have ok : p.arrival e j := Classical.byContradiction
    (fun bad => safe ⟨pre,e,tail,c,rfl,by simpa using src,j,pos,bad⟩)
  obtain ⟨record,_⟩ := ok.resolve_left changed
  obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source record
  rw [choice] at step
  refine ⟨pre,e,tail,c,i,rfl,src,choice,sel,ip,step,quiet,?_⟩
  intro tables
  exact recorded_idle_view (last_segment (e := e) inv.reached).2
    ((dispatcher_solo src.endpoint sel (ip ▸ outside)).of_tables tables) (fun f mem => (quiet f mem).1)

theorem NoExceptionalIncoming.last_step {p : InstructionPath} (safe : NoExceptionalIncoming p)
    {h s w} (inv : Invariant installed h s w) (j : Fin p.steps) (seen : parentAt s (p.pc (j+1)))
    (away : p.pc (j+1) ≠ 0x400000) (outside : ¬ChildWindow (p.pc j).toNat) :
    ∃ pre e tail c i, h = pre ++ e :: tail ∧ Invariant installed pre e.before c ∧
      e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = p.pc j ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∀ f ∈ tail, idleAt f (p.pc (j+1))) ∧
      (KernelTables e.before e.after → SameProcessView e.after s) :=
  ExceptionalIncoming.last_step (safe inv) inv j seen away outside

end ProvableZdr.Gate.Proof.CallSetup
