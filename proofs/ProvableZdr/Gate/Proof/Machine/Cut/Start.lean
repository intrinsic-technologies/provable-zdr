import ProvableZdr.Gate.Proof.Machine.Cut.IdleCarry
import ProvableZdr.Gate.Contracts.BootEntry
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Proof.Machine.Pid1Phase

/-! `PcCut` where an idle interval starts: at boot, or right after PID 1's last instruction. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

theorem reached_nil {t : KernelState} (r : Reached installed [] t) :
    ∃ b, BootOk installed gateElf b ∧ sBoot installed gateElf b = some t := by
  generalize hg : ([] : List Edge) = g at r
  cases r with
  | boot ok loaded => exact ⟨_, ok, loaded⟩
  | snoc _ _ => simp at hg

theorem reached_snoc {g : List Edge} {x : Edge} {t : KernelState} (r : Reached installed (g ++ [x]) t) :
    Engine.step P x.before x.decision = .next x.after x.events ∧ x.after = t := by
  generalize hg : g ++ [x] = g2 at r
  cases r with
  | boot _ _ => simp at hg
  | snoc _ step =>
    obtain ⟨_, he⟩ := List.append_inj' hg rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact ⟨step, rfl⟩

theorem selected_user {t : KernelState} (sel : Control.selected t) :
    ∃ task, t.external.task? pid1 = some task ∧ task.phase = .user := by
  obtain ⟨_, any⟩ := sel
  cases found : t.external.task? pid1 with
  | none => simp [found] at any
  | some task =>
    refine ⟨task, rfl, ?_⟩
    simp only [found, Option.any_some] at any
    cases ph : task.phase <;> simp_all [Task.Phase.isUser]

theorem selected_capture {t : KernelState} {ctx} (sel : Control.selected t)
    (shown : Control.scrubContext t = some ctx) : ctx = Machine.ThreadContext.capture t := by
  obtain ⟨task, found, user⟩ := selected_user sel
  simpa [Control.scrubContext, found, user, sel.1, bind, Option.bind, guard, pure] using shown.symm

theorem pcCut_of_selected {g t w} (inv : Invariant installed g t w) (sel : Control.selected t)
    (notWrite : g = [] → t.RIP.toNat ∉ ReleasePC.frameWrites) :
    PcCut g w t (Machine.ThreadContext.capture t) := by
  obtain ⟨task, found, user⟩ := selected_user sel
  refine pcCut_of_cuts inv.endpoint.memory ?_ sel.1 found user
  intro pc
  by_cases nil : g = []
  · exact absurd pc (notWrite nil)
  · exact (inv.endpoint.refined.wire nil).prepared ⟨sel.1, sel.2⟩ pc

/-- The cut in context form at the start of an idle interval, from the PID-1 run census. -/
theorem pcCut_start_of (census : Pid1Phase.Pid1RunCensus) {g t w ctx} (inv : Invariant installed g t w)
    (shown : Control.scrubContext t = some ctx)
    (start : g = [] ∨ ∃ g' x, g = g' ++ [x] ∧ x.after = t ∧ parentInstruction x ≠ none)
    (prior : ∀ g' x, g = g' ++ [x] → ∃ w0, Invariant installed g' x.before w0 ∧ MachineInv x.before) :
    PcCut g w t ctx := by
  rcases start with rfl | ⟨g', x, rfl, after, pi⟩
  · obtain ⟨b, ok, loaded⟩ := reached_nil inv.reached
    have rip := (GateContract.bootEntry ok loaded).1
    obtain ⟨_, task, found, phase⟩ := boot_pid1_process loaded
    have cur : t.external.current = some pid1 := by
      by_cases c : t.external.current = some pid1
      · exact c
      simp [Control.scrubContext, found, phase, c, guard, bind, Option.bind, failure] at shown
    have sel : Control.selected t := ⟨cur, by simp [found, phase, Task.Phase.isUser]⟩
    rw [selected_capture sel shown]
    exact pcCut_of_selected inv sel (fun _ => by rw [rip]; decide)
  · obtain ⟨w0, invb, mib⟩ := prior g' x rfl
    obtain ⟨step, _⟩ := reached_snoc inv.reached
    subst after
    rcases x with ⟨s, d, u, es⟩
    cases d with
    | run i =>
      have sel : Control.selected s := by
        simp only [parentInstruction] at pi
        split at pi
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hc.1, hc.2⟩
        · exact absurd rfl pi
      cases census invb mib sel step with
      | ordinary row _ =>
        have selU : Control.selected u := ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩
        rw [selected_capture selU shown]
        exact pcCut_of_selected inv selU (fun h => by simp at h)
      | syscall task entry found phase _ =>
        simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
    | _ => simp [parentInstruction] at pi

end ProvableZdr.Gate.Proof.Cut
