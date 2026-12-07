import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseBody
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseRetryTrace

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame LinuxUser.Syscalls

theorem quiet {k u} (q : Quiet k u) (old : Rows k.current k) : Rows u.current u :=
  q.current ▸ old.tables q.tasks

/-- A retry that exits restores the old owner only if its row still has no
exit work. An active row passes precisely that check. -/
private theorem restore {k m : KernelData} {out} (rows : Rows k.current m) :
    Rows (Resume.restoredSelection k m out) m := by
  intro q t hit
  have prior := rows q t hit
  cases ph : t.phase <;> simp only [ph, Allowed] at prior ⊢ <;> first
    | trivial
    | exact prior
    | (unfold Resume.restoredSelection; split
       · simp [prior, hit, Task.exitWork, ph]
       · exact prior)

private theorem recorded {id k owner out m wait e} (body : Body id owner k)
    (rec : Resume.Recorded wait e k out m)
    (dead : out = .exits → (m.task? id).any (·.exitWork.isNone) = false) :
    Rows owner m := by
  have finish {v} (h : Body id owner v)
      (self : ∀ t, v.task? id = some t → Allowed owner id t.phase) : Rows owner v := by
    intro q t hit
    by_cases same : id = q
    · subst q; exact self t hit
    · exact h.others q (Ne.symm same) t hit
  cases rec with
  | returns actor t value sel row =>
    obtain rfl := body.selected actor sel
    apply finish (body.set _)
    intro v hit
    rw [task?_setTask, ite_eq_left rfl] at hit
    cases hit
    unfold Resume.returnedTask
    split <;> trivial
  | blocked t entry reason current ph =>
    cases sel : k.current with
    | none => simp [KernelData.currentTask?, sel] at current
    | some actor =>
      obtain rfl := body.selected actor sel
      simp only [KernelData.currentTask?, sel, Option.bind_some] at current
      apply finish body
      intro v hit
      cases Option.some.inj (current.symm.trans hit)
      rw [ph]; trivial
  | exits =>
    apply finish body
    intro t hit
    have exit := dead rfl
    cases w : t.exitWork with
    | none => simp [hit, w] at exit
    | some w => exact allowed_of_exit w

private theorem traced {g m tid t e w} (trace : Retry.Trace g m tid t e w) (gate : GateWait w)
    (row : g.task? tid = some t) (old : Rows g.current g) (ready : Files.DeliveryReady g)
    (free : VM.NoKvm g) (sockets : OnlyVsockSockets g) : Rows m.current m := by
  cases trace with
  | inPlace eq _ _ _ =>
    have ops := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
      ProvableZdr.Gate.Proof.Resume.operationsReady) ready tid t e gate
    rcases ops.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases eq.symm.trans h
  | @selected op c mid out after final v events pick start ran batch rec dead released =>
    cases batch
    have seed := body_start (e := e) old row ready free sockets
    have initial : RetryWalk.State (Body tid g.current) c.kernel := start ▸ seed
    have acted := RetryWalk.chosen gate pick initial ran
    have rows := restore (k := g) (out := out) (recorded acted.1 rec dead)
    have protocols : OnlyVsockSockets v := by cases rec <;> exact acted.2.2.2
    let last := {v with current := Resume.restoredSelection g v out}
    have sockets' : OnlyVsockSockets last := protocols
    exact quiet (Resume.releaseMany (k := last) (.inl sockets') released) rows

theorem resume {s u : KernelState} {tid answers es} (mi : MachineInv s) (old : Batch.TaskPhases s)
    (edge : Engine.step P s (.resume tid answers) = .next u es) : Batch.TaskPhases u := by
  obtain ⟨t, e, w, g, m, row, phase, grow, trace, sweep⟩ := Retry.edge edge
  obtain ⟨_, facts⟩ := mi.procs
  have growth := grow.quiet
  have aux : Files.DeliveryReady g ∧ VM.NoKvm g ∧ OnlyVsockSockets g := by
    apply grow.induct_state ⟨Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
    intro v sid a n region _ held
    unfold StackGrowth.grow
    split <;> exact ⟨⟨held.1.root, held.1.init, held.1.actions⟩,
      ⟨held.2.1.files, held.2.1.vms⟩, held.2.2⟩
  have hit : g.task? tid = some t := by simpa only [KernelData.task?, growth.tasks] using row
  have after_ := traced trace (facts.waits tid t e w row phase) hit (quiet growth (iff_rows.mp old))
    aux.1 aux.2.1 aux.2.2
  apply iff_rows.mpr
  generalize bound : u.external = last at sweep ⊢
  cases sweep with
  | skip => exact after_
  | ran same action => exact quiet (Resume.Quiets.driver _ action) (same ▸ after_)

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
