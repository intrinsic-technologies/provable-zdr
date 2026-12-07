import ProvableZdr.Gate.Proof.Machine.Quiet.WaitTables

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Resume

private def descriptions (k : KernelData) := (k.pipes, k.openFiles, k.drivers.kvm)

theorem WaitEdit.descriptions {k u} (h : WaitEdit k u) : descriptions u = descriptions k := by
  induction h with
  | tables eq => exact congrArg (fun r => r.2.2.2.2) eq
  | stores edits => cases Procs.MemoryFrame.of_stores edits; rfl
  | trans _ _ a b => exact b.trans a

private def KeptWait : Wait → Prop
  | .pause | .sleep _ | .child .. => True
  | _ => False

private theorem normalOps {w} (held : KeptWait w) (tid t e) : WaitFrames WaitEdit tid t e w := by
  cases w <;> first | contradiction | apply pauseFrames | apply sleepFrames | apply childFrames

private theorem releaseNil {w} (held : KeptWait w) (pred : OpenFileId → Bool) : w.releaseOrder pred = [] := by
  cases w <;> first | rfl | contradiction

private theorem Trace.waitEdit {k u tid t e w} (trace : Trace k u tid t e w) (held : KeptWait w) : WaitEdit k u := by
  have ops := normalOps held tid t e
  cases trace with
  | inPlace eq before ran after =>
    have h := ops.retry
    rw [eq] at h
    rw [← before, ← after]
    exact h ran
  | selected choice before ran batch recorded released =>
    have body := ops.chosen choice ran
    have next := ops.batch _ batch
    dsimp only at released
    rw [releaseNil held] at released
    simp only [KernelData.releaseOpenFilesChecked,List.foldlM_nil,Except.pure, Pure.pure,Except.ok.injEq,
      Prod.mk.injEq] at released
    obtain ⟨rfl, _⟩ := released
    have initial : ExitNotify.resources (started k tid t e) = ExitNotify.resources k := rfl
    have prior := WaitEdit.tables ((congrArg ExitNotify.resources before).trans initial)
    apply ((prior.trans body).trans next).trans
    cases recorded <;> exact .tables rfl

theorem Sweep.of_noKvm {k u} (sweep : Sweep k u) (free : VM.NoKvm k) : u = k := by
  cases sweep with
  | skip => rfl
  | @ran c last space before run =>
    have h := VM.releaseUnheld_run_of_allKvmReferenced space c (before ▸ free.allKvmReferenced)
    change Kvm.releaseUnheld space c = _ at run
    rw [h] at run
    cases run
    exact before

private theorem keptRows {s u : KernelState} {tid answers es t e w}
    (found : s.external.task? tid = some t) (ph : t.phase = .blocked e w)
    (row : (edgeFootprint ⟨s,.resume tid answers,u,es⟩).pipes = false ∨
      (edgeFootprint ⟨s,.resume tid answers,u,es⟩).openFiles = false) : KeptWait w := by
  simp only [edgeFootprint,found,Option.bind_some,Task.heldWait,ph] at row
  cases w <;> first
    | exact True.intro
    | (change true = false ∨ true = false at row; simp at row)
    | skip
  all_goals
    rename_i socket
    cases socket <;> change true = false ∨ true = false at row <;> simp at row

/-- The three resume rows that protect descriptions really keep both tables. The waits
carry no descriptions to release, and their reap/clock updates survive every stack retry. -/
theorem keptDescriptions {s u : KernelState} {tid answers es}
    (accepted : Engine.step P s (.resume tid answers) = .next u es) (free : VM.NoKvm s.external)
    (row : (edgeFootprint ⟨s,.resume tid answers,u,es⟩).pipes = false ∨
      (edgeFootprint ⟨s,.resume tid answers,u,es⟩).openFiles = false) :
    u.external.pipes = s.external.pipes ∧ u.external.openFiles = s.external.openFiles := by
  obtain ⟨t,e,w,g,m,found,phase,grew,trace,sweep⟩ := edge accepted
  have first : descriptions g = descriptions s.external := by
    apply grew.induct_state (A := fun k => descriptions k = descriptions s.external) rfl
    intro k id st n region _ prior
    unfold StackGrowth.grow
    split <;> exact prior
  have kept := ((trace.waitEdit (keptRows found phase row)).descriptions).trans first
  have opens := congrArg (fun r => r.2.1) kept
  have vms := congrArg (fun r => r.2.2) kept
  have noKvm : VM.NoKvm m := ⟨by simpa only [show m.openFiles = s.external.openFiles from opens] using free.files,
    by change m.drivers.kvm.vms.toList = []; rw [show m.drivers.kvm = s.external.drivers.kvm from vms]; exact free.vms⟩
  rw [sweep.of_noKvm noKvm]
  exact ⟨congrArg Prod.fst kept, opens⟩

end ProvableZdr.Gate.Proof.Quiet.Retry
