import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.Proof.Machine.ChildExit

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Walk
open Files.WriteActions Files.WriteActions.KernelKeeps KernelFrame

private theorem futexLookup {k u : KernelData} {task addr key}
    (found : Futex.lookup? k task addr false = some (key, u)) : StoreEdits k u := by
  unfold Futex.lookup? at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Bool.false_eq_true,
    ite_false] at found
  obtain ⟨_, _, sp, _, mapping, _, _, _, _, _, h⟩ := found
  cases kind : mapping.kind <;> simp only [kind, Option.bind_eq_some_iff, Option.some.injEq] at h
  all_goals first
    | contradiction
    | (obtain ⟨_, _, eq⟩ := h; cases eq; exact .refl _)
    | skip
  split at h
  · split at h
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨_, copied, eq⟩ := h
      cases eq
      exact .page copied
    · cases h; exact .refl _
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, eq⟩ := h; cases eq; exact .refl _

private theorem gateWaits {k u : KernelData} (frame : StoreEdits k u) (waits : GateWaits k) : GateWaits u := by
  cases Procs.MemoryFrame.of_stores frame; exact waits.of_tasks rfl

/-- A gate kernel has no futex waiter (`GateWaits`), so a wake selects none and leaves the kernel
(`LinuxLemmas.Futex.wake_kernel_of_waiters_nil`). -/
private theorem wake {k : KernelData} (waits : GateWaits k) (key count bits) :
    KernelKeeps (StoreEdits k) (Futex.wake key count bits) := by
  intro ctx last val prior ran
  have empty := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitMemory ProvableZdr.Gate.Proof.Procs.MemoryFrame.noWaiters) (k := ctx.kernel) (gateWaits prior waits) key bits
  rw [LinuxLemmas.Futex.wake_kernel_of_waiters_nil empty ran]
  exact prior

private theorem read {k : KernelData} {α} {act : SysM α} (op : Reads act) :
    KernelKeeps (StoreEdits k) act := fun {_ _ _} prior ran => op ran ▸ prior

private theorem store {k : KernelData} (addr value) :
    KernelKeeps (StoreEdits k) (writeUser32 addr value) :=
  fun {_ _ _} prior ran => prior.trans (.write32 ran)

private theorem getThen {k : KernelData} {α} {f : Context → SysM α}
    (next : ∀ c, StoreEdits k c.kernel → KernelKeeps (StoreEdits k) (f c)) :
    KernelKeeps (StoreEdits k) (get >>= f) :=
  fun {ctx _ _} prior ran => next ctx prior prior (Transfers.run_get_bind ran)

private theorem putKernel {k u : KernelData} (frame : StoreEdits k u) :
    KernelKeeps (StoreEdits k) (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact frame

local macro "cleanup_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact read (Reads.read32 _)
  | with_reducible exact read (Reads.read64 _)
  | with_reducible apply store
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- The kernel wake's key-lookup choice reads the answers only (`LinuxLemmas.Futex`). -/
private theorem kernelWake {k : KernelData} : KernelKeeps (StoreEdits k) Futex.KernelWakeChoice.read :=
  read (fun ran => LinuxLemmas.Futex.kernelWakeChoice_kernel ran)

private theorem wakeAt {k : KernelData} (waits : GateWaits k) (addr) :
    KernelKeeps (StoreEdits k) (Futex.wakeAt addr) := by
  unfold Futex.wakeAt
  repeat' first
    | with_reducible apply putKernel (StoreEdits.trans (by assumption) (futexLookup (by assumption)))
    | with_reducible apply read (Reads.futexBacking ..)
    | with_reducible exact kernelWake
    | with_reducible apply wake waits
    | with_reducible apply getThen; intro c prior
    | cleanup_step

private theorem death {k : KernelData} (waits : GateWaits k) (caller addr pi pending) :
    KernelKeeps (StoreEdits k) ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath)
      caller addr pi pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first | with_reducible apply wakeAt waits | cleanup_step

private theorem walk {k : KernelData} (waits : GateWaits k) (caller head offset pending fuel word) :
    KernelKeeps (StoreEdits k) ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel word) := by
  induction fuel generalizing word with
  | zero => exact KernelKeeps.ret _
  | succ n ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first | with_reducible apply ih | with_reducible apply death waits | cleanup_step

/-- On a gate kernel, robust-list and child-TID cleanup only update memory. The gate
has no blocked futex waiter for a successful wake to reschedule. -/
theorem exitCleanup {ctx last : Context} {tid t shared v} (waits : GateWaits ctx.kernel)
    (ran : (Exit.cleanup tid t shared).run ctx = .ok (v, last)) : StoreEdits ctx.kernel last.kernel := by
  apply (show KernelKeeps (StoreEdits ctx.kernel) (Exit.cleanup tid t shared) from ?_) (.refl _) ran
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply walk waits
    | with_reducible apply death waits
    | with_reducible apply wakeAt waits
    | cleanup_step

theorem cleanup_raw {k : KernelData} {ctx last : Context} {out tid task clear} {work : Task.ExitWork}
    (waits : GateWaits k) (current : k.current = some tid) (found : k.task? tid = some task)
    (stage : work.stage = .cleanup) (growth : Grows k ctx.kernel)
    (accepted : (Exit.advance work clear).run ctx = .ok (out,last)) :
    out = .exits ∧ ∃ (mid : KernelData) (next : Task.ExitWork), Start k mid ∧ (next.stage = .cleanup ∨ next.stage = .release) ∧
      last.kernel = {mid.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
  have quiet := growth.quiet
  have safe := waits.of_tasks quiet.tasks
  unfold Exit.advance at accepted
  obtain ⟨caller, _, getId, accepted⟩ := run_bind_ok accepted
  obtain ⟨eq1, selected⟩ := run_getCurrent getId
  rw [eq1] at accepted
  obtain rfl : tid = caller := Option.some.inj ((quiet.current.trans current).symm.trans selected)
  obtain ⟨t, _, getTask, accepted⟩ := run_bind_ok accepted
  obtain ⟨eq2, lookup⟩ := run_getCurrentTask getTask
  rw [eq2] at accepted
  have here : ctx.kernel.task? tid = some task := by simpa only [KernelData.task?, quiet.tasks] using found
  obtain rfl : task = t := by simpa [KernelData.currentTask?, selected, here] using lookup
  have raw := Transfers.run_get_bind accepted
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, write, raw⟩ := run_bind_ok raw
    obtain ⟨_, _, row, finish⟩ := run_bind_ok raw
    cases row; cases finish
    exact ⟨rfl, mid.kernel, {work with stage := .cleanup, childTidStore := none}, ⟨_, growth, .write32 write⟩, .inl rfl, rfl⟩
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, row, finish⟩ := run_bind_ok raw
      cases row; cases finish
      exact ⟨rfl, ctx.kernel, {work with stage := .cleanup, status := _, childTidStore := none, pfExiting := true}, ⟨_, growth, .refl _⟩, .inl rfl, rfl⟩
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      obtain ⟨_, _, row, finish⟩ := run_bind_ok raw
      cases row; cases finish
      exact ⟨rfl, mid.kernel, {work with stage := .release, childTidStore := none}, ⟨_, growth, exitCleanup safe cleaned⟩, .inr rfl, rfl⟩


/-- Cleanup may write through the robust list or the child-TID pointer. Its next exit
stage still Files.WriteActions.holds the address space. -/
theorem cleanup_result {k : KernelData} {answers cpu r tid task} {work : Task.ExitWork}
    (waits : GateWaits k) (current : k.current = some tid) (found : k.task? tid = some task)
    (stage : work.stage = .cleanup)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ ∃ (mid : KernelData) (next : Task.ExitWork), Start k mid ∧ (next.stage = .cleanup ∨ next.stage = .release) ∧
      r.kernel = {mid.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
  obtain ⟨last, body, eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  apply stack_retries (Q := fun out w => out = .exits ∧ ∃ (mid : KernelData) (next : Task.ExitWork), Start k mid ∧
    (next.stage = .cleanup ∨ next.stage = .release) ∧
    w = {mid.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none}) _ body
  intro ctx last out growth accepted
  exact cleanup_raw waits current found stage growth accepted

end ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
