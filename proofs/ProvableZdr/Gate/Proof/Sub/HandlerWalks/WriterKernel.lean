import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepCount
import ProvableZdr.Gate.Proof.Invariant.TimerRun
import ProvableZdr.Gate.Proof.Machine.BlockedSession
import ProvableZdr.Gate.Proof.ReceiveRunSilent
import LinuxUserProofs.Process.SocketProjection
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The input pipe's sole writer: kernel frames

`SoleWriter k p`: the pipe `p` has at most one writable open description, and that description is
named by at most one descriptor slot. `Kept k u`: no pipe description of `u` is new, and the
descriptor tables are those of `k`; it keeps
`SoleWriter`. PID 1's instructions (`run_kept`), schedules and network events (`quiet_kept`) keep
the kernel in this sense. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge

/-- `id` is a writable open description on the pipe `p`. -/
def WriterOn (k : KernelData) (p : PipeId) (id : OpenFileId) : Prop :=
  ∃ f, k.openFiles.openFiles.get? id = some f ∧ f.target = .pipe p ∧ f.Writable

/-- The descriptor `n` of the table `tb` names `id`. -/
def SlotOf (k : KernelData) (id : OpenFileId) (tb : FileTableId) (n : Nat) : Prop :=
  ∃ tbl e, k.fileTables.get? tb = some tbl ∧ tbl.descriptors.get? n = some e ∧ e.openFileId = id

/-- The pipe `p` has at most one writable description, named by at most one slot. -/
structure SoleWriter (k : KernelData) (p : PipeId) : Prop where
  one : ∀ a b, WriterOn k p a → WriterOn k p b → a = b
  slot : ∀ id, WriterOn k p id → ∀ tb n tb' n', SlotOf k id tb n → SlotOf k id tb' n' →
    tb = tb' ∧ n = n'

/-- No new pipe description; the same descriptor tables. -/
structure Kept (k u : KernelData) : Prop where
  files : ∀ id f, u.openFiles.openFiles.get? id = some f → (∃ p, f.target = .pipe p) →
    k.openFiles.openFiles.get? id = some f
  tables : u.fileTables = k.fileTables

theorem Kept.refl (k : KernelData) : Kept k k := ⟨fun _ _ h _ => h, rfl⟩

theorem Kept.of_eq {k u : KernelData} (files : u.openFiles = k.openFiles)
    (tables : u.fileTables = k.fileTables) : Kept k u :=
  ⟨fun _ _ h _ => by rw [← files]; exact h, tables⟩

theorem Kept.writer {k u : KernelData} (kept : Kept k u) {p id} (w : WriterOn u p id) :
    WriterOn k p id := by
  obtain ⟨f, got, target, write⟩ := w
  exact ⟨f, kept.files id f got ⟨p, target⟩, target, write⟩

theorem Kept.slot {k u : KernelData} (kept : Kept k u) {id tb n} (sl : SlotOf u id tb n) :
    SlotOf k id tb n := by
  obtain ⟨tbl, e, tab, at_, eq⟩ := sl
  exact ⟨tbl, e, kept.tables ▸ tab, at_, eq⟩

theorem SoleWriter.of_kept {k u : KernelData} {p} (kept : Kept k u) (old : SoleWriter k p) :
    SoleWriter u p where
  one a b wa wb := old.one a b (kept.writer wa) (kept.writer wb)
  slot id w tb n tb' n' s1 s2 := old.slot id (kept.writer w) tb n tb' n' (kept.slot s1) (kept.slot s2)

/-! ## PID 1's instructions -/

/-- An accepted instruction of PID 1, alone, keeps the open descriptions and the tables. -/
theorem run_kept {s u : KernelState} {i es} (mi : MachineInv s) (solo : Solo pid1 s)
    (step : Engine.step P s (.run i) = .next u es) : Kept s.external u.external :=
  Kept.of_eq
    (Timerfd.sole_init_run_files ProvableZdr.Gate.FrameProofs.generatedPlatformFrame solo.only
      mi.pid1.pid1Process (fun p lookup => mi.defaultActions .namespaceInit p lookup) step)
    (Pid1BlockedSessionDescriptor.run_fileTables mi step)

/-! ## Network events -/

private theorem frame_pipe {f g : OpenFile} {p : PipeId} (target : f.target = .pipe p)
    (eq : (privconst% LinuxUserProofs.Process.SocketProjection LinuxUserProofs.EngineProjection.frameFile) g = f) :
    g = f := by
  revert eq
  rcases g with ⟨gt, go, gs⟩
  cases gt <;> intro eq
  all_goals first
    | exact eq
    | (subst eq; cases target)

/-- An accepted network event keeps the pipe descriptions, the tables and the in-flight set. -/
theorem network_kept {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) : Kept s.external u.external := by
  have view := EngineProjection.network_view step
  have machine := congrArg EngineProjection.EngineSocketView.machine view
  have file := congrArg EngineProjection.EngineSocketView.file view
  simp only [EngineProjection.engineSocketView] at machine file
  refine ⟨?_, ?_⟩
  · intro oid f got ⟨p, target⟩
    have at_ := congrFun file oid
    rw [got] at at_
    cases old : s.external.openFiles.openFiles.get? oid with
    | none => rw [old] at at_; cases at_
    | some g =>
      rw [old] at at_
      have eq := (Option.some.inj at_).symm
      have kept : (privconst% LinuxUserProofs.Process.SocketProjection LinuxUserProofs.EngineProjection.frameFile) f = f := by
        rcases f with ⟨ft, fo, fs⟩
        cases target
        rfl
      rw [kept] at eq
      rw [frame_pipe target eq]
  · have := congrArg (fun z : KernelState => z.external.fileTables) machine
    simpa [EngineProjection.withoutNetworkObjects] using this

/-! ## Quiet edges -/

/-- A non-instruction edge while PID 1 runs alone in user mode keeps the kernel. -/
theorem solo_quiet_kept {s d u es} (mi : MachineInv s) (solo : Solo pid1 s)
    (nonrun : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es) : Kept s.external u.external := by
  obtain ⟨task, found, user⟩ := solo.user
  cases d with
  | run i => exact (nonrun i rfl).elim
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current solo.current found (.inl user)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact Kept.refl _
    · have miss : s.external.task? tid = none := by
        cases h : s.external.task? tid with
        | none => rfl
        | some v => exact (eq (solo.only tid v h)).elim
      rw [VM.engine_schedule_absent miss] at step; contradiction
  | reply answers =>
    rw [VM.engine_reply_user answers solo.current found user] at step; contradiction
  | resume tid answers =>
    have clear : ∀ v, s.external.task? tid = some v → ∀ entry wait, v.phase ≠ .blocked entry wait := by
      intro v hv entry wait
      obtain rfl := solo.only _ _ hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [user]; intro h; cases h
    rw [VM.engine_resume_notBlocked tid answers clear] at step; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid solo.zombies] at step; contradiction
  | trigger file answers =>
    rw [VM.engine_trigger_unarmed file answers mi.timers.unarmed] at step; contradiction
  | network id event => exact network_kept step

/-- A non-reply edge while PID 1 has a pending syscall keeps the kernel. -/
theorem pending_quiet_kept {s d u es task entry} (mi : MachineInv s)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (zombies : VM.NoExternalZombie s.external)
    (other : ∀ answers, d ≠ .reply answers) (step : Engine.step P s d = .next u es) :
    Kept s.external u.external := by
  cases d with
  | reply answers => exact (other answers rfl).elim
  | run i => rw [VM.engine_run_pending i cur found phase] at step; contradiction
  | resume tid answers => rw [VM.engine_resume_pending tid answers cur found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current cur found (.inr ⟨entry, phase⟩)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact Kept.refl _
    · rw [VM.engine_schedule_other_pending cur found phase eq] at step; contradiction
  | trigger file answers =>
    rw [VM.engine_trigger_unarmed file answers mi.timers.unarmed] at step; contradiction
  | network id event => exact network_kept step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid zombies] at step; contradiction

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
