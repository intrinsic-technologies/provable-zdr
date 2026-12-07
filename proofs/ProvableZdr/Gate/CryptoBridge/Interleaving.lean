import ProvableZdr.Gate.CryptoBridge.Frame
import ProvableZdr.Gate.CryptoBridge.KernelFrame
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Gate.CryptoBridge

open LinuxUser LinuxUserProofs LinuxUserProofs.TwoProcessFrame

/-- The state observed by an executing or parked user instruction. Network and timer
decisions can change their own kernel data while preserving every field below. -/
structure SameProcessView (s u : KernelState) : Prop where
  cpu : u = {s with external := u.external}
  current : u.external.current = s.external.current
  tasks : u.external.tasks = s.external.tasks
  processes : u.external.processes = s.external.processes
  spaces : u.external.spaces = s.external.spaces
  backing : u.external.backing = s.external.backing

theorem SameProcessView.refl (s : KernelState) : SameProcessView s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A user-mode invocation with no schedulable peer and no externally reapable zombie. -/
structure Solo (tid : Tid) (s : KernelState) : Prop where
  current : s.external.current = some tid
  user : ∃ t, s.external.task? tid = some t ∧ t.phase = .user
  only : VM.OnlyTask s tid
  zombies : VM.NoExternalZombie s.external

/-- Running an in-place image instruction preserves the singleton and user phase, even
when its writes have changed backing. This also applies to the gate's measured CALL
once its ordinary stack store has been framed. -/
theorem Solo.of_tables {tid s u} (h : Solo tid s) (tables : KernelTables s u) : Solo tid u := by
  obtain ⟨t, found, user⟩ := h.user
  refine ⟨?_, ⟨t, ?_, user⟩, ?_, ?_⟩
  · rw [tables]; exact h.current
  · rw [tables]; exact found
  · intro t v hv
    rw [tables] at hv
    exact h.only _ _ hv
  · exact h.zombies.of_processes (by rw [tables])

theorem SameProcessView.space {s u} (h : SameProcessView s u) :
    LinuxUserProofs.Memory.space u.external = LinuxUserProofs.Memory.space s.external := by
  have task : u.external.task? = s.external.task? := by
    funext t
    simp only [KernelData.task?, h.tasks]
  simp only [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
    KernelData.space?, h.current, task, h.spaces]

theorem SameProcessView.active {s u watch r} (h : SameProcessView s u)
    (obs : Bridge.Ascon.AtCPU watch r s) : Bridge.Ascon.AtCPU watch r u := by
  change Bridge.Ascon.Observes watch r (.capture u) (LinuxUserProofs.Memory.space u.external) u.external.backing
  have ctx : LinuxUser.Machine.ThreadContext.capture u = .capture s :=
    (congrArg LinuxUser.Machine.ThreadContext.capture h.cpu).trans rfl
  rw [ctx, h.space, h.backing]
  exact obs

theorem SameProcessView.solo {s u tid} (h : SameProcessView s u) (solo : Solo tid s) : Solo tid u := by
  obtain ⟨t, found, user⟩ := solo.user
  refine ⟨h.current.trans solo.current, ⟨t, ?_, user⟩, ?_, solo.zombies.of_processes h.processes⟩
  · simpa only [KernelData.task?, h.tasks] using found
  · intro t v hv
    exact solo.only t v (by simpa only [KernelData.task?, h.tasks] using hv)

/-- Each accepted decision other than an owned instruction either leaves the observed
machine intact or satisfies the deployment's switch/child frame. -/
def Interleaving (tid : Tid) (s : KernelState) (peer : Decision → KernelState → Prop) : Prop :=
  ∀ {d u es}, (∀ i, d = .run i → s.external.current ≠ some tid) →
    Engine.step Machine.Profile.platform s d = .next u es →
    SameProcessView s u ∨ peer d u

/-- At a solo CALL, replies, resumes, external reaps, outside pipe-end actions and scheduling
another task cannot advance. A self-schedule stutters. Accepted timer and network inputs preserve the CPU,
the complete task and process tables, every address space, and backing. -/
theorem Solo.interleaving {tid s} (h : Solo tid s) (peer : Decision → KernelState → Prop) :
    Interleaving tid s peer := by
  intro d u es other step
  left
  obtain ⟨task, found, user⟩ := h.user
  cases d with
  | run i => exact False.elim (other i rfl h.current)
  | schedule t =>
    by_cases eq : t = tid
    · subst t
      rw [VM.engine_schedule_current h.current found (.inl user)] at step
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
      exact .refl _
    · have missing : s.external.task? t = none := by
        cases e : s.external.task? t with
        | none => rfl
        | some v => exact False.elim (eq (h.only t v e))
      rw [VM.engine_schedule_absent missing] at step
      contradiction
  | reply answers =>
    rw [VM.engine_reply_user answers h.current found user] at step
    contradiction
  | resume target answers =>
    have clear : ∀ v, s.external.task? target = some v →
        ∀ entry wait, v.phase ≠ .blocked entry wait := by
      intro v hv entry wait
      obtain rfl := h.only _ _ hv
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [user]
      exact fun e => by cases e
    rw [VM.engine_resume_notBlocked target answers clear] at step
    contradiction
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid h.zombies] at step
    contradiction
  | externalPipeEnd id =>
    exact absurd step LinuxUserProofs.engine_externalPipeEnd_ne_next
  | trigger file answers =>
    rcases VM.engine_trigger_every Machine.Profile.platform s file answers with
      reject | ⟨_, _, _, _, _, _, _, next, _⟩
    · rw [reject] at step
      contradiction
    · obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans next)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | network id event =>
    obtain ⟨socket, found, enabled⟩ := EngineProjection.network_enabled_of_step step
    obtain ⟨rfl, _⟩ := EngineProjection.network_step found enabled step
    apply LinuxLemmas.Fvpl.networkResult_preserves
      (P := fun k => SameProcessView s {s with external := k}) _ _ _ (.refl s)
    intro k sid next prior
    rw [LinuxLemmas.Fvpl.network_frame]
    exact ⟨rfl, prior.current, prior.tasks, prior.processes, prior.spaces, prior.backing⟩

end ProvableZdr.Gate.CryptoBridge
