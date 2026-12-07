import ProvableZdr.Gate.CryptoBridge.AesGcm.RowStep
import ProvableZdr.Gate.CryptoBridge.Return

universe v

namespace ProvableZdr.Gate.CryptoBridge
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- A backing-only instruction retains a user execution for the selected task. -/
theorem KernelTables.userAfter {k u : KernelState} {tid} (tables : KernelTables k u)
    (ref : KernelData.UserExecution k.external tid) :
    ∃ next : KernelData.UserExecution u.external tid, u.external.userExecution? tid = some next := by
  have lookup : k.external.task? tid = some ref.task := (Option.some_get ref.present).symm
  have phase : ref.task.phase = .user := by
    have h : ref.task.phase.isUser = true := ref.user
    cases he : ref.task.phase <;> simp_all [Task.Phase.isUser]
  obtain ⟨next, found, _⟩ := userExecution?_of (k := u.external) (t := tid) (task := ref.task)
    (by rw [tables]; exact ref.selected) (by rw [tables]; exact lookup) phase
    (by rw [tables]; exact ref.spacePresent)
  exact ⟨next, found⟩

/-- Any paired instruction that reaches the caller's return boundary supplies
its entire LinuxUser postcondition, including the selected user reference. -/
theorem done_at_boundary {tid b watch k u t i} (step : Ordinary tid k i u) (tables : KernelTables k u)
    (cpu : Ascon.AtCPU watch t u) (ready : ReadyToStepAt 0 false u)
    (pc : t.RIP = b.rip) (sp : t.regValue .rsp = b.rsp) : Done tid b watch t u := by
  obtain ⟨ref, _, _⟩ := step
  obtain ⟨next, found⟩ := tables.userAfter ref
  refine ⟨⟨cpu, next.selected, ready⟩, ⟨next, found⟩, cpu.rip.symm.trans pc, ?_⟩
  change u.GPR[_] = _
  rw [← show t.GPR = u.GPR from cpu.regs]
  exact sp

namespace BodyTable

/-- One normalized block position (or an intermediate REP position) steps
both machines. Only successors still inside the call need a new position. -/
structure CursorStep [Bindings] {text} (table : BodyTable text) (tid : Tid) (b : ReturnBoundary)
    (inside : Nat → Prop) (watch : BitVec 64 → Prop) (live : RamState → KernelState → Prop)
    (r t : RamState) (k u : KernelState) (i : StepInputs) : Prop where
  bare : X86.Machine.step r = some (.next t)
  ordinary : Ordinary tid k i u
  cpu : Ascon.AtCPU watch t u
  readyAtReturn : t.RIP = b.rip → t.regValue .rsp = b.rsp → ReadyToStepAt 0 false u
  decoded : ∃ row, table.lookup k.RIP.toNat = some row ∧
    ((row.effect (attemptState k i.bits)).Holds k u ∨
      (row.effect (attemptState k i.bits)).Holds (clearRep k) (clearRep u))
  frame : FootprintFrame (table.evaluatedWrites k i) inside k u
  continueInside : ¬ (t.RIP = b.rip ∧ t.regValue .rsp = b.rsp) → live t u

section
attribute [local instance] bodyBindings

end

/-- Assemble the certificate and its owned frame from the same paired steps.
The cursor type and lifted block language belong to the image provider. -/
theorem cursorCertificate [Bindings] {text} (table : BodyTable text) {tid : Tid} {b : ReturnBoundary}
    {C : Type v} (atCursor : C → RamState → KernelState → Prop)
    {inside : Nat → Prop} {watch : BitVec 64 → Prop} {forms : RamState → Prop} {allow}
    (covered : ∀ {c r k}, atCursor c r k → k.external.current = some tid → forms r)
    (peer : ∀ {c r k d u es}, atCursor c r k → (∀ i, d = .run i → k.external.current ≠ some tid) →
      Engine.step Machine.Profile.platform k d = .next u es → allow k d u → ∃ c', atCursor c' r u)
    (owned : ∀ {c r k}, atCursor c r k → k.external.current = some tid → ∀ i,
      ∃ t u, CursorStep table tid b inside watch (fun r k => ∃ c', atCursor c' r k) r t k u i) :
    Certificate tid b allow forms (fun r k => ∃ c, atCursor c r k) (Done tid b watch) ∧
      ∀ {r k i u}, (∃ c, atCursor c r k) → Ordinary tid k i u →
        FootprintFrame (table.evaluatedWrites k i) inside k u := by
  constructor
  · constructor
    · rintro _ _ ⟨_, h⟩ active
      exact covered h active
    · rintro _ _ _ _ _ ⟨_, h⟩ other step allowed
      exact peer h other step allowed
    · rintro r k t ⟨_, h⟩ active _ runner i
      obtain ⟨t', u, next⟩ := owned h active i
      simp only [Runner.step, next.bare, Option.map_some] at runner
      split at runner
      · cases runner
      · rename_i test
        cases runner
        exact ⟨u, next.ordinary, next.continueInside (fun ⟨pc, sp⟩ =>
          test (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pc, beq_iff_eq.mpr sp⟩))⟩
    · rintro r k t ⟨_, h⟩ active _ runner i
      obtain ⟨t', u, next⟩ := owned h active i
      simp only [Runner.step, next.bare, Option.map_some] at runner
      split at runner
      · rename_i test
        cases runner
        obtain ⟨ip, sp⟩ := Bool.and_eq_true_iff.mp test
        exact ⟨u, next.ordinary, done_at_boundary next.ordinary next.frame.tables next.cpu
          (next.readyAtReturn (beq_iff_eq.mp ip) (beq_iff_eq.mp sp)) (beq_iff_eq.mp ip) (beq_iff_eq.mp sp)⟩
      · cases runner
  · rintro r k i u ⟨_, h⟩ ordinary
    obtain ⟨ref, _, _⟩ := (show Ordinary tid k i u from ordinary)
    obtain ⟨_, u', next⟩ := owned h ref.selected i
    have eq := (Step.Result.next.inj (ordinary.step.symm.trans next.ordinary.step)).1
    exact eq ▸ next.frame

end BodyTable
end ProvableZdr.Gate.CryptoBridge
