import ProvableZdr.Gate.Contracts.Cleanup.Pause
import ProvableZdr.Gate.Contracts.Cleanup.PauseFrame
import LinuxUserProofs.Instructions.Syscall
import X86Proofs.Lift.Generated.Footprints.Mov

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

private theorem number_bytes : ∀ x ∈ codeRange 0x4000a9 [0xb8,34,0,0,0], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xa9 5 <;> decide +kernel

private theorem syscall_bytes : ∀ x ∈ codeRange 0x4000ae [0x0f,0x05], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xae 2 <;> decide +kernel

theorem history_nonempty_of_pc {h s w} (inv : Invariant installed h s w) (pc : s.RIP ≠ 0x400000) : h ≠ [] := by
  rintro rfl
  have reach := inv.reached
  generalize hist : ([] : List Edge) = trace at reach
  cases reach with
  | boot _ loaded =>
    have initial := (boot_machine (img := Img.image) rfl loaded).entry
    exact pc initial
  | snoc => simp at hist

/-- The measured SYSCALL cuts a nonempty history. The actual pending entry contains
the number loaded by the preceding MOV, and both versions of the truncation
guard hold at that same successor. -/
theorem pause_syscall_cut {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4000ae) (rax : s.regValue .rax = 34) (i : StepInputs) :
    h ≠ [] ∧ ∃ t, s.external.task? pid1 = some t ∧
      let entry := Syscall.entryOf (attemptState s i.bits)
      let pend := Syscall.pending s pid1 t i.bits
      let hist := h ++ [Edge.mk s (.run i) pend []]
      Engine.step P s (.run i) = .next pend [] ∧ Engine.syscallNumber entry.context = 34 ∧
        Control.PauseGuard hist pend ∧ TerminalPauseGuard installed hist pend := by
  constructor
  · exact history_nonempty_of_pc inv (by rw [pc]; decide)
  let machine := inv.endpoint.refined.machine
  obtain ⟨ref,live,_⟩ := machine.user active
  have ready := (machine.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))).ready (pc ▸ (by decide)) i
  have fetch : CodeIn (codeRange s.RIP [0x0f,0x05]) s := pc ▸ machine.fetch active syscall_bytes
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  have found : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have user : ref.task.phase = .user := by
    have property := ref.user
    change ref.task.phase.isUser = true at property
    cases phase : ref.task.phase <;> simp_all [Task.Phase.isUser]
  have run := Syscall.engineStep_syscall s pid1 ref.task i active.1 found user ref.spacePresent ready
    (machine.syscall active).lstar (machine.syscall active).sce bytes low
  refine ⟨ref.task,found,run,?_,?_,?_⟩
  · rw [VM.syscallNumber_eq]
    change (Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax &&& _ = _
    rw [Syscall.afterSyscall_rax]
    change s.regValue .rax &&& _ = _
    rw [rax]
    rfl
  · have guard := machine.scrub.pauseGuard (.inl ⟨_,Control.activeContext active.1 active.2,
      .inr (by change s.RIP.toNat ∈ _; rw [pc]; decide)⟩)
    exact guard.silent rfl rfl rfl rfl
  · have guard := inv.endpoint.memory.terminalPause (.inl ⟨_, Control.activeContext active.1 active.2,
      show s.RIP.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop by rw [pc]; decide⟩)
    exact pauseGuard_run guard rfl rfl

/-- The number load actually retires as a register-only step, setting RAX and
preserving the kernel and fixed processor state. -/
theorem pause_number_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4000a9) (mov : StepInputs) :
    ∃ u, Engine.step P s (.run mov) = .next u [] ∧ u.RIP = 0x4000ae ∧ u.regValue .rax = 34 ∧
      u.external = s.external ∧ fixedPart u = fixedPart s ∧ ReadyToStepAt mov.tsc mov.pageFaultPresent u := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨ref, live, _⟩ := machine.user active
  have fetched : CodeIn (codeRange s.RIP [0xb8,34,0,0,0]) s :=
    pc ▸ machine.fetch active number_bytes
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn fetched (by decide) (by decide)
  have free := refusal_of_codeAt s [0xb8,34,0,0,0] (by decide) bytes low
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) mov
  have effect := StepEffectAt.of_model (mov_r32_imm32_effect_step 0x4000a9 0xb8 (by decide) 34)
    mov.tsc mov.pageFaultPresent
  have precise := StepExactAt.of_model (mov_r32_imm32_effect_exact 0x4000a9 0xb8 (by decide) 34)
    mov.tsc mov.pageFaultPresent
  obtain ⟨u, run, next, holds, kernel⟩ := engineStep_of_stepExact s pid1 ref mov live ready effect precise
    (machine.fetch active number_bytes) pc free
  have same : u.external = s.external := kernel
  have ip : u.RIP = 0x4000ae := holds.rip
  have nr : (Machine.ThreadContext.capture u).get .rax = 34 := holds.writes
  exact ⟨u,run,ip,nr,same,holds.agrees.rest,next⟩

end ProvableZdr.Gate.Proof.Cleanup
