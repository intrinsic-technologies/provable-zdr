import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

theorem kernel_pc {s u tid r} (ker : KernelPath s u tid) (shown : taskResume? u tid = some r)
    (call : KernelData.PendingSyscall s.external tid)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code) :
    r.pc = call.entry.returnPoint.rip.toNat := by
  have before : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  cases ker.context r shown with
  | saved old => exact congrArg Resume.pc (Option.some.inj (old.symm.trans before))
  | completed e v old => exact congrArg Resume.pc (Option.some.inj (old.symm.trans before))
  | restarted t en code got ph => exact (clean t en code got ph).elim

/-- Peer replies, socket events, scheduling, and instruction edges cannot
append a setter to this child's call history. -/
theorem quiet_of_no_reply {s u tid p j d es} (mi : MachineInv s)
    (held : Holds rules tid p (.setup j) s) (inside : ¬ Outside s tid)
    (off : ∀ a, d = .reply a → s.external.pendingSyscall? tid = none)
    (step : Engine.step P s d = .next u es) : Quiet tid ⟨s,d,u,es⟩ := by
  intro c hit same
  cases d with
  | reply a =>
    obtain ⟨call,pending,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl hit
    subst tid
    rw [off a rfl] at pending
    contradiction
  | resume id a =>
    have idEq := (Contracts.Attempt.call_resume (e := ⟨s,.resume id a,u,es⟩) rfl hit).1
    cases idEq.symm.trans same
    exact (setup_no_resume mi held (fun h => inside (fun _ _ => .inl h)) step).elim
  | _ => cases hit

theorem quiet_position {h s u w d es tid p j xs} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (frame : SetupFrame s tid p)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (held : Holds rules tid p (.setup j) s) (old : Positions s tid xs)
    (off : ∀ a, d = .reply a → s.external.pendingSyscall? tid = none)
    (step : Engine.step P s d = .next u es) : Positions u tid (xs ++ [⟨s,d,u,es⟩]) := by
  intro r shown
  apply At.quiet _ (quiet_of_no_reply src.machine held inside off step)
  rcases setup_action inv src other index inside next ⟨r,shown⟩ frame held step with ⟨i,eq,ref⟩ | ⟨same,bytes⟩ | ⟨_,ker⟩
  · exact self_run_position frame held ref old (eq ▸ step) r shown
  · exact (old _ (same ▸ shown)).reads bytes
  · apply At.reads _ (ker.reads r shown)
    cases ker.context r shown with
    | saved kept => exact old _ kept
    | restarted t en code found phase => exact (clean t en code found phase).elim
    | completed en v prior =>
      obtain ⟨call,pending,_⟩ := pending_of_setup_view inv src held inside clean prior rfl
      have nonreply (a) (eq : d = .reply a) : False := by
        rw [off a eq] at pending
        contradiction
      obtain ⟨same,_⟩ := nonreply_pending src.machine call nonreply step
      exact old _ (same ▸ shown)

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
