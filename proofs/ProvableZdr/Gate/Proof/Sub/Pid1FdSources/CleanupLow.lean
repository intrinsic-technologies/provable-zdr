import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TruncateCloseBound
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InodeActivation
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupModelWord
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCleanup

/-! # The ledger at the two cleanup open callers -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude CallSetup Census Sub.Kept Sub.Pid1OpenSites

private theorem close_after_activation_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Activated h) (earlier : EarlierLow h)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3) :
    2 ≤ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat := by
  have row := (complete_row src.machine (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call)) 0).1
  rw [nr] at row
  have unique : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
  have here := here_pending call
  have ip := unique _ row rfl
  change 2 ≤ (((Pid1Prov.savedIssueContext call.entry).get .rdi).setWidth 32).toNat
  rcases close_callers inv src here ip with ⟨c,chain⟩ | chain | chain | chain
  · exact word_close_bound_of_agreement agree bss c inv src active here ip chain
  · exact truncate_close_bound_of_agreement agree inv src active earlier here ip chain
  · exact (boot_close_before_activation inv src here ip (.inl rfl) chain active).elim
  · exact (boot_close_before_activation inv src here ip (.inr rfl) chain active).elim

/-- The boot descriptors stay occupied after activation, including through
gate_cleanup, failed opens, retried sleeps, and the close after a successful truncate. -/
theorem activated_held_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Activated h) :
    (pid1FdLedger h 0).isSome = true ∧ (pid1FdLedger h 1).isSome = true := by
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h s w with
  | ind n ih =>
    cases inv.reached with
    | boot =>
      obtain ⟨e,mem,_⟩ := active
      cases mem
    | @snoc hist t d _ es _ step =>
      let e : Edge := ⟨t,d,s,es⟩
      have cut : hist ++ [e] = hist ++ e :: [] := rfl
      obtain ⟨_,prior⟩ := inv_at inv cut
      have old := src_at src cut
      obtain ⟨x,mem,exec⟩ := active
      rcases List.mem_append.mp mem with before | last
      · have act : Activated hist := ⟨x,before,exec⟩
        obtain ⟨zero,one⟩ := ih hist.length (by simp at len; omega) prior old act rfl
        have earlier : EarlierLow hist := by
          intro g y tail v sp ix sx ax
          exact ih g.length (by rw [← len,sp]; simp) ix sx ax rfl
        have bound := close_after_activation_of_agreement agree bss prior old act earlier
        exact ⟨held_step_of_agreement agree prior old step (fun call nr => by have := bound call nr; omega) zero,
          held_step_of_agreement agree prior old step (fun call nr => by have := bound call nr; omega) one⟩
      · obtain rfl := List.mem_singleton.mp last
        obtain ⟨⟨i,run⟩,on,pc⟩ := exec
        have room := activation_room_of_agreement agree inv src cut run on pc
        exact ⟨room.zero,room.one⟩

theorem activated_held (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Activated h) :
    (pid1FdLedger h 0).isSome = true ∧ (pid1FdLedger h 1).isSome = true :=
  activated_held_of_agreement (agreesAt frame) bss inv src active

/-- For an existing inode, the remaining cleanup condition is precisely a pipe
in slot 2. A model file has already been excluded at both callers. -/
theorem ModelOpen.cleanup_slots_of_no_pipe_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x4008c9 ∨ s.RIP.toNat = 0x400900)
    (present : (s.external.fileSystem.metadata.get? 7).isSome = true)
    (noPipe : ∀ f p, descriptorFile? s pid1 2 = some f → f.target ≠ .pipe p) :
    ModelOpen.ModelSlots (pid1FdLedger h) := by
  obtain ⟨zero,one⟩ := activated_held_of_agreement agree bss inv src (ModelOpen.activated_of_inode inv src present)
  refine ⟨zero,one,?_⟩
  cases slot : pid1FdLedger h 2 with
  | none => rfl
  | some f =>
    obtain ⟨g,found,_,kept⟩ := (agree inv src).held 2 f slot
    rcases src.machine.fds.1.2.2.1 with free | ⟨g',hit,model | ⟨p,pipe⟩⟩
    · simp [found] at free
    · cases Option.some.inj (hit.symm.trans found)
      have ledgerModel := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.old_model) kept model
      exact (ModelOpen.cleanup_no_model_of_agreement agree bss inv src on pc ⟨f,slot,ledgerModel⟩).elim
    · exact (noPipe g' p hit pipe).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
