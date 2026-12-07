import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Launch

private def tracked := format1PCs ++ format2PCs ++ [0x403382, 0x40339a]

private theorem checked {α : Type} {xs : List α} {P : α → Prop} [DecidablePred P]
    (test : xs.all (fun x => decide (P x)) = true) : ∀ x ∈ xs, P x :=
  fun x mem => of_decide_eq_true (List.all_eq_true.mp test x mem)

private theorem offList {ip : BitVec 64} {pcs : List (BitVec 64)} (at_ : ip ∈ pcs)
    (off : ∀ pc ∈ pcs, pc ∉ tracked) (live : ip ∈ tracked) : False := off _ at_ live

private theorem offMemset {s : KernelState} {dst n} (st : MemsetStage dst n s) (hit : s.RIP ∈ tracked) : False := by
  have lo : 0x4066d0 ≤ s.RIP.toNat := by
    clear hit
    cases st <;> first
      | (rename_i a _ _ _; rw [a]; decide)
      | (rename_i a _ _; rw [a]; decide)
      | (rename_i a _; rw [a]; decide)
      | (rename_i a; rw [a]; decide)
  have hi := (by apply checked; decide +kernel : ∀ x ∈ tracked, x.toNat < 0x4066d0) _ hit
  exact (Nat.not_lt_of_ge lo) hi

private theorem unselected {s : KernelState} (sel : Control.selected s)
    (c : KernelData.PendingSyscall s.external pid1) : False := by
  have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := sel.2
  rw [ht] at user
  simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at user

local macro "off_list " member:term : tactic =>
  `(tactic| exact (offList $member (by apply checked; decide +kernel) ‹_ ∈ tracked›).elim)

set_option maxRecDepth 8192 in
private theorem trackedStage {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (hit : s.RIP ∈ tracked) :
    FormatStage h s ∨ ∃ failed, PostWriteState failed h s := by
  have ctx := Control.activeContext sel.1 sel.2
  cases Pid1Prov.prepInv_of_source inv src with
  | withChild _ _ _ none =>
    exact (none _ ctx ((by apply checked; decide +kernel : ∀ p ∈ tracked, p.toNat ∈ bodyTrackedPCs) _ hit)).elim
  | outside _ _ none =>
    exact (none _ ctx ((by apply checked; decide +kernel : ∀ p ∈ tracked, p.toNat ∈ allTrackedPCs) _ hit)).elim
  | inRbxPre _ _ _ st =>
    exact ((by apply checked; decide +kernel : ∀ p ∈ tracked, p.toNat ∉ rbxPrePCs) _ hit st.1).elim
  | inRbxBody _ st =>
    exact ((by apply checked; decide +kernel : ∀ p ∈ tracked, p.toNat ∉ rbxBodyPCs) _ hit st.inPCs).elim
  | atClockEntry _ _ rip _ => rw [rip] at hit; exact absurd hit (by decide)
  | inPrep st =>
    cases st with
    | format f => exact .inl f
    | postWrite failed p => exact .inr ⟨failed, p⟩
    | pipes p =>
      cases p with
      | prePipe1 _ _ pcs _ _ _ _ _ _ _ => off_list pcs
      | inMemset1 _ _ ms _ _ _ _ _ | inMemset2 _ _ ms _ _ _ _ _ => exact (offMemset ms hit).elim
      | inPipe2Pre _ _ _ pre _ _ => off_list pre.pc
      | inPipe2Pending _ _ pend _ => obtain ⟨c, _⟩ := pend.call; exact (unselected sel c).elim
      | inPipe2Ret _ _ _ pc _ _ _ _ _ => rw [pc] at hit; exact absurd hit (by decide)
      | postPipe which _ _ _ _ _ body => cases which <;> off_list body.1
    | writeSetup p | wipeClose _ p | toClock p => off_list p.inPCs
    | inWritePre _ _ ex => obtain ⟨_, _, _, _, _, _, _, p, _⟩ := ex; off_list p.pc
    | inClosePre _ _ ex => obtain ⟨_, _, _, _, _, p, _⟩ := ex; off_list p.pc
    | inWritePending _ ex | inClosePending _ ex =>
      obtain ⟨_, _, _, pend⟩ := ex
      first | obtain ⟨c, _⟩ := pend.call; exact (unselected sel c).elim
            | obtain ⟨_, pend⟩ := pend; obtain ⟨c, _⟩ := pend.call; exact (unselected sel c).elim
    | inWriteRet _ _ _ pc _ _ _ _ _ _ | inCloseRet _ _ pc _ _ _ =>
      rw [pc] at hit; exact absurd hit (by decide)

private theorem incompatible {pc : BitVec 64} {a b : List (BitVec 64)}
    (ha : pc ∈ a) (hb : pc ∈ b) (check : a.all (fun x => decide (x ∉ b)) = true) : False :=
  checked (P := fun x => x ∉ b) check _ ha hb

theorem firstFormatStage {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (at_ : s.RIP ∈ format1PCs) : Format1State h s := by
  have hit : s.RIP ∈ tracked := List.mem_append_left _ (List.mem_append_left _ at_)
  rcases trackedStage inv src sel hit with (⟨st⟩ | ⟨st⟩) | ⟨_, st⟩
  · exact st
  all_goals exact (incompatible st.inPCs at_ (by decide +kernel)).elim

theorem secondFormatStage {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (at_ : s.RIP ∈ format2PCs) : Format2State h s := by
  have hit : s.RIP ∈ tracked := List.mem_append_left _ (List.mem_append_right _ at_)
  rcases trackedStage inv src sel hit with (⟨st⟩ | ⟨st⟩) | ⟨_, st⟩
  case inl.f2 => exact st
  all_goals exact (incompatible st.inPCs at_ (by decide +kernel)).elim

/-- Neither retry check branches back to the scalar write for a prepared input pipe. -/
theorem writeRetryFallsThrough {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (site : s.RIP = 0x403382 ∨ s.RIP = 0x40339a) :
    Control.selected u ∧ (u.RIP = 0x403384 ∨ u.RIP = 0x40339c) := by
  have retry : s.RIP ∈ ([0x403382,0x40339a] : List (BitVec 64)) := by simpa using site
  have hit : s.RIP ∈ tracked := List.mem_append_right _ retry
  obtain ⟨failed, st⟩ : ∃ f, PostWriteState f h s := by
    rcases trackedStage inv src sel hit with (⟨st⟩ | ⟨st⟩) | yes
    case inl.f1 => exact ((by apply checked; decide +kernel : ∀ p ∈ format1PCs, p ∉ [0x403382,0x40339a]) _ st.inPCs retry).elim
    case inl.f2 => exact ((by apply checked; decide +kernel : ∀ p ∈ format2PCs, p ∉ [0x403382,0x40339a]) _ st.inPCs retry).elim
    case inr => exact yes
  rcases site with pc | pc
  · obtain ⟨ext, _, _, _, _, taken | fall⟩ := jcc8_exact_step 4 0xec inv.endpoint.refined.machine sel pc
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    · have flags := taken.1; simp [condHolds, st.h382 pc] at flags
    · exact ⟨Receive.selected_of_tables sel (by unfold CryptoBridge.KernelTables; rw [ext]),
        .inl (fall.2.trans (by decide))⟩
  · obtain ⟨ext, _, _, _, _, taken | fall⟩ := jcc8_exact_step 5 0xd4 inv.endpoint.refined.machine sel pc
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    · have flags := taken.1; simp [condHolds, st.h39a pc] at flags
    · exact ⟨Receive.selected_of_tables sel (by unfold CryptoBridge.KernelTables; rw [ext]),
        .inr (fall.2.trans (by decide))⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
