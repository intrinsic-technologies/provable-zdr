import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupBack

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open Kept Pid1Prov Pid1OpenSites.NoChild

private def retryPCs : List Nat := [0x403382,0x40339a]

private theorem outsideList {pc : BitVec 64} {pcs : List (BitVec 64)} (mem : pc ∈ pcs)
    (disjoint : ∀ n ∈ pcs.map BitVec.toNat, n ∉ retryPCs) : pc.toNat ∉ retryPCs :=
  disjoint _ (List.mem_map_of_mem mem)

private theorem memsetOff {s : KernelState} {dst count} (st : Launch.MemsetStage dst count s) :
    s.RIP.toNat ∉ retryPCs := by
  have lo : 0x4066d0 ≤ s.RIP.toNat := by
    cases st <;> first | (rename_i ip; rw [ip]; decide) | (first | assumption | simp_all)
  intro m
  have hi := (by decide : ∀ n ∈ retryPCs, n < 0x4066d0) _ m
  omega

local macro "retry_off " member:term : tactic =>
  `(tactic| exact (outsideList $member (by decide +kernel) (by assumption)).elim)

set_option maxRecDepth 8192 in
private theorem retryState {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ retryPCs) : ∃ failed, Launch.PostWriteState failed h s := by
  have ctx := Control.activeContext on.1 on.2
  cases prepInv_of_source inv inv.sourceFacts with
  | withChild _ _ _ none =>
    exact (none _ ctx ((by decide : ∀ n ∈ retryPCs, n ∈ Launch.bodyTrackedPCs) _ site)).elim
  | outside _ _ none =>
    exact (none _ ctx ((by decide : ∀ n ∈ retryPCs, n ∈ Launch.allTrackedPCs) _ site)).elim
  | inRbxPre _ _ _ st => exact ((by decide : ∀ n ∈ Launch.rbxPrePCs, n ∉ retryPCs) _ st.1 site).elim
  | inRbxBody _ st => exact ((by decide : ∀ n ∈ Launch.rbxBodyPCs, n ∉ retryPCs) _ st.inPCs site).elim
  | atClockEntry _ _ pc _ => rw [pc] at site; contradiction
  | inPrep prep =>
    cases prep with
    | pipes p =>
      cases p with
      | prePipe1 _ _ pcs _ _ _ _ _ _ _ => retry_off pcs
      | inMemset1 _ _ st _ _ _ _ _ | inMemset2 _ _ st _ _ _ _ _ => exact (memsetOff st site).elim
      | inPipe2Pre _ _ _ st _ _ => retry_off st.pc
      | inPipe2Pending _ _ pend _ => obtain ⟨c,_⟩ := pend.call; exact (pwNotSelected on c).elim
      | inPipe2Ret _ _ _ pc _ _ _ _ _ => exact False.elim ((by decide : (0x400117 : BitVec 64).toNat ∉ retryPCs) (by rwa [pc] at site))
      | postPipe which _ _ _ _ _ body => cases which <;> retry_off body.1
    | format f => cases f with | f1 st => retry_off st.inPCs | f2 st => retry_off st.inPCs
    | writeSetup st => retry_off st.inPCs
    | inWritePre _ _ ex => obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ex; retry_off st.pc
    | inWritePending _ ex => obtain ⟨_,_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (pwNotSelected on c).elim
    | inWriteRet _ _ _ pc _ _ _ _ _ _ => exact False.elim ((by decide : (0x400170 : BitVec 64).toNat ∉ retryPCs) (by rwa [pc] at site))
    | postWrite failed st => exact ⟨failed,st⟩
    | wipeClose _ st => retry_off st.inPCs
    | inClosePre _ _ ex => obtain ⟨_,_,_,_,_,st,_⟩ := ex; retry_off st.pc
    | inClosePending _ ex => obtain ⟨_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (pwNotSelected on c).elim
    | inCloseRet _ _ pc _ _ _ => exact False.elim ((by decide : (0x400234 : BitVec 64).toNat ∉ retryPCs) (by rwa [pc] at site))
    | toClock st => retry_off st.inPCs

/-- Neither retry branch can be taken for the measured input-pipe write. -/
theorem noWriteRetry {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x403382 ∨ s.RIP = 0x40339a) (ran : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.RIP ≠ 0x403370 := by
  obtain ⟨failed,st⟩ := retryState inv on (by rcases pc with ip | ip <;> rw [ip] <;> decide)
  rcases pc with ip | ip
  · obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc8_exact_step 4 0xec inv.endpoint.refined.machine on ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) ran
    refine ⟨by unfold KernelTables; rw [ext],?_⟩
    rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
    · simp [condHolds,st.h382 ip] at taken
    · rw [fall]; decide
  · obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc8_exact_step 5 0xd4 inv.endpoint.refined.machine on ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) ran
    refine ⟨by unfold KernelTables; rw [ext],?_⟩
    rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
    · simp [condHolds,st.h39a ip] at taken
    · rw [fall]; decide

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
