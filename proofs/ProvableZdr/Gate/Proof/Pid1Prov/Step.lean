import ProvableZdr.Gate.Proof.Pid1Prov.IncomingCases

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov

abbrev table : Table := gateTable

/-- A selected instruction entering a constrained row preserves the provenance table.
Returns use the actual stack word saved by their callers. -/
theorem incomingStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (lf : CallSetup.LiveFrames h s) (aligned : RetAlignedAt h s)
    (machines : ∀ e ∈ h, MachineInv e.before) (archive : TableArchive table h)
    (readFrame : ReadReturnFrame h s) (killBase : KillReturnBase h s)
    (cleanupFrame : CleanupReturnFrame h s)
    (memsetFrame : MemsetReturnFrame h s) (encoderBase : EncoderReturnBase h s)
    (child : ChildWrapperExclusion s) (pointers : PointerTransferFor gateTable pointerTransferPair h s)
    (ord : s.RIP ∉ CallSetup.syscallPCs) (outside : s.RIP.toNat ∉ wrapperInstructions)
    (outsideSession : s.RIP.toNat ∉ sessionBlock)
    (facts : HoldsAt table h s (ThreadContext.capture s)) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) (incoming : needsSource u.RIP.toNat = true) :
    HoldsAt table (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have source : ReleasePC.reached s.RIP.toNat = true := by
    obtain ⟨rows,listed,_⟩ := facts
    by_cases real : ReleasePC.reached s.RIP.toNat = true
    · exact real
    · change gateTable s.RIP.toNat = some rows at listed
      simp [gateTable,real] at listed
  by_cases pointer : pointerTransferPair s.RIP.toNat u.RIP.toNat = true
  · exact pointers on ord reached pointer step
  by_cases ordinary : ordinaryCase s.RIP.toNat u.RIP.toNat = true
  · simp only [ordinaryCase,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
      bne_iff_ne,List.contains_iff_mem,or_assoc] at ordinary
    rcases ordinary with free | wrapper | inSession | firstDraw | move | retry | session | spill | reload | ptr | childEntry
    · simp [incoming] at free
    · exact (outside wrapper).elim
    · exact (outsideSession inSession).elim
    · exact firstDrawStep inv on firstDraw facts step
    · exact drawArgumentStep inv on (BitVec.eq_of_toNat_eq move) facts step
    · obtain ⟨⟨⟨src,noCall⟩,dst⟩,other⟩ := retry
      exact retryStep inv on src (by simpa using noCall) dst other facts step reached
    · obtain ⟨⟨src,noCall⟩,dst⟩ := session
      exact sessionIngressStep inv on src (by simpa using noCall) dst facts step reached
    · exact sessionSpillStep inv on (spill.1.imp_right BitVec.eq_of_toNat_eq) spill.2 facts step reached
    · exact sessionReloadStep inv on (BitVec.eq_of_toNat_eq reload.1) reload.2 facts step reached
    · exact (pointer (by simp [pointerTransferPair,ptr])).elim
    · exact (child on ord step childEntry).elim
  · have both : retOpcode s.RIP.toNat = true ∧ returnCase s.RIP.toNat u.RIP.toNat = true := by
      cases r : retOpcode s.RIP.toNat <;> cases t : returnCase s.RIP.toNat u.RIP.toNat
      all_goals first | exact ⟨rfl,rfl⟩ | exact (pointer (by simp [pointerTransferPair,outsideCases,source,ordinary,r,t])).elim
    have ret : Pid1Phase.RetSuccessor s := retOpcode_iff.mp both.1
    have top := (CallSetup.gate_ret_step inv.endpoint.refined.machine on ret.1 ret.2.1 ret.2.2 step).1.symm
    have returning := both.2
    simp only [returnCase,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
      BitVec.ofNat_toNat,or_assoc] at returning
    rcases returning with draw | wrapper | panic | retry | read | kill | cleanup | memset | encoder
    · exact getrandomRetStep inv on lf aligned (BitVec.eq_of_toNat_eq draw.1)
        (top.trans (BitVec.eq_of_toNat_eq draw.2)) machines archive step
    · exact sessionWrapperRetStep inv on lf aligned (top ▸ wrapper) machines archive step
    · exact (nonreturningRetExcluded inv on lf aligned ret step (BitVec.eq_of_toNat_eq panic)).elim
    · exact retryMemcpyRetStep inv on lf aligned ret retry archive step
    · exact readWrapperRetStep inv on lf aligned (BitVec.eq_of_toNat_eq read.1) read.2 machines archive readFrame step
    · exact killRetStep inv on lf aligned (BitVec.eq_of_toNat_eq kill.1) (BitVec.eq_of_toNat_eq kill.2) killBase step
    · exact cleanupRetStep inv on lf aligned (BitVec.eq_of_toNat_eq cleanup.1) cleanup.2 cleanupFrame step
    · exact memsetRetStep inv on lf aligned (BitVec.eq_of_toNat_eq memset.1) memset.2 memsetFrame step
    · exact encoderCopyRetStep inv on lf aligned (BitVec.eq_of_toNat_eq encoder.1) encoder.2 encoderBase step

theorem userStep : Census.Prov.Preserves table pointerTransferPair := by
  intro h s w i u es inv on lf aligned machines archive readFrame killBase cleanupFrame memsetFrame encoderBase child pointers ord facts step reached
  by_cases inWrapper : s.RIP.toNat ∈ wrapperInstructions
  · exact wrapperStep inv on inWrapper facts step
  · by_cases inSession : s.RIP.toNat ∈ sessionBlock
    · exact sessionStep inv on inSession facts step
    · cases incoming : needsSource u.RIP.toNat with
      | false => exact landing reached incoming
      | true =>
        exact incomingStep inv on lf aligned machines archive readFrame killBase cleanupFrame memsetFrame encoderBase child pointers
          ord inWrapper inSession facts step reached incoming

theorem drawReturnR13_of_table {h s} (facts : HoldsAt table h s (ThreadContext.capture s))
    (pc : s.RIP = 0x401458) : s.regValue .r13 = 0x447bb8 := by
  obtain ⟨c, member, values, _⟩ := cases_of_table facts
  change c ∈ casesAt s.RIP.toNat at member
  rw [pc] at member
  change c ∈ [{values := drawRegisters}] at member
  obtain rfl := List.mem_singleton.mp member
  change (ThreadContext.capture s).get .r13 = _
  apply BitVec.toNat_inj.mp
  exact exactValue_iff.mp (values (exactValue .r13 (Control.phaseSP+0x1e8))
    (by simp [drawRegisters]))

end ProvableZdr.Gate.Proof.Pid1Prov
