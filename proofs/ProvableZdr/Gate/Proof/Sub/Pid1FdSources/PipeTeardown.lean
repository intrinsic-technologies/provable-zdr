import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeConfinement

/-! # PID 1 has no pipe descriptors at REP or on completion of its six-word scan -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def endPCs := 0x400eb5 :: Scan.Program.exits.map Prod.fst

private theorem no_pipe_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w n}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (atEnd : s.RIP.toNat ∈ endPCs) (words : s.RIP.toNat ≠ 0x400eb5 → Scan.Cleared s 6) :
    ModelOpen.NoPipeAt (pid1FdLedger h) n := by
  apply Classical.byContradiction
  intro live
  have clean := before_wipe inv src on ((show ∀ n ∈ endPCs, n ∉ 0x4000a7 :: ReleasePC.pauseLoop by decide +kernel) _ atEnd)
  obtain ⟨which,writer,small,preparing | scanning | closing⟩ := confined_of_agreement agree bss inv src clean live
  · obtain ⟨p,m,pos⟩ := preparing.1 _ (here_capture on)
    have off : endPCs.all (fun n => (region which writer).spans.all (fun p => !p.has n)) = true := by
      cases which <;> cases writer <;> decide +kernel
    have miss := List.all_eq_true.mp (List.all_eq_true.mp off _ atEnd) _ m
    have hit : p.has s.RIP.toNat = true := has_of_on pos
    simp [hit] at miss
  · apply Scan.word_live small scanning.2
    apply words
    intro rep
    obtain ⟨p,m,pos⟩ := scanning.1 _ (here_capture on)
    have off : Scan.region.spans.all (fun p => !p.has 0x400eb5) = true := by decide
    have hit : p.has s.RIP.toNat = true := has_of_on pos
    rw [rep] at hit
    have miss := List.all_eq_true.mp off _ m
    simp [hit] at miss
  · obtain ⟨p,pc,_⟩ := closing _ (here_capture on)
    have off : ∀ p : PipeClosing.Point, p.pc.toNat ∉ endPCs := by intro p; cases p <;> decide
    exact off p (pc ▸ atEnd)

theorem noPipe_at_rep_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x400eb5) (n : Nat) : ModelOpen.NoPipeAt (pid1FdLedger h) n :=
  no_pipe_of_agreement agree bss inv src on (pc ▸ List.mem_cons_self) (fun miss => (miss pc).elim)

/-- The scan's source facts suffice to exclude every pipe at its destination. -/
theorem noPipesAfterScan_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (exited : (s.RIP.toNat,u.RIP.toNat) ∈ Scan.Program.exits) : NoGatePipes u := by
  have cleared := (Scan.Program.cleared_on_exit bss inv src on run exited).1
  have atEnd : s.RIP.toNat ∈ endPCs := List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.fst) exited)
  have agrees := agrees_step inv src.machine run (by rintro _ (⟨_,bad⟩ | ⟨_,_,bad⟩) <;> cases bad)
    (agree inv src)
  rw [pid1FdLedger_snoc_other (e := ⟨s,.run i,u,es⟩) rfl] at agrees
  intro n f got p
  have empty := no_pipe_of_agreement (n := n) agree bss inv src on atEnd (fun _ => cleared)
  have actual := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.noPipe_state) agrees empty
  exact actual f p ((kernelDescriptorFile?_eq ..).trans got)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
