import ProvableZdr.Gate.Proof.Machine.Cut.Visible
import ProvableZdr.Gate.Proof.Machine.Cut.Covered
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Machine.KernelPc
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Kpc

/-! # The program-counter fields of `CutsRest` across a quiet accepted decision

The five fields `record`, `serving`, `send`, `paused` and `createOpen` (`PcFields`) at the target
`u` of a quiet accepted decision, from the source `Invariant`:

* away from the cut PCs (`CutPc u.RIP = false`) they say nothing (`PcFields.off`);
* on a covered decision the contract's successor cut gives them (`cuts_of_covered`);
* with PID 1 not current at `u` they say nothing (`PcFields.not_current`);
* on an idle edge into a selected PID 1 at a cut PC, the visible context was already there
  (`idle_visible_before`: a cut PC is no `SYSCALL` return), it carries `PcCut` (`pcCut_visible_of` with the census from coverage),
  one more idle edge keeps it (`pcCut_idle_quiet`, `pcCut_idle` without the target invariant: the
  cursor is the source's), and `pcFields_of_pcCut` reads the fields off it.

* PID 1 current but not selected waits at the kernel's `SYSCALL` entry (`CurrentKernelPc`), no cut
  PC.

`pcFields_rest` takes the remaining case as a hypothesis: an uncovered instruction of PID 1 into
a cut PC at which PID 1 is selected. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The five program-counter fields of `CutsRest`. -/
structure PcFields (h : List Edge) (u : KernelState) (w : Cursor) : Prop where
  record : AtRecord u → RecordMemory u (rxAt installed h) (monAt installed h).session.phase w.ready w.next
  serving : u.external.current = some pid1 →
    u.RIP.toNat ∈ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] →
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt u k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt u 0x5510d0 (littleBytes 8 w.next)
  send : u.external.current = some pid1 → u.RIP.toNat ∈ ReleasePC.frameWrites →
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt u 0x5510e1 f.encode ∧ u.regValue .rdx = BitVec.ofNat 64 f.encode.size
  paused : u.external.current = some pid1 → u.RIP.toNat = ReleasePC.pause →
    ∀ off < 0x14c728, bytesAt u (0x408000 + off) (octets [0])
  createOpen : CreateOpenCut installed h u

theorem PcFields.of_cuts {h u w} (c : MachineCuts installed h u w) : PcFields h u w :=
  ⟨c.record, c.serving, c.send, c.paused, c.createOpen⟩

/-- Away from the cut PCs the five fields say nothing. -/
theorem PcFields.off {h u w} (off : CutPc u.RIP = false) : PcFields h u w := by
  simp only [CutPc, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.contains_eq_mem,
    decide_eq_false_iff_not] at off
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := off
  exact ⟨fun r => (a r.2.2).elim, fun _ pc => (b pc).elim, fun _ pc => (c pc).elim,
    fun _ pc => (d pc).elim, fun _ pc => (e pc).elim⟩

/-- With PID 1 not current the five fields say nothing. -/
theorem PcFields.not_current {h u w} (cur : u.external.current ≠ some pid1) : PcFields h u w :=
  ⟨fun r => (cur r.1).elim, fun c => (cur c).elim, fun c => (cur c).elim, fun c => (cur c).elim,
    fun sel => (cur sel.1).elim⟩

/-- `pcCut_idle` without the target invariant: the cursor is the source's. -/
theorem pcCut_idle_quiet {g x w ctx} (mi : MachineInv x.before)
    (pk : PrefixData x.before.external) (noKvm : NoKvmDevice x.before.external)
    (step : Engine.step P x.before x.decision = .next x.after x.events)
    (idle : parentInstruction x = none) (shown : Control.scrubContext x.before = some ctx)
    (old : PcCut g w x.before ctx) : PcCut (g ++ [x]) w x.after ctx := by
  have idle' : parentInstruction ⟨x.before, x.decision, x.after, x.events⟩ = none := idle
  have kept : BssKept x.before x.after :=
    BssKept.of_avoid (idle_avoid pk noKvm mi step idle' shown).1 pk
  have peer := visible_peer shown
  have sess := monAt_session_peer (g := g) peer
  refine ⟨fun pc => ?_, fun pc => ?_, fun pc => ?_, fun pc => ?_, fun pc => ?_⟩
  · rw [sess]
    exact kept.record (sk_peer peer) (loadKeys_peer peer) (old.record pc)
  · obtain ⟨k, hk, keys, r, lt, b⟩ := old.serving pc
    exact ⟨k, (hasKeys_peer peer).2 hk, kept.keys keys, r, lt,
      kept.bytes (by omega) (by rw [Crypto.littleBytes_size]; omega)
        (by rw [Crypto.littleBytes_size]; omega) b⟩
  · obtain ⟨f, n, ph, b, rdx, sz⟩ := old.send pc
    exact ⟨f, n, by rw [sess]; exact ph,
      kept.bytes (by omega) (by omega) (by rw [wire_size]; omega) b, rdx, sz⟩
  · intro off lt
    exact kept.bytes (by omega) (by rw [octets_one_size]; omega) (by rw [octets_one_size]; omega)
      (old.paused pc off lt)
  · rw [sess]; exact old.createOpen pc

/-- An idle edge into a selected PID 1 at a cut PC keeps the five fields. -/
theorem pcFields_idle_selected {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (idle : parentInstruction ⟨s, d, u, es⟩ = none)
    (sel : Control.selected u) (cut : CutPc u.RIP = true) :
    PcFields (h ++ [Edge.mk s d u es]) u w := by
  have shownU : Control.scrubContext u = some (Machine.ThreadContext.capture u) :=
    Control.activeContext sel.1 sel.2
  have away : ∀ p ∈ syscallPCs, (Machine.ThreadContext.capture u).RIP ≠ BitVec.add p 2 := by
    intro p mem eq
    have off := cutPc_away p mem
    rw [← eq] at off
    change CutPc u.RIP = false at off
    rw [cut] at off
    cases off
  have shownS := idle_visible_before inv mi step idle away shownU
  have census : Pid1Phase.Pid1RunCensus :=
    ProvableZdr.Gate.Proof.Census.run_census_of_coverage Coverage.gateTransferCoverage_local
      ProvableZdr.Gate.Proof.Receive.pid1VisibleKept_closed (fun inv' => reached_machineInv inv')
  have pcS := pcCut_visible_of census (fun inv' => reached_machineInv inv')
    (fun inv' => ⟨inv'.extra.prefixData (reached_machineInv inv'), inv'.extra.noKvmDevice⟩) inv shownS
  have pk := inv.extra.prefixData mi
  have pcU := pcCut_idle_quiet (x := Edge.mk s d u es) mi pk inv.extra.noKvmDevice step idle shownS pcS
  obtain ⟨task, found, user⟩ := selected_user sel
  have f := pcFields_of_pcCut pcU shownU (fun _ t ht => by rw [found] at ht; cases ht; exact user)
  exact ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩

/-- The kernel's `SYSCALL` entry is no cut PC. -/
theorem cutPc_syscallEntry : CutPc Machine.syscallEntry = false := by decide

/-- The five fields at the target of every quiet accepted decision, given them on an uncovered
instruction of PID 1 into a cut PC at which PID 1 is selected. PID 1 current but not selected
waits at the kernel's `SYSCALL` entry (`CurrentKernelPc`), which is no cut PC. -/
theorem pcFields_rest {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (residue : ¬ GateCase.Covered h s d → CutPc u.RIP = true → Control.selected u →
      parentInstruction ⟨s, d, u, es⟩ ≠ none → PcFields (h ++ [Edge.mk s d u es]) u w) :
    PcFields (h ++ [Edge.mk s d u es]) u w := by
  cases cp : CutPc u.RIP with
  | false => exact PcFields.off cp
  | true =>
    by_cases cov : GateCase.Covered h s d
    · exact PcFields.of_cuts (cuts_of_covered inv step cov)
    by_cases cur : u.external.current = some pid1
    · have census : Pid1Phase.Pid1RunCensus :=
        ProvableZdr.Gate.Proof.Census.run_census_of_coverage Coverage.gateTransferCoverage_local
          ProvableZdr.Gate.Proof.Receive.pid1VisibleKept_closed (fun inv' => reached_machineInv inv')
      have kpc := QuietPid1.kernelPc_step_of census inv mi
        (QuietPid1.current_kernel_pc_of census (fun inv' => reached_machineInv inv') inv) step cur
      rcases kpc with sel | ⟨_, _, _, _, rip⟩
      · cases pi : parentInstruction ⟨s, d, u, es⟩ with
        | some p => exact residue cov cp sel (by rw [pi]; simp)
        | none => exact pcFields_idle_selected inv mi step pi sel cp
      · rw [rip, cutPc_syscallEntry] at cp
        cases cp
    · exact PcFields.not_current cur

end ProvableZdr.Gate.Proof.Cut
