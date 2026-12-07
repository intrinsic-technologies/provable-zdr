import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentScalarWire
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteEntry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameRegs
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRecord
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentDocument
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.RestBeforeWait
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitHistory
import ProvableZdr.Gate.Proof.Machine.Quiet.RestHostControls
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.Pass
import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitchMemory
import ProvableZdr.Gate.Proof.Machine.KernelPc
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FreshCall
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.OrdinaryRun
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.PeerMachine
import ProvableZdr.Gate.Contracts.Cleanup.ScrubMachine
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillRequestTarget
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameEvidence
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFirstScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadLoops
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteChecks

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Source and edge evidence available after the two measured cases of quiet preservation. -/
structure UncoveredTask (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (u : KernelState) (es : List Event) : Prop where
  inv : Invariant installed h s w
  source : SourceFacts h s
  target : MachineInv u
  step : Engine.step P s d = .next u es
  quiet : NoEmission h s d u es
  cut : CutArrival h s d u es w
  prior : QuietCore.PriorQuiet h
  nonempty : h ≠ []
  uncovered : ¬ GateCase.Covered h s d
  parked : d = .schedule pid1 → s.external.current ≠ some pid1
  kernelPc : CurrentKernelPc s
  task : TaskDecision d = true
  unmeasured : ¬ ((∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ CallSetup.syscallPCs) ∨
    ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ (siteAt h s).writes ∧ c.nr = 1)

namespace UncoveredTask
variable {h s w d u es}

/-- REPLACES quietSessionRest_uncovered, the parent instruction entering a wire cut or writing a retained scalar. -/
theorem parentWire (edge : UncoveredTask h s w d u es)
    (running : ∃ i, d = .run i ∧ s.external.current = some pid1) (gate : Control.GateInstruction s)
    (arrives : ¬ outsideWire u.RIP.toNat ∨ (retainsScalar (h ++ [⟨s,d,u,es⟩]) u ∧
      s.RIP ∈ scalarStorePCs ∧ u.external ≠ s.external)) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  obtain ⟨i,rfl,current⟩ := running
  have sel := run_selected current edge.step
  have ordinary : s.RIP ∉ CallSetup.syscallPCs := fun pc => edge.unmeasured (.inl ⟨i,rfl,sel,pc⟩)
  rcases Census.pid1_run_row_or_syscall edge.inv sel edge.step with row | ⟨_, _, _, _, issued⟩
  · have on : Control.selected u := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
    by_cases record : u.RIP = 0x400b5d
    · exact ParentWire.record_entry edge.inv edge.quiet edge.cut on record
    by_cases attest : u.RIP = 0x400d32
    · exact ParentWire.attest_entry edge.inv edge.source edge.step on attest
    by_cases doc : u.RIP = 0x400d56
    · exact ParentWire.document_entry edge.inv edge.source edge.nonempty sel edge.step edge.quiet on doc
    by_cases fail : u.RIP.toNat ∈ ReleasePC.failHeaders
    · exact ParentWire.fail_entry edge.inv edge.source edge.nonempty sel edge.step edge.quiet on fail
    by_cases header : s.RIP = 0x400b6f
    · exact ParentWire.header_entry edge.inv edge.source edge.nonempty sel header edge.step edge.quiet
    by_cases checks : u.RIP.toNat ∈ ReleasePC.readRet :: ReleasePC.readChecks
    · exact ParentWire.read_checks edge.inv edge.source edge.nonempty sel edge.step edge.quiet ordinary on checks
    by_cases write : u.RIP = 0x400160
    · exact ParentWire.write_entry edge.inv edge.source edge.nonempty sel edge.step edge.quiet on write
    by_cases sent : u.RIP = 0x40108a ∧ (s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f)
    · exact ParentWire.public_send_scrub edge.inv edge.source edge.nonempty sel edge.step edge.quiet on sent.1 sent.2
    by_cases failScrub : u.RIP = 0x40108a ∧ s.RIP = 0x401084
    · exact ParentWire.fail_send_scrub edge.inv edge.source edge.nonempty sel edge.step edge.quiet on failScrub.1 failScrub.2
    by_cases scrub : (ReleasePC.recordScrub ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ ReleasePC.recordBack) ∧ u.RIP ≠ 0x40108a
    · have target := ParentWire.scrub_pc edge.inv edge.source sel gate edge.step on scrub.1.1 scrub.1.2
      have from_ := ParentWire.scrub_source edge.inv edge.source sel edge.step on target scrub.2
      exact ParentWire.scrub_inner edge.inv edge.source edge.nonempty sel edge.step edge.quiet on from_ target
    by_cases read : u.RIP = 0x4000c0
    · exact ParentWire.read_entry edge.inv edge.source edge.nonempty sel edge.step edge.quiet on read
    by_cases interior : u.RIP.toNat ∈ ReleasePC.readWrapper.tail ++ ReleasePC.writeWrapper.tail
    · exact ParentWire.wrapper_interior edge.inv edge.source edge.nonempty sel edge.step edge.quiet on interior
    by_cases outside : outsideWire u.RIP.toNat
    · rcases arrives with bad | ⟨_,pc,_⟩
      · exact (bad outside).elim
      · exact ParentWire.Scalar.wire edge.inv edge.source edge.nonempty sel edge.step edge.quiet on outside pc
    rcases ParentWire.remaining_cut outside record attest doc fail checks read write interior scrub with
      loops | frames | returned | first
    · have loops' : u.RIP.toNat ∈ [ReleasePC.headerLoop, ReleasePC.headerRead,
          ReleasePC.bodyLoop, ReleasePC.bodyRead] := loops
      exact ParentWire.read_loops edge.inv edge.source edge.nonempty sel edge.step edge.quiet ordinary on loops'
    · exact ParentWire.frame_call edge.inv edge.source edge.nonempty sel edge.step edge.quiet edge.cut on frames
    · exact ParentWire.write_checks edge.inv edge.source edge.nonempty sel edge.step edge.quiet ordinary on returned
    · exact ParentWire.first_scrub edge.inv edge.source edge.nonempty sel edge.step edge.quiet on first
        (fun from_ => sent ⟨first, from_⟩) (fun from_ => failScrub ⟨first, from_⟩)
  · exact (ordinary issued.site).elim

/-- REPLACES quietSessionRest_uncovered, machine control for a parent run or peer reply. -/
theorem machineControl (edge : UncoveredTask h s w d u es)
    (unscheduled : ∀ tid, d ≠ .schedule tid) (ownRun : ∀ i, d = .run i → s.external.current = some pid1)
    (peerCall : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1)
    (noRetry : ∀ tid a, d ≠ .resume tid a) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  cases d with
  | reply a =>
    exact Uncovered.peer_reply_machine edge.inv edge.source edge.target
      (Uncovered.peer_reply_off edge.source edge.step peerCall) edge.step edge.cut
  | run i =>
    have sel := run_selected (ownRun i rfl) edge.step
    by_cases terminal : s.RIP = 0x4000a7
    · obtain ⟨_,_,_,_,ran,_⟩ := Cleanup.terminal_scrub_iteration edge.inv sel terminal i
      obtain ⟨_,rfl⟩ := Step.Result.next.inj (edge.step.symm.trans ran)
      exact Cleanup.terminal_scrub_machine edge.inv sel terminal i edge.step
    · have ordinary : s.RIP ∉ CallSetup.syscallPCs := fun site =>
        edge.unmeasured (.inl ⟨i,rfl,sel,site⟩)
      rcases edge.inv.endpoint.refined.machine.control sel with gate | live
      · by_cases call : ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat
        · exact Uncovered.fresh_call_machine edge.inv edge.source edge.target sel edge.step edge.cut call
        · exact Uncovered.ordinary_run_machine edge.inv edge.source edge.target sel gate edge.step
            edge.cut ordinary terminal call
      · exact Uncovered.certified_run_machine edge.inv edge.source edge.target sel live edge.step edge.cut
  | schedule t => exact (unscheduled t rfl).elim
  | resume t a => exact (noRetry t a rfl).elim
  | network _ _ | externalPipeEnd _ | reapExternal _ | trigger _ _ => exact Bool.noConfusion edge.task

/-- REPLACES quietSessionRest_uncovered, switch-in controls after an engine readiness gap in the archive. -/
theorem engineControl (edge : UncoveredTask h s w d u es)
    (sw : SwitchIn s d) (sel : Control.selected u) (gap : EngineCoreGap h) :
    VM.ProcessorReady u ∧ VM.SyscallSetup u := by
  exact Processor.scheduleReady Processor.generatedPass edge.inv edge.source (sw.1 ▸ edge.step)

/-- REPLACES quietSessionRest_uncovered, the kill context at a selected parent instruction's successor. -/
theorem parentKill (edge : UncoveredTask h s w d u es)
    (instruction : CallSetup.parentInstruction ⟨s,d,u,es⟩ ≠ none)
    (gate : Control.GateInstruction s) (sel : Control.selected u) :
    KillCtx (h ++ [⟨s,d,u,es⟩]) u (Machine.ThreadContext.capture u) :=
  ParentKill.ctx edge.inv edge.source edge.target edge.step instruction sel

/-- REPLACES quietSessionRest_uncovered, the child code window after a failed wait for an absent child. -/
theorem failedWaitWindow (edge : UncoveredTask h s w d u es)
    (instruction : CallSetup.parentInstruction ⟨s,d,u,es⟩ ≠ none)
    (gate : Control.GateInstruction s) (sel : Control.selected u)
    (tid : Tid) (tracked : outstandingChild h = some tid) (gone : s.external.task? tid = none)
    (failed : Sub.MTruncate.FailedOn h tid) : ChildWindow u.RIP.toNat := by
  obtain ⟨p,mem,on,_⟩ := WaitAfter.step edge.inv edge.source failed
    (WaitAfter.history edge.inv edge.source tracked failed) edge.step (Sub.Kept.here_capture sel)
  exact WaitAfter.span_window mem on

/-- REPLACES quietSessionRest_uncovered, the saved parent instruction across a parked reply. -/
theorem parkedGuard (edge : UncoveredTask h s w d u es) (sw : SwitchIn s d) (sel : Control.selected u)
    (old : KernelState) (saved : CapturedGateAt h s u old)
    (changed : ParkedReplyChange h old (Machine.ThreadContext.capture u)) : SwitchInLocation u := by
  exact (no_parked_reply_change edge.inv edge.source changed).elim

end UncoveredTask
end ProvableZdr.Gate.Proof.QuietRest
