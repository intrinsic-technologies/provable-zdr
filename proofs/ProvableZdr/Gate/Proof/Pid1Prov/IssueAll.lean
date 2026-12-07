import ProvableZdr.Gate.Census.Prov.DrawSteps
import ProvableZdr.Gate.Proof.Pid1Prov.IssueAttest
import ProvableZdr.Gate.Proof.Pid1Prov.IssueChild
import ProvableZdr.Gate.Proof.Pid1Prov.OutputRead

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls X86Proofs X86.UserProcess CallSetup Census Census.Prov

/-- The two possible output destinations use different address ranges:
the local discard array or a bounded part of the record buffer. -/
theorem writeBounds_outputRead {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x405781)
    (spill : ∀ {pre t v}, Invariant installed pre t v → SourceFacts pre t → Control.selected t →
      t.RIP = 0x405753 → memLoad t.external 0x447b98 64 = 0x5510f1)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x4000ce : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  have table := issueTable_of_parent inv src.extra.transfers src.prefixMachine on site (pc ▸ by decide)
  have check : ∀ r ∈ Coverage.syscallRows, r.1 = 0x4000ce → r.2 = 0 := by decide +kernel
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 0 :=
    check _ (syscall_registers_of_table table site).1.row (by change s.RIP.toNat = 0x4000ce; rw [pc]; rfl)
  refine ⟨table,?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
  have bounds := outputReadExtent_of_spill spill prior before (Control.activeContext sel.1 sel.2) which
  rw [which] at ptr len
  change _ = f.edge.before.regValue .rbp at ptr
  change _ = f.edge.before.regValue .r13 at len
  rw [ptr,len]
  change OutputExtent (f.edge.before.regValue .rbp) (f.edge.before.regValue .r13) at bounds
  have cover := protectedAtIssue inv on site step
  have spec : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xfffffffffffff9d8 .phase := by rw [which]; decide +kernel
  have slot := (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.phaseCaller_slot)
    inv src.extra.transfers (sourceFrameArchive src) head spec
  rcases bounds with ⟨p,n⟩ | ⟨lo,hi⟩
  · rw [p,n]
    refine ⟨by decide,?_⟩
    intro j small
    exact phaseLocal_clear inv src.extra.transfers (sourceFrameArchive src) cover head spec slot
      (by change 0x4479d0 ≤ 0x447bb0+j; omega) (by change j < 1024 at small; change 0x447bb0+j < 0x447fc8; omega)
  · refine ⟨by omega,?_⟩
    intro j small
    obtain ⟨g,m,b,stack,gs,ms,bs⟩ := phaseSlots_of_rows checkedRootRows checkedRootContinuations inv src.extra.transfers
      (sourceFrameArchive src) head spec
    apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
      (bases := [0x4479c8,0x447ff8,0x44bf98,0x44bff8]) cover _ _ small
    · simp only [stack,List.map_cons,List.map_nil,slot,gs,ms,bs]; rfl
    · intro k mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exhaustive issue classification for the release. The remaining operand
premises are table membership at the draw CALL, the NSM response word and the output spill. -/
theorem pid1WriteBounds_of_operands {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (policy : Coverage.Pid1CallRegisters s.RIP (Engine.syscallNumber (ThreadContext.capture s)).toNat
      (Engine.syscallArguments (ThreadContext.capture s)))
    (drawTable : ∀ {pre t v}, Invariant installed pre t v → SourceFacts pre t → Control.selected t →
      t.RIP = 0x401453 → HoldsAt gateTable pre t (ThreadContext.capture t))
    (response : s.RIP = 0x4000f6 → ∀ sp, s.external.space? ⟨0⟩ = some sp →
      littleEndianAt ((List.range 32).map (fun j => sp.readByte s.external.backing (0x447a50+j))) 16 8 = 0x44e040)
    (spill : ∀ {pre t v}, Invariant installed pre t v → SourceFacts pre t → Control.selected t →
      t.RIP = 0x405753 → memLoad t.external 0x447b98 64 = 0x5510f1)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have allSites : ∀ n ∈ syscallPCs.map BitVec.toNat, n ∈ nonwritingIssues ∨ n = 0x400328 ∨ n = 0x400270 ∨
      n ∈ quietChildSites ∨ n ∈ [0x400136,0x400255,0x400367] ∨ n = 0x400115 ∨ n = 0x400349 ∨
      n = 0x400155 ∨ n = 0x4000f6 ∨ n = 0x4000ce := by decide +kernel
  have checked (ok : checkedIssue h s) := writeBounds_checkedIssue inv src.extra.transfers src.prefixMachine
    (sourceFrameArchive src) on site ok (protectedAtIssue inv on site step) step
  rcases allSites _ (List.mem_map_of_mem site) with quiet | clock | wait | child | no | pipe | sleep | random | ioctl | read
  · exact checked (.inl quiet)
  · exact checked (.inr (.inl (BitVec.toNat_inj.mp clock)))
  · exact checked (.inr (.inr (.inr (BitVec.toNat_inj.mp wait))))
  · exact writeBounds_quietChild inv src on site child step
  · exact (forbiddenChild_of_registers (s := s) policy no).elim
  · exact writeBounds_pipe2 inv src on (BitVec.toNat_inj.mp pipe) step
  · exact writeBounds_sleep inv src on (BitVec.toNat_inj.mp sleep) step
  · exact writeBounds_random_of_draw (fun prior source sel pc =>
      drawArgument_of_table (drawTable prior source sel pc) pc) inv src on (BitVec.toNat_inj.mp random) step
  · have pc : s.RIP = 0x4000f6 := BitVec.toNat_inj.mp ioctl
    exact writeBounds_ioctl_of_response inv src on pc (response pc) step
  · have pc : s.RIP = 0x4000ce := BitVec.toNat_inj.mp read
    obtain ⟨f,head,calls,_,_⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
    have callers : ∀ n ∈ gateDirectSources 0x4000c0,
        n ∈ [ReleasePC.headerRead,ReleasePC.bodyRead] ∨ n ∈ [0x4005ab,0x400a4b,0x4038d7,0x403954] ∨
        n = 0x4009e9 ∨ n = 0x405781 := by decide +kernel
    rcases callers _ calls with wire | fixedSize | marker | output
    · exact writeBounds_wireRead inv src on pc ⟨f,head,wire⟩ step
    · exact writeBounds_fixedRead inv src on pc ⟨f,head,fixedSize⟩ step
    · exact writeBounds_markerRead inv src on pc ⟨f,head,marker⟩ step
    · exact writeBounds_outputRead inv src on pc ⟨f,head,output⟩ spill step

end ProvableZdr.Gate.Proof.Pid1Prov
