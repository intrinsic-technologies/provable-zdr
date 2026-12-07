import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.IssuePipe
import ProvableZdr.Gate.Proof.Pid1Prov.IssueWireRead
import ProvableZdr.Gate.Proof.Pid1Prov.LocalBufferRows
import ProvableZdr.Gate.Proof.Pid1Prov.ReadArguments
import ProvableZdr.Gate.Proof.Pid1Prov.MarkerRead

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

theorem protectedAtIssue {h s w u i es}
    (inv : Invariant installed h s w) (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    ProtectedByStack (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) h := by
  have stack := (issueMemory inv on site step).1
  intro a byte
  rcases byte with ⟨f,member,j,small,atByte⟩ | ⟨_,saved⟩
  · exact Or.inl ⟨f,stack ▸ member,j,small,atByte⟩
  · exact Or.inr saved

theorem sourceFrameArchive {h s} (src : SourceFacts h s) : FrameArchive h :=
  fun _ _ _ eq => ⟨(src.past eq).1.1,(src.past eq).1.2.liveFrames,(src.past eq).1.2.stack.toSS⟩

theorem writeBoundsFromInputs {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es)
    (inputs : let Q := Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])
      HoldsAt gateTable h s (ThreadContext.capture s) ∧ CopyBounds Q u.external
        (Engine.syscallNumber (ThreadContext.capture s)).toNat (Engine.syscallArguments (ThreadContext.capture s))) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  obtain ⟨t,e,found,pending,result,_⟩ := issueWriteBounds_of_table inv on site inputs.1
    ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.protected_limit)
      (protectedAtIssue inv on site step)) inputs.2 step
  exact ⟨t,e,found,pending,result⟩

/-- At all three pipe2 callers, the pending entry's eight output bytes miss the
return slots and R12 save for the actual history after this instruction. -/
theorem writeBounds_pipe2 {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400115)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400115 : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  exact issueSourceInputs_pipe2 inv src.extra.transfers src.prefixMachine
    (sourceFrameArchive src) on pc (prepInv_of_source inv src) (protectedAtIssue inv on site step) u.external

/-- Both wire reads, including short reads and retries, install a pending
entry with write bounds for the resulting history. -/
theorem writeBounds_wireRead {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : wireReadCaller h) (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x4000ce : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  exact issueSourceInputs_wireRead inv src.extra.transfers src.prefixMachine
    (sourceFrameArchive src) on pc caller (protectedAtIssue inv on site step) u.external

theorem atTopCaller {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) :
    ∃ pre v, Invariant installed pre f.edge.before v ∧ SourceFacts pre f.edge.before ∧
      Control.selected f.edge.before := by
  obtain ⟨_,shape⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨pre,_,split,_,_,_⟩ := callStack_interval (above := []) shape
  obtain ⟨v,atPre⟩ := inv.prefix pre.length f.edge (by simp [split])
  obtain ⟨_,_,_,sel,_,_⟩ := callStack_origin (List.mem_of_head? head)
  exact ⟨pre,v,by simpa [split] using atPre,
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal ProvableZdr.Gate.Proof.Pid1Prov.earlierSource) src split,sel⟩

/-- The relative cleanup sleep can write sixteen bytes at 0x44dfc8 on
interruption. Absolute sleeps and every retry satisfy the same issue bound. -/
theorem writeBounds_sleep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400349)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400349 : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  apply issueSourceInputs_sleep inv src.extra.transfers src.prefixMachine on pc
  intro f head caller j small
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
  have localReg := sleepLocal prior before (Control.activeContext sel.1 sel.2)
    (by change f.edge.before.RIP.toNat ∈ _; rw [caller]; decide)
  change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 0x18 at localReg
  obtain ⟨g,stack,gs,fs,sp⟩ := cleanupCallerFrames inv src.extra.transfers (sourceFrameArchive src) head
    (by rw [caller]; decide) (by rw [caller]; decide) (by rw [caller]; decide +kernel)
  rw [localReg,sp]
  apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
    (lo := 0x44dfc8) (bases := [0x44dfa8,0x44dff8]) (protectedAtIssue inv on site step) _ _ small
  · simp only [stack,List.map_cons,List.map_nil,fs,gs]; rfl
  · decide

/-- Fixed-size reads into the heartbeat byte, the marker EOF byte, the child-status byte, and the
discard array. The largest write ends below the phase's saved R12 word. -/
theorem writeBounds_fixedRead {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [0x4005ab,0x400a4b,0x4038d7,0x403954])
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x4000ce : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  have table := issueTable_of_parent inv src.extra.transfers src.prefixMachine on site (pc ▸ by decide)
  have row := (syscall_registers_of_table table site).1.row
  have check : ∀ r ∈ Coverage.syscallRows, r.1 = 0x4000ce → r.2 = 0 := by decide +kernel
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 0 :=
    check _ row (by change s.RIP.toNat = 0x4000ce; rw [pc]; rfl)
  refine ⟨table,?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
  have vis := Control.activeContext sel.1 sel.2
  have cover := protectedAtIssue inv on site step
  have archive := sourceFrameArchive src
  rcases List.mem_cons.mp which with heartbeat | others
  · have buf := heartbeatLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [heartbeat]; decide)
    change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 7 at buf
    obtain ⟨pre,v,atRead,earlier,history,readSel,aligned,stack⟩ :=
      (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
        inv src.extra.transfers archive head
    obtain ⟨g,tail,shape,outer⟩ := heartbeatCaller_of_rows checkedRootRows checkedRootContinuations
      atRead earlier history readSel heartbeat
    have outerHead : (callStack pre).head? = some g := by rw [shape]; rfl
    obtain ⟨b,rest,gs,bs,_⟩ := mainCallerFrames atRead earlier history outerHead (by rw [outer]; decide)
    change AlignedAtSpec (FrameTable.frameOf f.edge.before.RIP.toNat) _ _ at aligned
    have spec : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xffffffffffffffe8 .shared := by rw [heartbeat]; decide +kernel
    rw [spec] at aligned
    obtain ⟨g',_,other,sp,_,_,_,_⟩ := aligned
    obtain ⟨rfl,_⟩ := List.cons.inj (other.symm.trans shape)
    change f.edge.before.regValue .rsp = _ at sp
    rw [gs] at sp
    have fs : f.slot = 0x44bf78 := by change f.edge.before.regValue .rsp - 8 = _; rw [sp]; rfl
    rw [heartbeat] at ptr len
    change _ = f.edge.before.regValue .r14 at ptr
    change _ = 1 at len
    rw [ptr,len,buf,sp]
    refine ⟨by decide,?_⟩
    intro j small
    apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
      (n := 1) (lo := 0x44bf87) (bases := [0x44bf78,0x44bf98,0x44bff8]) cover _ _ small
    · simp only [stack,rest,List.map_cons,List.map_nil,fs,gs,bs]; rfl
    · decide
  rcases List.mem_cons.mp others with eof | phase
  · have buf := markerEofLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [eof]; decide)
    change f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 8 at buf
    obtain ⟨g,stack,fs,gs,sp⟩ :=
      mainCallerFrames
        inv src.extra.transfers archive head (by rw [eof]; decide)
    rw [eof] at ptr len
    change _ = f.edge.before.regValue .rbx at ptr
    change _ = 1 at len
    rw [ptr,len,buf,sp]
    refine ⟨by decide,?_⟩
    intro j small
    apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
      (n := 1) (lo := 0x44bfa8) (bases := [0x44bf98,0x44bff8]) cover _ _ small
    · simp only [stack,List.map_cons,List.map_nil,fs,gs]; rfl
    · decide
  · have sites : ∀ n ∈ [0x4038d7,0x403954], 0x4011b1 ≤ n ∧ n ≤ 0x4057e4 ∧
        FrameTable.frameOf n = .rel 0xfffffffffffff9d8 .phase ∧ readBufferReg n = .r13 := by decide +kernel
    obtain ⟨lo,hi,frame,reg⟩ := sites _ phase
    have fixed : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP :=
      BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _ vis (.inl ⟨lo,hi⟩))
    have slot : f.slot = BitVec.ofNat 64 (Control.phaseSP-8) := by
      change f.edge.before.regValue .rsp - 8 = _
      rw [fixed]; rfl
    have bounds : f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 ∧
        (Engine.syscallArguments (ThreadContext.capture s)).arg3.toNat ≤ 1024 := by
      rcases List.mem_cons.mp phase with status | discard
      · exact ⟨statusLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [status]; decide),
          by rw [len,status]; change 1 ≤ 1024; decide⟩
      · have here := List.mem_singleton.mp discard
        exact ⟨discardLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [here]; decide),
          by rw [len,here]; change 1024 ≤ 1024; decide⟩
    rw [ptr,reg,bounds.1,fixed]
    change 0x447bb0 + _ ≤ 2^64 ∧ ∀ j < _, ¬ Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩]) (0x447bb0+j)
    have bound := bounds.2
    exact ⟨by omega,fun j small => phaseLocal_clear inv src.extra.transfers archive cover head frame slot
      (by change 0x4479d0 ≤ _; omega) (by omega)⟩

/-- Each partial marker read writes a suffix of the original sixteen-byte
allocation; the CALL and gate_main return words are outside that interval. -/
theorem writeBounds_markerRead {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x4009e9)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x4000ce : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  have table := issueTable_of_parent inv src.extra.transfers src.prefixMachine on site (pc ▸ by decide)
  have row := (syscall_registers_of_table table site).1.row
  have check : ∀ r ∈ Coverage.syscallRows, r.1 = 0x4000ce → r.2 = 0 := by decide +kernel
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 0 :=
    check _ row (by change s.RIP.toNat = 0x4000ce; rw [pc]; rfl)
  refine ⟨table,?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
  obtain ⟨limit,endOfBuffer⟩ := markerReadExtent prior before (Control.activeContext sel.1 sel.2) which
  obtain ⟨g,stack,fs,gs,sp⟩ := mainCallerFrames inv src.extra.transfers (sourceFrameArchive src) head (by rw [which]; decide)
  rw [which] at ptr len
  change _ = f.edge.before.regValue .r15 at ptr
  change _ = f.edge.before.regValue .rbx at len
  change (f.edge.before.regValue .rbx).toNat ≤ 16 at limit
  change f.edge.before.regValue .r15 + f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 32 at endOfBuffer
  rw [sp] at endOfBuffer
  have shifted := congrArg (fun word => word - f.edge.before.regValue .rbx) endOfBuffer
  simp only [BitVec.add_sub_cancel] at shifted
  have p := congrArg BitVec.toNat shifted
  change (f.edge.before.regValue .r15).toNat = ((0x44bfc0 : BitVec 64) - f.edge.before.regValue .rbx).toNat at p
  rw [BitVec.toNat_sub_of_le (by change (f.edge.before.regValue .rbx).toNat ≤ 0x44bfc0; omega)] at p
  change _ = 0x44bfc0 - _ at p
  rw [ptr,len]
  refine ⟨by omega,?_⟩
  intro j small
  apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
    (bases := [0x44bf98,0x44bff8]) (protectedAtIssue inv on site step) _ _ small
  · simp only [stack,List.map_cons,List.map_nil,fs,gs]; rfl
  · intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end ProvableZdr.Gate.Proof.Pid1Prov
