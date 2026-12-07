import ProvableZdr.Gate.Proof.Pid1Prov.Sleep
import ProvableZdr.Gate.Proof.Pid1Prov.Clock
import ProvableZdr.Gate.Proof.Pid1Prov.WaitStatus
import ProvableZdr.Gate.Census.Prov.CleanupFrames
import ProvableZdr.Gate.Census.Prov.RootCheck

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

/-- An upper bound on the bytes a caller protects at this issue. The save
area of the phase (six words from `0x447fc8`) can be included even when
there is no active phase invocation. -/
def ProtectedByStack (Q : Nat → Prop) (h : List Edge) : Prop :=
  ∀ a, Q a → (∃ f ∈ callStack h, ∃ j < 8, a = (f.slot+BitVec.ofNat 64 j).toNat) ∨
    ∃ j < 48, a = 0x447fc8+j

private theorem protected_limit {Q h} (cover : ProtectedByStack Q h) : ¬ ∀ a, Q a := by
  intro allBytes
  rcases cover _ (allBytes (2^64)) with ⟨f,_,j,_,eq⟩ | ⟨j,hj,eq⟩
  · have bound := (f.slot+BitVec.ofNat 64 j).isLt; omega
  · omega

/-- For a direct caller in the phase body, every byte of an ordinary phase
local below the save area misses the complete live stack. -/
theorem phaseLocal_clear {h s w f Q} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (cover : ProtectedByStack Q h) (top : (callStack h).head? = some f)
    (body : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xfffffffffffff9d8 .phase)
    (slot : f.slot = BitVec.ofNat 64 (Control.phaseSP-8)) {addr}
    (low : Control.phaseSP ≤ addr) (high : addr < 0x447fc8) : ¬ Q addr := by
  obtain ⟨phase,record,boot,stack,ph,main,root⟩ :=
    phaseSlots_of_rows checkedRootRows checkedRootContinuations inv past archive top body
  intro protectedByte
  rcases cover _ protectedByte with ⟨frame,member,j,hj,eq⟩ | ⟨j,hj,eq⟩
  · have byte {k : Nat} (kbound : k+8 ≤ 2^64) (atSlot : frame.slot = BitVec.ofNat 64 k) : addr = k+j := by
      rw [eq,atSlot,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2^64 by omega),Nat.mod_eq_of_lt (show j < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    simp only [stack,List.mem_cons,List.not_mem_nil,or_false] at member
    change 0x4479d0 ≤ addr at low
    rcases member with rfl | rfl | rfl | rfl
    · have := byte (k := 0x4479c8) (by decide) slot; omega
    · have := byte (k := 0x447ff8) (by decide) ph; omega
    · have := byte (k := 0x44bf98) (by decide) main; omega
    · have := byte (k := 0x44bff8) (by decide) root; omega
  · omega

/-- Both inputs for clock_gettime, for any destination kernel and any
protected set bounded by the actual live stack words. -/
theorem issueSourceInputs_clock {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400328) (Q : Nat → Prop) (k : KernelData)
    (cover : ProtectedByStack Q h) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧
      CopyBounds Q k (Engine.syscallNumber (ThreadContext.capture s)).toNat
        (Engine.syscallArguments (ThreadContext.capture s)) := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400328 : BitVec 64) ∈ syscallPCs)
  have table := issueTable_of_parent inv past machines on site (by rw [pc]; decide)
  have policy := (syscall_registers_of_table table site).1
  have checked : ∀ row ∈ Coverage.syscallRows, row.1 = 0x400328 → row.2 = 228 := by decide +kernel
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 228 :=
    checked _ policy.row (by change s.RIP.toNat = 0x400328; rw [pc]; rfl)
  obtain ⟨addr,f,top,slot⟩ := clockBuffer_of_table inv past machines on pc
  let b := (0x400328,Wrappers.pre400328)
  obtain ⟨_,⟨g,head,_,caller,_,_⟩,_⟩ := callerAtIssue (b := b) (by decide +kernel) (by decide)
    inv past machines on (by rw [pc]; rfl)
  obtain rfl := Option.some.inj (top.symm.trans head)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x4036db] := by decide +kernel
  have loc := List.mem_singleton.mp (only ▸ caller)
  refine ⟨table,?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  intro i small
  rw [addr]
  exact phaseLocal_clear inv past archive cover top (by rw [loc]; decide +kernel) slot (by omega)
    (by change 0x4479d0+0x1e0+i < 0x447fc8; omega)

private theorem waitInputsOfStatus {h s w Q k} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400270)
    (status : ∀ j < 4, ¬ Q ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat+j)) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧ CopyBounds Q k
      (Engine.syscallNumber (ThreadContext.capture s)).toNat (Engine.syscallArguments (ThreadContext.capture s)) := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400270 : BitVec 64) ∈ syscallPCs)
  have table := issueTable_of_parent inv past machines on site (by rw [pc]; decide)
  have policy := (syscall_registers_of_table table site).1
  have checked : ∀ row ∈ Coverage.syscallRows, row.1 = 0x400270 → row.2 = 61 := by decide +kernel
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 61 :=
    checked _ policy.row (by change s.RIP.toNat = 0x400270; rw [pc]; rfl)
  refine ⟨table,?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  exact Or.inr status

/-- A wait4 issued directly from either wait site in the phase body. -/
def phaseWaitCaller (h : List Edge) : Prop :=
  ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [0x403895,0x4039c2]

/-- At both direct phase calls to wait4, the four status bytes lie in a
phase local separated from every protected byte. -/
theorem issueSourceInputs_phaseWait {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270) (caller : phaseWaitCaller h)
    (Q : Nat → Prop) (k : KernelData) (cover : ProtectedByStack Q h) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧
      CopyBounds Q k (Engine.syscallNumber (ThreadContext.capture s)).toNat
        (Engine.syscallArguments (ThreadContext.capture s)) := by
  apply waitInputsOfStatus inv past machines on pc
  obtain ⟨f,top,_,addr⟩ := waitStatus_of_table inv past machines on pc
  obtain ⟨g,head,source⟩ := caller
  obtain rfl := Option.some.inj (top.symm.trans head)
  have shapes : ∀ ip ∈ [0x403895,0x4039c2],
      0x4011b1 ≤ ip ∧ ip ≤ 0x4057e4 ∧
      FrameTable.frameOf ip = .rel 0xfffffffffffff9d8 .phase ∧ waitOffset ip = 0x1e0 := by decide +kernel
  obtain ⟨lo,hi,frame,off⟩ := shapes _ source
  obtain ⟨_,_,prior,_,_,sel⟩ := callerArchive inv past machines (List.mem_of_head? top)
  have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo,hi⟩)
  have rsp : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP := BitVec.toNat_inj.mp sp
  have slot : f.slot = BitVec.ofNat 64 (Control.phaseSP-8) := by
    change f.edge.before.regValue .rsp - 8 = _
    rw [rsp]; rfl
  have arg : (Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat = Control.phaseSP+0x1e0 := by
    rw [addr,rsp,off]; rfl
  intro j small
  rw [arg]
  exact phaseLocal_clear inv past archive cover top frame slot (by omega)
    (by change 0x4479d0+0x1e0+j < 0x447fc8; omega)

private theorem clearAtSlots {h Q bases lo n j} (cover : ProtectedByStack Q h)
    («slots» : (callStack h).map (fun f => f.slot.toNat) = bases)
    (clear : ∀ k ∈ 0x447fc8 :: 0x447fd0 :: 0x447fd8 :: 0x447fe0 :: 0x447fe8 :: 0x447ff0 :: bases,
      k+8 ≤ 2^64 ∧ (k+8 ≤ lo ∨ lo+n ≤ k))
    (small : j < n) : ¬ Q (lo+j) := by
  intro byte
  rcases cover _ byte with ⟨f,mem,i,hi,eq⟩ | ⟨i,hi,eq⟩
  · have listed : f.slot.toNat ∈ bases := «slots» ▸ List.mem_map.mpr ⟨f,mem,rfl⟩
    obtain ⟨bound,apart⟩ := clear f.slot.toNat (by simp [listed])
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · have rbx := (clear 0x447fc8 (by simp)).2
    have r12 := (clear 0x447fd0 (by simp)).2
    have r13 := (clear 0x447fd8 (by simp)).2
    have r14 := (clear 0x447fe0 (by simp)).2
    have r15 := (clear 0x447fe8 (by simp)).2
    have rbp := (clear 0x447ff0 (by simp)).2
    omega

/-- The status destination for wait4 misses the full protected stack at
all four callers, including waits from either cleanup routine. -/
theorem issueSourceInputs_wait {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (archive : FrameArchive h)
    (on : Control.selected s) (pc : s.RIP = 0x400270) (Q : Nat → Prop) (k : KernelData)
    (cover : ProtectedByStack Q h) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧ CopyBounds Q k
      (Engine.syscallNumber (ThreadContext.capture s)).toNat (Engine.syscallArguments (ThreadContext.capture s)) := by
  by_cases phase : phaseWaitCaller h
  · exact issueSourceInputs_phaseWait inv past machines archive on pc phase Q k cover
  apply waitInputsOfStatus inv past machines on pc
  intro j small
  obtain ⟨f,top,call,addr⟩ := waitStatus_of_table inv past machines on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260,
      p = 0x400446 ∨ p = 0x400643 ∨ p ∈ [0x403895,0x4039c2] := by decide +kernel
  rcases sites _ call with helper | cleanup | direct
  · obtain ⟨g,ph,m,b,stack,fs,gs,ps,ms,bs,sp⟩ := requestCallerFrames inv past archive top
      (by rw [helper]; decide) (by rw [helper]; decide) (by rw [helper]; decide +kernel)
    have status : (Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat = 0x447994 := by
      rw [addr,sp,helper]; rfl
    rw [status]
    apply clearAtSlots (bases := [0x447988,0x4479c8,0x447ff8,0x44bf98,0x44bff8]) cover _ _ small
    · rw [stack]; simp only [List.map_cons,List.map_nil,fs,gs,ps,ms,bs]; rfl
    · decide
  · obtain ⟨g,stack,gs,fs,sp⟩ := cleanupCallerFrames inv past archive top
      (by rw [cleanup]; decide) (by rw [cleanup]; decide) (by rw [cleanup]; decide +kernel)
    have status : (Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat = 0x44dfc8 := by
      rw [addr,sp,cleanup]; rfl
    rw [status]
    apply clearAtSlots (bases := [0x44dfa8,0x44dff8]) cover _ _ small
    · rw [stack]; simp only [List.map_cons,List.map_nil,fs,gs]; rfl
    · decide
  · exact (phase ⟨f,top,direct⟩).elim

/-- The source cases with complete write separation. -/
def checkedIssue (h : List Edge) (s : KernelState) : Prop :=
  s.RIP.toNat ∈ nonwritingIssues ∨ s.RIP = 0x400328 ∨
    (s.RIP = 0x400349 ∧ ¬ ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP = 0x400951) ∨
    s.RIP = 0x400270

theorem issueSourceInputs_checked {h s w Q} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) (covered : checkedIssue h s)
    (cover : ProtectedByStack Q h) (k : KernelData) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧ CopyBounds Q k
      (Engine.syscallNumber (ThreadContext.capture s)).toNat (Engine.syscallArguments (ThreadContext.capture s)) := by
  rcases covered with quiet | clock | ⟨sleep,absolute⟩ | wait
  · exact issueSourceInputs_nonwriting inv past machines on site quiet _ _
  · exact issueSourceInputs_clock inv past machines archive on clock _ _ cover
  · exact issueSourceInputs_sleep inv past machines on sleep _ _ (fun f head rel => (absolute ⟨f,head,rel⟩).elim)
  · exact issueSourceInputs_wait inv past machines archive on wait _ _ cover

theorem writeBounds_checkedIssue {h s w i u es Q} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (archive : ∀ pre e post, h = pre ++ e :: post →
      MachineInv e.before ∧ LiveFrames pre e.before ∧ StackAndSwitch pre e.before)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) (covered : checkedIssue h s)
    (cover : ProtectedByStack Q h) (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      AvoidRel.SyscallWriteDisjoint Q u.external (Engine.syscallNumber entry.context)
        (Engine.syscallArguments entry.context) := by
  have inputs := issueSourceInputs_checked inv past machines archive on site covered cover u.external
  obtain ⟨task,entry,found,phase,bounds,_⟩ :=
    issueWriteBounds_of_table inv on site inputs.1 (protected_limit cover) inputs.2 step
  exact ⟨task,entry,found,phase,bounds⟩

end ProvableZdr.Gate.Proof.Pid1Prov
