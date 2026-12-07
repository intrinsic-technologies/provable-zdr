import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueRead
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdRow
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SavedCopies
import ProvableZdr.Gate.Proof.Pid1Prov.ResponseWord
import ProvableZdr.Gate.Proof.Pid1Prov.WaitStatus
import ProvableZdr.Gate.Proof.Pid1Prov.Clock
import ProvableZdr.Gate.Proof.Pid1Prov.Sleep
import ProvableZdr.Gate.Census.Prov.DrawSteps

/-! Copy of the seven operand cases, `cfgCopies` and `cfgBounds_at_issue` from
`ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls`. The selected table and
caller rows come from the issue state's parts and its prefixes. The exported bounds refer to
the entry installed by the same SYSCALL step. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs X86Proofs CallSetup
open Census Census.Prov Pid1Prov Sub.Kept
open SessionRbxParts
variable {Q : Nat → Prop}

/-- NSM `ioctl` (16): the 32-byte request at `0x447a50` and the response buffer
`[0x44e040, 0x44e040 + 0x3000)`. -/
theorem ioctl_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w)
    (src : CryptoParts h s) (on : Control.selected s) (pc : s.RIP = 0x4000f6) :
    PrefixTransfers.NsmWriteDisjoint Q s.external
      (Engine.syscallArguments (ThreadContext.capture s)).arg3 := by
  let b := (0x4000f6, Wrappers.pre4000f6)
  obtain ⟨start, ⟨f, top, _, source, _, kept⟩, values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.transfers (CryptoHistory.machines src) on
      (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x402efc] := by decide +kernel
  have loc : f.edge.before.RIP = 0x402efc :=
    BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_, _, prior, before, sel⟩ := Issue.caller inv src top
  have addr : s.regValue .rdx = 0x447a50 :=
    (values .rdx).trans ((kept .rsi (by decide)).trans
      (ioctlRequest prior before sel (congrArg BitVec.toNat loc)))
  have chain : [0x402efc] <+: callSites h := by
    obtain ⟨tail, stack⟩ := List.head?_eq_some_iff.mp top
    unfold callSites
    rw [stack, List.map_cons, loc]
    exact ⟨_, rfl⟩
  have rbx : s.regValue .rbx = 0x44e040 :=
    (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxParts
      ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts.rbx_live) inv src.current src.past on
      ⟨⟨0x4000e0, 0x4000f8, [0x402efc]⟩, by decide +kernel,
        by change _ ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ _; rw [pc]; decide, chain⟩
  change PrefixTransfers.NsmWriteDisjoint _ s.external (s.regValue .rdx)
  rw [addr]
  constructor
  · intro j small
    exact ⟨⟨by change 0x408000 ≤ 0x447a50 + j; omega, by change 0x447a50 + j - 0x408000 < 0x14c728; omega⟩,
      not_cfg sub (by change 0x447a50 + j < 0x44e008 ∨ _; omega)⟩
  · intro sp space raw j small
    have decoded : littleEndianAt raw 16 8 = 0x44e040 :=
      responseOperand_of_rbx inv src.transfers (CryptoHistory.machines src) on pc rbx space
    have cap : j < 0x3000 := Nat.lt_of_lt_of_le small (Nat.min_le_left _ _)
    rw [decoded]
    exact not_cfg sub (by change _ ∨ 0x44e040 ≤ 0x44e040 + j; omega)

/-- `wait4` (61): the status word of each of the four callers is `RSP + waitOffset` in a stack
frame below CONFIG. -/
theorem wait_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    ∀ j < 4, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat + j) := by
  obtain ⟨f, top, call, addr⟩ := waitStatus_of_table inv src.transfers (CryptoHistory.machines src) on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260, (Sub.Pid1Stack.rspIn p).1 = (Sub.Pid1Stack.rspIn p).2 ∧
      (Sub.Pid1Stack.rspIn p).1 + waitOffset p + 4 ≤ 0x44e001 := by decide +kernel
  obtain ⟨point, fit⟩ := sites _ call
  obtain ⟨_, _, _, before, sel⟩ := Issue.caller inv src top
  have r := rsp_in before.current.frames.2.1 sel
  have bounded : (f.edge.before.regValue .rsp).toNat + waitOffset f.edge.before.RIP.toNat + 4 ≤
      0x44e008 := by omega
  have noWrap : ((f.edge.before.regValue .rsp) + BitVec.ofNat 64 (waitOffset f.edge.before.RIP.toNat)).toNat
      = (f.edge.before.regValue .rsp).toNat + waitOffset f.edge.before.RIP.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show waitOffset _ < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [addr, noWrap]
  exact clear sub (.inl bounded)

/-- `clock_gettime` (228): sixteen bytes at `phaseSP + 0x1e0`. -/
theorem clock_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400328) :
    ∀ j < 16, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat + j) := by
  obtain ⟨addr, _⟩ := clockBuffer_of_table inv src.transfers (CryptoHistory.machines src) on pc
  rw [addr]
  exact clear sub (by decide)

/-- `clock_nanosleep` (230): only the relative cleanup sleep (`0x400951`) saves a remainder,
sixteen bytes at `RSP + 0x18 = 0x44dfc8`. -/
theorem sleep_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400349) :
    sleepRemainderDisjoint Q
      (Engine.syscallArguments (ThreadContext.capture s)) := by
  apply sleepRemainder_of_table inv src.transfers (CryptoHistory.machines src) on pc
  intro f head caller
  obtain ⟨_, _, prior, before, sel⟩ := Issue.caller inv src head
  rw [Issue.sleepRemainder prior before sel (congrArg BitVec.toNat caller)]
  exact clear sub (by decide)

/-- `pipe2` (293): eight bytes at `0x451080`, `0x451088` or `0x451090`, above CONFIG. -/
theorem pipe_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400115) :
    ∀ j < 8, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg1.toNat + j) := by
  let b := (0x400115, Wrappers.pre400115)
  obtain ⟨_, ⟨f, head, _, sources, _, kept⟩, values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.transfers (CryptoHistory.machines src)
      on (by rw [pc]; rfl)
  obtain ⟨_, _, prior, before, sel⟩ := Issue.caller inv src head
  have sites : gateDirectSources (wrapperEntryPC b).toNat = [0x402c16, 0x402c2e, 0x402c3f] := by decide +kernel
  rw [sites] at sources
  have ptr : s.regValue .rdi = f.edge.before.regValue .rdi :=
    (values .rdi).trans (kept .rdi (by decide))
  change ∀ j < 8, ¬ Q ((s.regValue .rdi).toNat + j)
  rw [ptr]
  rcases List.mem_cons.mp sources with first | rest
  · rw [pipeFirst prior before sel first]
    exact clear sub (by decide)
  rcases List.mem_cons.mp rest with second | third
  · rw [pipeSecond prior before sel second]
    exact clear sub (by decide)
  · rw [pipeThird prior before sel (List.mem_singleton.mp third)]
    exact clear sub (by decide)

/-- `getrandom` (318): thirty-two bytes at `0x4479f0`, from the table row at the draw CALL
(`0x401453`), carried in the caller's `Pid1Frames`. -/
theorem random_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400155) :
    ∀ j < 32, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg1.toNat + j) := by
  let b := (0x400155, Wrappers.pre400155)
  obtain ⟨_, ⟨f, top, _, source, _, kept⟩, values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.transfers (CryptoHistory.machines src) on
      (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x401453] := by decide +kernel
  have loc : f.edge.before.RIP = 0x401453 :=
    BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_, _, _, before, sel⟩ := Issue.caller inv src top
  have row : (gateTable (ThreadContext.capture f.edge.before).RIP.toNat).isSome := by
    change (gateTable f.edge.before.RIP.toNat).isSome
    rw [loc]
    decide +kernel
  have buf := drawArgument_of_table (before.current.frames.2.2.2.2.1 sel row) loc
  have arg : s.regValue .rdi = 0x4479f0 := (values .rdi).trans ((kept .rdi (by decide)).trans buf)
  change ∀ j < 32, ¬ Q ((s.regValue .rdi).toNat + j)
  rw [arg]
  exact clear sub (by decide)

/-! ## The issue -/

/-- The seven parent wrappers that issue a writing syscall. -/
private theorem writingSites : ∀ r ∈ Coverage.syscallRows,
    (r.2 = 0 → r.1 = 0x4000ce) ∧ (r.2 = 16 → r.1 = 0x4000f6) ∧ (r.2 = 61 → r.1 = 0x400270) ∧
    (r.2 = 228 → r.1 = 0x400328) ∧ (r.2 = 230 → r.1 = 0x400349) ∧ (r.2 = 293 → r.1 = 0x400115) ∧
    (r.2 = 318 → r.1 = 0x400155) := by decide +kernel

private theorem syscallRows_reached : ∀ p ∈ syscallPCs.map BitVec.toNat, ReleasePC.reached p = true := by
  decide +kernel

/-- The table row at a PID-1 `SYSCALL`, from the PID-1 table carried in `Pid1Frames`. -/
theorem issueFacts {h s} (src : CryptoParts h s) (on : Control.selected s) (site : s.RIP ∈ syscallPCs) :
    HoldsAt gateTable h s (ThreadContext.capture s) := by
  apply src.current.frames.2.2.2.2.1 on
  change (gateTable s.RIP.toNat).isSome
  simp [gateTable, syscallRows_reached _ (List.mem_map_of_mem site)]

/-- Copy of `cfgCopies` in `ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls`.
The seven writing syscall numbers select the corresponding measured operand proof. -/
theorem cfgCopies (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) :
    CopyBounds Q s.external
      (Engine.syscallNumber (ThreadContext.capture s)).toNat
      (Engine.syscallArguments (ThreadContext.capture s)) := by
  have row := (syscall_registers_of_table (issueFacts src on site) site).1.row
  obtain ⟨r0, r16, r61, r228, r230, r293, r318⟩ := writingSites _ row
  constructor
  · intro n; exact read_apart sub inv src on (BitVec.toNat_inj.mp (r0 n))
  · intro n; exact ioctl_apart sub inv src on (BitVec.toNat_inj.mp (r16 n))
  · intro n; exact .inr (wait_apart sub inv src on (BitVec.toNat_inj.mp (r61 n)))
  · intro n; exact clock_apart sub inv src on (BitVec.toNat_inj.mp (r228 n))
  · intro n; exact sleep_apart sub inv src on (BitVec.toNat_inj.mp (r230 n))
  · intro n; exact pipe_apart sub inv src on (BitVec.toNat_inj.mp (r293 n))
  · intro n; exact random_apart sub inv src on (BitVec.toNat_inj.mp (r318 n))

/-- At every PID-1 `SYSCALL`, the saved entry's copy-out misses the byte set inside CONFIG. -/
theorem cfgBounds_at_issue (sub : InConfig Q) {h s w i u es} (inv : Invariant installed h s w)
    (src : CryptoParts h s) (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      SavedCopies.WriteBounds Q u entry := by
  obtain ⟨t, e, found, pending, result, _⟩ := issueWriteBounds_of_table inv on site (issueFacts src on site)
    (cfg_not_all sub) (CopyBounds.of_issue inv on site step (cfgCopies sub inv src on site)) step
  exact ⟨t, e, found, pending, result⟩

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept

/-- Bounds on the entry installed by every PID-1 SYSCALL. The transfer supplier is
`Sub.MTruncate.priorTransfers_of_machines`. -/
theorem issueBounds (transfers : ∀ {h s w}, Invariant installed h s w →
    (∀ e ∈ h, MachineInv e.before) → PriorTransfers h) : SavedCopies.IssueBounds row.Q := by
  intro h s w i u es inv parts past selected site step
  have machines : ∀ e ∈ h, MachineInv e.before := by
    intro e member
    obtain ⟨pre, tail, cut⟩ := List.append_of_mem member
    exact (past cut).machine
  apply Issue.cfgBounds_at_issue _ inv ⟨parts, past, transfers inv machines⟩ selected site step
  rintro a ⟨p, mem, lo, hi⟩
  obtain rfl : p = (0x44e010, 0x44e018) := List.mem_singleton.mp mem
  change 0x44e010 ≤ a at lo
  change a < 0x44e018 at hi
  omega

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
