import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueMarkerRead
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueOutputRead
import ProvableZdr.Gate.Proof.Pid1Prov.IssueWireRead
import ProvableZdr.Gate.Proof.Pid1Prov.ReadArguments

/-! Copy of `read_wire`, `read_fixed`, `read_marker`, `read_output` and `read_apart` from
`ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls`. The eight read CALLs use the
actual caller's archived frame and register rows. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs X86Proofs CallSetup
open Census Census.Prov Pid1Prov Sub.Kept

/-- The byte set lies inside CONFIG `[0x44e008, 0x44e040)`. -/
def InConfig (Q : Nat → Prop) : Prop := ∀ a, Q a → 0x44e008 ≤ a ∧ a < 0x44e040

variable {Q : Nat → Prop}

theorem not_cfg (sub : InConfig Q) {a : Nat} (apart : a < 0x44e008 ∨ 0x44e040 ≤ a) : ¬ Q a := by
  intro q
  have := sub a q
  omega

/-- A buffer `[a, a + n)` below CONFIG or above it. -/
theorem clear (sub : InConfig Q) {a n : Nat} (apart : a + n ≤ 0x44e008 ∨ 0x44e040 ≤ a) :
    ∀ j < n, ¬ Q (a + j) :=
  fun _ small => not_cfg sub (by omega)

theorem cfg_not_all (sub : InConfig Q) : ¬ ∀ a, Q a := by
  intro all
  exact not_cfg sub (a := 0) (by omega) (all 0)

/-! ## `read` (0) -/

/-- The `read` clause of `CopyBounds` for a byte set inside CONFIG. -/
def ReadApart (Q : Nat → Prop) (a : RawArguments) : Prop :=
  a.arg2.toNat + a.arg3.toNat ≤ 2 ^ 64 ∧
    ∀ j < a.arg3.toNat, ¬ Q (a.arg2.toNat + j)

/-- Header and body reads, including short reads and retries: the live `ReadCursor` puts a
header read in `[0x44bfa8, 0x44bfb0)` and a body read at or above `0x4510c0`. -/
theorem read_wire (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce) (caller : wireReadCaller h) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  have past : PriorTransfers h := src.transfers
  have machines : ∀ e ∈ h, MachineInv e.before := (CryptoHistory.machines src)
  have archive : FrameArchive h := frameArchive src
  let wrapper := (0x4000ce, Wrappers.pre4000ce)
  obtain ⟨_, ⟨f, head, _, _, _, keep⟩, values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  obtain ⟨_, top, which⟩ := caller
  cases Option.some.inj (top.symm.trans head)
  have main : f.edge.before.RIP.toNat ∈ [0x400ab7, 0x4009e9, 0x400a4b, 0x400b79, 0x400ceb] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ which))
  obtain ⟨g, stack, slot, root, rsp⟩ := mainCallerFrames inv past archive head main
  obtain ⟨pre, _, prior, _, _, sel, _, frames⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
      inv past archive head
  have present : pre ≠ [] := by intro eq; rw [stack, eq] at frames; cases frames
  have side : ∃ header : Bool,
      f.edge.before.RIP.toNat = if header then ReleasePC.headerRead else ReleasePC.bodyRead := by
    rcases List.mem_cons.mp which with h | b
    · exact ⟨true, h⟩
    · exact ⟨false, List.mem_singleton.mp b⟩
  obtain ⟨header, pos⟩ := side
  have inLoop : f.edge.before.RIP.toNat ∈ (if header then [ReleasePC.headerLoop, ReleasePC.headerRead]
      else [ReleasePC.bodyLoop, ReleasePC.bodyRead]) := by cases header <;> rw [pos] <;> decide
  obtain ⟨part, base, copied, ch, partPC, cur, _, baseAt, _, args⟩ :=
    (prior.endpoint.refined.wire present).readLoop header sel inLoop
  obtain ⟨_, ptr, len⟩ := args (pos.trans partPC.symm)
  have si : s.regValue .rsi = f.edge.before.regValue .rsi := (values .rsi).trans (keep .rsi (by decide))
  have dx : s.regValue .rdx = f.edge.before.regValue .rdx := (values .rdx).trans (keep .rdx (by decide))
  change (s.regValue .rsi).toNat + (s.regValue .rdx).toNat ≤ 2 ^ 64 ∧
    ∀ j < (s.regValue .rdx).toNat, ¬ Q ((s.regValue .rsi).toNat + j)
  rw [si, dx, ptr, len]
  have remaining := cur.remaining
  cases part with
  | header =>
    change base = (f.edge.before.regValue .rsp).toNat + 8 at baseAt
    rw [rsp] at baseAt
    change base = 0x44bfa8 at baseAt
    subst base
    change copied.size < 8 at remaining
    change _ + (8 - copied.size) ≤ 2 ^ 64 ∧ ∀ j < 8 - copied.size, _
    exact ⟨by omega, clear sub (by omega)⟩
  | body t n =>
    change base = 0x4510c0 at baseAt
    subst base
    have limit := (cur.header t n rfl).2
    change copied.size < n at remaining
    change _ + (n - copied.size) ≤ 2 ^ 64 ∧ ∀ j < n - copied.size, _
    exact ⟨by omega, clear sub (by omega)⟩

/-- The four fixed-size reads: the heartbeat byte (`RSP + 7`, `RSP = 0x44bf80`), the marker EOF
byte (`RSP + 8`, `RSP = 0x44bfa0`), the child-status byte and the 1 KiB discard array
(`RSP + 0x1e0`, `RSP = 0x4479d0`). -/
theorem read_fixed (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧
      f.edge.before.RIP.toNat ∈ [0x4005ab, 0x400a4b, 0x4038d7, 0x403954]) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, _, ptr, len⟩ := readArguments_at_issue inv src.transfers (CryptoHistory.machines src) on pc
  obtain ⟨g, other, which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_, _, prior, before, sel⟩ := Issue.caller inv src head
  rcases List.mem_cons.mp which with hb | others
  · rw [hb] at ptr len
    change _ = f.edge.before.regValue .r14 at ptr
    change _ = 1 at len
    unfold ReadApart
    rw [ptr, len, Issue.heartbeat prior before sel hb]
    exact ⟨by decide, clear sub (by decide)⟩
  rcases List.mem_cons.mp others with eof | phase
  · rw [eof] at ptr len
    change _ = f.edge.before.regValue .rbx at ptr
    change _ = 1 at len
    unfold ReadApart
    rw [ptr, len, markerEof prior before sel eof]
    exact ⟨by decide, clear sub (by decide)⟩
  · rcases List.mem_cons.mp phase with st | rest
    · rw [st] at ptr len
      change _ = f.edge.before.regValue .r13 at ptr
      change _ = 1 at len
      unfold ReadApart
      rw [ptr, len, Issue.status prior before sel st]
      exact ⟨by decide, clear sub (by decide)⟩
    · have d := List.mem_singleton.mp rest
      rw [d] at ptr len
      change _ = f.edge.before.regValue .r13 at ptr
      change _ = 1024 at len
      unfold ReadApart
      rw [ptr, len, discard prior before sel d]
      exact ⟨by decide, clear sub (by decide)⟩

/-- Each partial marker read writes a suffix of the sixteen bytes `[RSP + 16, RSP + 32)`. -/
theorem read_marker (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x4009e9) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, _, ptr, len⟩ := readArguments_at_issue inv src.transfers (CryptoHistory.machines src) on pc
  obtain ⟨g, other, which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_, _, prior, before, sel⟩ := Issue.caller inv src head
  obtain ⟨limit, endOfBuffer⟩ := markerReadExtent prior before (Control.activeContext sel.1 sel.2) which
  have sp := fixedRsp before.current sel which (value := 0x44bfa0) (by decide)
  rw [which] at ptr len
  change _ = f.edge.before.regValue .r15 at ptr
  change _ = f.edge.before.regValue .rbx at len
  change (f.edge.before.regValue .rbx).toNat ≤ 16 at limit
  change f.edge.before.regValue .r15 + f.edge.before.regValue .rbx =
    f.edge.before.regValue .rsp + 32 at endOfBuffer
  rw [sp] at endOfBuffer
  have shifted := congrArg (fun word => word - f.edge.before.regValue .rbx) endOfBuffer
  simp only [BitVec.add_sub_cancel] at shifted
  have p := congrArg BitVec.toNat shifted
  change (f.edge.before.regValue .r15).toNat =
    ((0x44bfc0 : BitVec 64) - f.edge.before.regValue .rbx).toNat at p
  rw [BitVec.toNat_sub_of_le (by change (f.edge.before.regValue .rbx).toNat ≤ 0x44bfc0; omega)] at p
  change _ = 0x44bfc0 - _ at p
  unfold ReadApart
  rw [ptr, len]
  exact ⟨by omega, clear sub (by omega)⟩

/-- The output read fills the discard array or a part of the record buffer above
`0x5510fa` (`OutputExtent`). -/
theorem read_output (sub : InConfig Q) {h s w} (inv : Invariant installed h s w)
    (src : CryptoParts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x405781) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, _, ptr, len⟩ := readArguments_at_issue inv src.transfers (CryptoHistory.machines src) on pc
  obtain ⟨g, other, which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_, _, prior, before, sel⟩ := Issue.caller inv src head
  have bounds := outputReadExtent prior before sel which
  rw [which] at ptr len
  change _ = f.edge.before.regValue .rbp at ptr
  change _ = f.edge.before.regValue .r13 at len
  change OutputExtent (f.edge.before.regValue .rbp) (f.edge.before.regValue .r13) at bounds
  unfold ReadApart
  rw [ptr, len]
  rcases bounds with ⟨p, n⟩ | ⟨lo, hi⟩
  · rw [p, n]
    exact ⟨by decide, clear sub (by decide)⟩
  · exact ⟨by omega, clear sub (by omega)⟩

/-- All eight callers of the read wrapper. -/
theorem read_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w)
    (src : CryptoParts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, calls, _, _⟩ := readArguments_at_issue inv src.transfers (CryptoHistory.machines src) on pc
  have callers : ∀ n ∈ gateDirectSources 0x4000c0,
      n ∈ [ReleasePC.headerRead, ReleasePC.bodyRead] ∨ n ∈ [0x4005ab, 0x400a4b, 0x4038d7, 0x403954] ∨
      n = 0x4009e9 ∨ n = 0x405781 := by decide +kernel
  rcases callers _ calls with wire | fixedSize | marker | output
  · exact read_wire sub inv src on pc ⟨f, head, wire⟩
  · exact read_fixed sub inv src on pc ⟨f, head, fixedSize⟩
  · exact read_marker sub inv src on pc ⟨f, head, marker⟩
  · exact read_output sub inv src on pc ⟨f, head, output⟩

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
