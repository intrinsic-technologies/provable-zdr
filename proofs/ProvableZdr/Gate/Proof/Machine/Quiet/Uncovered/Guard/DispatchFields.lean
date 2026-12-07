import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Glue
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PrevStep
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P01
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Contracts.CallSetup.StoredWord
import ProvableZdr.Gate.Contracts.Receive.LoadBlock

/-! # The four open `Control.DispatcherFrame` fields

`dispatcher_frame_after` (`Guard/IndirectDispatch.lean`) needs, at an ordinary-run successor
`u` at one of the call-preparation cuts, the call frame of
* `0x401547`, the `p256_secret_key_from_bytes` CALL (`dispatchField_secret`);
* `0x401319`, the READY seal CALL (`dispatchField_readySeal`);
* `0x403af3`, the reply CALL (`dispatchField_replyCall`);
* `0x40659f`, the reply seal inside the REP wrapper (`dispatchField_replySeal`).

Each statement is exactly `dispatch_<field>_after`. This module does not import
`IndirectDispatch`, so `IndirectDispatch` can import it.

Each field is read at the run's source `s` (the instruction before the CALL, `prev_of_into`) from
closed rows of the kept-row engine (`Row.holds_src`, `Row.holds_regs_src`: source facts only):
* a register from a regs-only row whose one anchor sets it (`since_anchor`);
* a stack word from a bytes row whose one anchor stores it, with RSP pinned by the stack table at
  the anchor (`word_load`, `frame_of_load`).
A value that the anchor copies from another register or word comes from the row of that one, at
the anchor's source. The last step `s → u` assigns no register of the frame except the one it
sets, and stores nothing (`keeps_step`, `ext_of_step`, `ext_of_fast`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census
open Sub.Kept

namespace DispatchFields

/-! ## Generic -/

/-- The source on the span `[lo, hi]` with an empty chain. -/
theorem onAt {h : List Edge} {s : KernelState} {p : Nat} (ip : s.RIP.toNat = p)
    (lo hi : Nat) (l : lo ≤ p) (g : p ≤ hi) : onSpan h (ThreadContext.capture s) ⟨lo, hi, []⟩ :=
  ⟨by change lo ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ hi; omega, List.nil_prefix⟩

/-- RSP where the stack table pins it to one value. -/
theorem rsp_pinned {h s} (src : SourceFacts h s) (sel : Control.selected s) {x : Nat}
    (pin : Sub.Pid1Stack.rspIn s.RIP.toNat = (x, x)) : (s.regValue .rsp).toNat = x := by
  have b := PhaseSrc.rsp_in (parts_of_src src).frames.2.1 sel
  rw [pin] at b
  exact Nat.le_antisymm b.2 b.1

/-- The instruction at `pc` steps by `eff` and keeps PID 1 selected. -/
def Site (pc : BitVec 64) (eff : KernelState → X86Proofs.Effect) : Prop :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es →
    (eff (attemptState s i.bits)).Holds s u ∧ Control.selected u

theorem gate_site (row : CallSetup.GateEffectSite) : Site row.pc row.effect := by
  intro h s i u es m sel ip step
  obtain ⟨eff, ext⟩ := row.step m sel ip step
  exact ⟨eff, by unfold Control.selected; rw [ext]; exact sel⟩

theorem fast_site (row : FastEffectSite) : Site row.pc row.effect := by
  intro h s i u es m sel ip step
  obtain ⟨eff, _, ext⟩ := row.step m sel ip step
  exact ⟨eff, by unfold Control.selected; rw [ext]; exact sel⟩

/-- At a live position of a row that holds, with one anchor `pc` (empty chain) and no returns:
the last anchor step, with the invariant, the source facts and the selection at its source, its
effect, the invariant and the selection after it, and the row's registers and bytes since. -/
theorem since_anchor {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    {R : Row} (holds : R.Holds h s) (rets : R.returns = []) {pc : BitVec 64}
    {eff : KernelState → X86Proofs.Effect} (site : Site pc eff)
    (anch : R.anchors = [Span.at pc.toNat []]) {p : Span} (pmem : p ∈ R.live)
    (on : onSpan h (ThreadContext.capture s) p) :
    ∃ (h0 : List Edge) (e0 : Edge) (w0 : Cursor) (i0 : StepInputs),
      Invariant installed h0 e0.before w0 ∧ SourceFacts h0 e0.before ∧
      Control.selected e0.before ∧ e0.before.RIP = pc ∧
      (eff (attemptState e0.before i0.bits)).Holds e0.before e0.after ∧
      Control.selected e0.after ∧ (∃ w1, Invariant installed (h0 ++ [e0]) e0.after w1) ∧
      (∀ reg ∈ R.regs, s.regValue reg = e0.after.regValue reg) ∧
      (∀ a, R.Q a → Control.gateByte s a = Control.gateByte e0.after a) := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anchd, regs, kept, _, _⟩ :=
    holds _ (here_capture sel) ⟨p, pmem, on⟩
  have a0 : ∃ q ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) q := by
    rcases anchd with ⟨_, q⟩ | ⟨q, qm, _⟩
    · exact q
    · rw [rets] at qm; cases qm
  obtain ⟨q, qmem, qon⟩ := a0
  rw [anch] at qmem
  obtain rfl := List.mem_singleton.mp qmem
  have ip0 : e0.before.RIP = pc :=
    BitVec.eq_of_toNat_eq (x := e0.before.RIP) (y := pc) (anchor_pc rfl qon)
  have step0 := PhaseSrc.anchor_step inv eq dec
  obtain ⟨eff0, sel1⟩ := site inv0.endpoint.refined.machine sel0 ip0 step0
  refine ⟨h0, e0, w0, i0, inv0, src_prefix src eq, sel0, ip0, eff0, sel1,
    PhaseSrc.after_inv inv eq, ?_, kept⟩
  intro reg m
  rw [← capture_get]
  exact regs reg m

/-- A stack word `[a, a + 8)` at a live position of a bytes row that holds, whose one anchor
`pc` (RSP pinned to `x`) stores `n` there. -/
theorem word_load {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    {R : Row} (holds : R.Holds h s) (rets : R.returns = []) {pc : BitVec 64}
    {eff : KernelState → X86Proofs.Effect} (site : Site pc eff)
    (anch : R.anchors = [Span.at pc.toNat []]) {p : Span} (pmem : p ∈ R.live)
    (on : onSpan h (ThreadContext.capture s) p)
    {a n x : Nat} (bytes : (a, a + 8) ∈ R.bytes) (bss : 0x408000 ≤ a ∧ a + 8 ≤ 0x554728)
    (pin : Sub.Pid1Stack.rspIn pc.toNat = (x, x))
    (stores : ∀ {h0 t v w0} {j : StepInputs}, Invariant installed h0 t w0 → SourceFacts h0 t →
      Control.selected t → t.RIP = pc → (t.regValue .rsp).toNat = x →
      (eff (attemptState t j.bits)).Holds t v →
      memLoad v.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n) :
    memLoad s.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n := by
  obtain ⟨h0, e0, w0, i0, inv0, src0, sel0, ip0, eff0, sel1, ⟨w1, inv1⟩, _, kept⟩ :=
    since_anchor inv src sel holds rets site anch pmem on
  have rsp0 := rsp_pinned src0 sel0 (by rw [ip0]; exact pin)
  have word := stores inv0 src0 sel0 ip0 rsp0 eff0
  have aN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  rw [Receive.memLoad_of_gateByte_eq (a := BitVec.ofNat 64 a) (n := 64)
    inv1.endpoint.refined.machine sel1 inv.endpoint.refined.machine
    sel (by rw [aN]; exact bss.1) (by rw [aN]; exact bss.2) (by decide)
    (fun j lt => by
      rw [aN]
      exact kept (a + j) ⟨(a, a + 8), bytes, by dsimp only; omega, by dsimp only; omega⟩)]
  exact word

/-- A frame word from its load. -/
theorem frame_of_load {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    {a n : Nat} (bss : 0x408000 ≤ a ∧ a + 8 ≤ 0x554728) (small : n < 2 ^ 64)
    (load : memLoad s.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n) :
    Control.frameWord s a n :=
  CallSetup.StoredWord.frame
    (Receive.stored_word_bytes inv.endpoint.refined.machine sel a _ load bss.1 bss.2) inv sel small

/-- PID 1's memory is a function of the kernel state outside the CPU. -/
theorem memory_of_ext {s u : KernelState} (ext : u.external = s.external) :
    memory u = memory s := by
  funext tid addr len
  unfold memory
  rw [ext]

theorem frameWord_of_ext {s u : KernelState} (ext : u.external = s.external) {a n : Nat}
    (old : Control.frameWord s a n) : Control.frameWord u a n := by
  unfold Control.frameWord at *
  rw [memory_of_ext ext]
  exact old

/-- A step of an instruction that stores nothing keeps the kernel state outside the CPU. -/
theorem ext_of_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (row : CallSetup.GateEffectSite) (ip : s.RIP = row.pc)
    (step : Engine.step P s (.run i) = .next u es)
    (none : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true) :
    u.external = s.external := by
  have ext := (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine sel ip step).2
  rw [(privconst% ProvableZdr.Gate.Proof.WriteCensus.Step
    ProvableZdr.Gate.Proof.WriteCensus.flatMap_writeBytes_nil_of_noMem) (none _)] at ext
  exact ext

/-- `ext_of_step` for a fast site. -/
theorem ext_of_fast {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (row : FastEffectSite) (ip : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (none : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true) :
    u.external = s.external := by
  have ext := (WriteCensus.fastStepExactBacking row inv.endpoint.refined.machine sel ip step).2
  rw [(privconst% ProvableZdr.Gate.Proof.WriteCensus.Step
    ProvableZdr.Gate.Proof.WriteCensus.flatMap_writeBytes_nil_of_noMem) (none _)] at ext
  exact ext

/-- `n` bytes of the gate BSS are readable. -/
theorem bss_memory {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    {a n : Nat} (lo : 0x408000 ≤ a) (hi : a + n ≤ 0x554728) :
    ∃ bs : ByteArray, bs.size = n ∧ memory s pid1 a n = some bs := by
  have m := inv.endpoint.refined.machine
  obtain ⟨ref, _, sid⟩ := m.user sel
  have pid : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have mapped : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  let xs := (List.range n).map fun j => (Control.gateByte s (a + j)).getD 0
  have len : xs.length = n := by simp [xs]
  have full : (sp.readPrefix s.external.backing .read a xs.length).bytes = xs := by
    apply (ProvableZdr.Gate.Proof.Crypto.readPrefix_bytes xs a).mpr
    intro i
    have hi' : i.val < n := by simpa only [len] using i.isLt
    obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp
      (m.images.gateBssReadable pid (show 0x408000 ≤ a + i.val by omega)
        (show a + i.val < 0x554728 by omega))
    have stored : Control.gateByte s (a + i.val) = some xs[i] := by
      simp [xs, byte]
    cases ok : AddressSpace.isUserAddress (a + i.val) with
    | false => simp [Control.gateByte, pid, ok] at stored
    | true =>
      refine ⟨rfl, ?_⟩
      simpa [Control.gateByte, pid, mapped, ok] using stored
  rw [len] at full
  refine ⟨octets xs, by simp [octets, ByteArray.size, len], ?_⟩
  simp [memory, pid, mapped, len, full, guard]

/-- The spans of a row hold no syscall row and no crypto call. -/
theorem quiet_calls {R : Row}
    (quiet : R.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true) :
    ∀ p ∈ R.live, CallMisses R p := by
  intro p mem
  have q := List.all_eq_true.mp quiet p mem
  rw [Bool.and_eq_true] at q
  exact PhaseSrc.calls_quiet q.1 q.2

/-- A bytes row with no by-hand stores and no dead spans holds. -/
theorem bytes_holds {R : Row} (closed : R.closed = true) (hand : R.byHand = [])
    (quiet : R.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true)
    (dead : R.dead = []) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    R.Holds h s :=
  Row.holds_src R closed (by simp [hand]) (quiet_calls quiet) (by simp [dead]) inv src

/-- A regs-only row with no by-hand stores and no dead spans holds. -/
theorem regs_holds {R : Row} (closed : R.closed = true) (hand : R.byHand = [])
    (noBytes : R.bytes = []) (dead : R.dead = []) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : R.Holds h s :=
  Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead]) inv src

/-! ## READY seal: `0x401319` -/

/-- `[phaseSP, phaseSP + 8)` from the READY capacity store (`0x4012f5`, `movq $0x15,(%rsp)`) to
the CALL. -/
def readyWord : Row where
  anchors := [Span.at 0x4012f5]
  live := [⟨0x4012fd, 0x401312, []⟩]
  bytes := [(0x4479d0, 0x4479d8)]

/-- R9 from the READY `mov $5,%r9d` (`0x401302`) to the CALL. -/
def readyR9 : Row where
  anchors := [Span.at 0x401302]
  live := [⟨0x401308, 0x401312, []⟩]
  regs := [.r9]

/-! ## Reply CALL `0x403af3` and the reply seal `0x40659f` in `gcm_seal` -/

/-- `[phaseSP, phaseSP + 8)` from the reply capacity store (`0x403acb`, `movq $0x3621,(%rsp)`)
through the CALL of `gcm_seal` (its only caller) to the AES CALL. -/
def replyWord : Row where
  anchors := [Span.at 0x403acb]
  live := [⟨0x403ad3, 0x403af3, []⟩, ⟨0x406580, 0x40659c, []⟩]
  bytes := [(0x4479d0, 0x4479d8)]

/-- RSI from the reply `lea 0x1e0(%rsp),%rsi` (`0x403ad3`) to `gcm_seal`'s `mov %rsi,%r10`. -/
def replyRsi : Row where
  anchors := [Span.at 0x403ad3]
  live := [⟨0x403adb, 0x403af3, []⟩, ⟨0x406580, 0x406584, []⟩]
  regs := [.rsi]

/-- R10 from `gcm_seal`'s `mov %rsi,%r10` (`0x406584`) to `mov %r10,%rsi`. -/
def sealR10 : Row where
  anchors := [Span.at 0x406584]
  live := [⟨0x406587, 0x406599, []⟩]
  regs := [.r10]

/-- RSI from `mov %r10,%rsi` (`0x406599`) to the AES CALL. -/
def sealRsi : Row where
  anchors := [Span.at 0x406599]
  live := [⟨0x40659c, 0x40659c, []⟩]
  regs := [.rsi]

/-- RAX from `mov 0x20(%rsp),%rax` (`0x406587`, the caller's capacity word) to the AES CALL. -/
def sealRax : Row where
  anchors := [Span.at 0x406587]
  live := [⟨0x40658c, 0x40659c, []⟩]
  regs := [.rax]

/-- RSI from `lea 0x10(%rax),%rsi` (`0x40658c`) to its store. -/
def sealLen : Row where
  anchors := [Span.at 0x40658c]
  live := [⟨0x406590, 0x406595, []⟩]
  regs := [.rsi]

/-- `[phaseSP - 32, phaseSP - 24)` from `mov %rsi,(%rsp)` (`0x406595`) to the AES CALL. -/
def sealWord : Row where
  anchors := [Span.at 0x406595]
  live := [⟨0x406599, 0x40659c, []⟩]
  bytes := [(0x4479b0, 0x4479b8)]

/-! ## The secret-key CALL `0x401547` -/

/-- RBP from `lea 0x20(%rsp),%rbp` (`0x40143a`) over the attest arm and its retry loop (the
spans of `AttestIoctl.Nonce.rbpRow`). -/
def secretRbp : Row where
  anchors := [Span.at 0x40143a]
  live := [⟨0x40143f, 0x401dba, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.rbp]

/-- R12 from `lea 0xf8(%rsp),%r12` (`0x40143f`) over the attest arm and its retry loop (the spans
of `AttestIoctl.Key.r12Row`). -/
def secretR12 : Row where
  anchors := [Span.at 0x40143f]
  live := [⟨0x401447, 0x401dba, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.r12]

def secretRsi : Row where
  anchors := [Span.at 0x401522]
  live := [⟨0x401527, 0x401540, []⟩]
  regs := [.rsi]

def secretR8 : Row where
  anchors := [Span.at 0x401527]
  live := [⟨0x40152d, 0x401540, []⟩]
  regs := [.r8]

def secretRdi : Row where
  anchors := [Span.at 0x40152d]
  live := [⟨0x401535, 0x401540, []⟩]
  regs := [.rdi]

def secretRdx : Row where
  anchors := [Span.at 0x401535]
  live := [⟨0x401538, 0x401540, []⟩]
  regs := [.rdx]

def secretRcx : Row where
  anchors := [Span.at 0x401538]
  live := [⟨0x401540, 0x401540, []⟩]
  regs := [.rcx]

/-- `[phaseSP + 0x140, +8)` from `mov %rbp,0x140(%rsp)` (`0x401492`) to the CALL. -/
def secretPtr : Row where
  anchors := [Span.at 0x401492]
  live := [⟨0x40149a, 0x401540, []⟩]
  bytes := [(0x447b10, 0x447b18)]

/-- `[phaseSP + 0xf8, +8)` from `movq $0x20,0xf8(%rsp)` (`0x40149a`) to the CALL. -/
def secretLen : Row where
  anchors := [Span.at 0x40149a]
  live := [⟨0x4014a6, 0x401540, []⟩]
  bytes := [(0x447ac8, 0x447ad0)]

/-- `[phaseSP, +8)` from `movq $0,(%rsp)` (`0x40151a`) to the CALL. -/
def secretArg : Row where
  anchors := [Span.at 0x40151a]
  live := [⟨0x401522, 0x401540, []⟩]
  bytes := [(0x4479d0, 0x4479d8)]

set_option maxRecDepth 65536

theorem readyWord_closed : readyWord.closed = true := by kept_closed readyWord
theorem readyR9_closed : readyR9.closed = true := by kept_closed readyR9
theorem replyWord_closed : replyWord.closed = true := by kept_closed replyWord
theorem replyRsi_closed : replyRsi.closed = true := by kept_closed replyRsi
theorem sealR10_closed : sealR10.closed = true := by kept_closed sealR10
theorem sealRsi_closed : sealRsi.closed = true := by kept_closed sealRsi
theorem sealRax_closed : sealRax.closed = true := by kept_closed sealRax
theorem sealLen_closed : sealLen.closed = true := by kept_closed sealLen
theorem sealWord_closed : sealWord.closed = true := by kept_closed sealWord
theorem secretRbp_closed : secretRbp.closed = true := by kept_closed secretRbp
theorem secretR12_closed : secretR12.closed = true := by kept_closed secretR12
theorem secretRsi_closed : secretRsi.closed = true := by kept_closed secretRsi
theorem secretR8_closed : secretR8.closed = true := by kept_closed secretR8
theorem secretRdi_closed : secretRdi.closed = true := by kept_closed secretRdi
theorem secretRdx_closed : secretRdx.closed = true := by kept_closed secretRdx
theorem secretRcx_closed : secretRcx.closed = true := by kept_closed secretRcx
theorem secretPtr_closed : secretPtr.closed = true := by kept_closed secretPtr
theorem secretLen_closed : secretLen.closed = true := by kept_closed secretLen
theorem secretArg_closed : secretArg.closed = true := by kept_closed secretArg

theorem readyWord_quiet :
    readyWord.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  decide +kernel
theorem replyWord_quiet :
    replyWord.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  decide +kernel
theorem sealWord_quiet :
    sealWord.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  decide +kernel
theorem secretPtr_quiet :
    secretPtr.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  decide +kernel
theorem secretLen_quiet :
    secretLen.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  decide +kernel
theorem secretArg_quiet :
    secretArg.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  decide +kernel

theorem rows_ready : All.allEntries.all (notInto [0x401312] [0x401319]) = true := by
  decide +kernel
theorem conts_ready : All.allEntries.all (contNotInto [0x401319]) = true := by
  decide +kernel
theorem rows_reply : All.allEntries.all (notInto [0x403aec] [0x403af3]) = true := by
  decide +kernel
theorem conts_reply : All.allEntries.all (contNotInto [0x403af3]) = true := by
  decide +kernel
theorem rows_seal : All.allEntries.all (notInto [0x40659c] [0x40659f]) = true := by
  decide +kernel
theorem conts_seal : All.allEntries.all (contNotInto [0x40659f]) = true := by
  decide +kernel
theorem rows_secret : All.allEntries.all (notInto [0x401540] [0x401547]) = true := by
  decide +kernel
theorem conts_secret : All.allEntries.all (contNotInto [0x401547]) = true := by
  decide +kernel

/-- The run's source PC from its only predecessor. -/
theorem source_pc {h s w i u} (r : RunAfter h s w i u) {p q : Nat}
    (rows : All.allEntries.all (notInto [p] [q]) = true)
    (conts : All.allEntries.all (contNotInto [q]) = true) (at_ : u.RIP.toNat = q) :
    s.RIP.toNat = p :=
  List.mem_singleton.mp (r.prev_of_into rows conts (by rw [at_]; exact List.mem_singleton_self _))

/-! ### Values -/

/-- RSI at a live position of `replyRsi`: `phaseSP + 0x1e0`. -/
theorem replyRsi_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ replyRsi.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .rsi = 0x447bb0 := by
  obtain ⟨_, e0, _, _, _, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds replyRsi_closed rfl rfl rfl inv src) rfl (fast_site F4011a0P10.row403ad3) rfl
    pmem on
  have rsp0 := rsp_pinned src0 sel0 (x := 0x4479d0) (by rw [ip0]; decide +kernel)
  have v : e0.after.regValue .rsi = e0.before.regValue .rsp + 0x1e0 := eff0.writes
  rw [regs .rsi (List.mem_singleton_self _), v,
    BitVec.eq_of_toNat_eq (x := e0.before.regValue .rsp) (y := 0x4479d0) rsp0]
  rfl

/-- The capacity word at a live position of `replyWord`. -/
theorem replyWord_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ replyWord.live)
    (on : onSpan h (ThreadContext.capture s) p) :
    memLoad s.external (BitVec.ofNat 64 0x4479d0) 64 = BitVec.ofNat 64 13857 :=
  word_load inv src sel (bytes_holds replyWord_closed rfl replyWord_quiet rfl inv src) rfl
    (fast_site F4011a0P10.row403acb) rfl pmem on (List.mem_singleton_self _) (by decide)
    (x := 0x4479d0) (by decide +kernel)
    (fun {_ t v _ _} _ _ _ _ rsp holds => by
      have st : memLoad v.external (t.regValue .rsp + 0) 64 = (0x3621 : BitVec 32).signExtend 64 :=
        holds.writes
      rw [BitVec.eq_of_toNat_eq (x := t.regValue .rsp) (y := 0x4479d0) rsp] at st
      exact st)

/-- RAX at a live position of `sealRax`: the caller's capacity word. -/
theorem sealRax_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ sealRax.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .rax = 13857 := by
  obtain ⟨_, e0, _, _, inv0, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds sealRax_closed rfl rfl rfl inv src) rfl (gate_site F406580.row406587) rfl
    pmem on
  have ip0N : e0.before.RIP.toNat = 0x406587 := by rw [ip0]; rfl
  have rsp0 := rsp_pinned src0 sel0 (x := 0x4479b0) (by rw [ip0N]; decide +kernel)
  have v : e0.after.regValue .rax =
      memLoad e0.before.external (e0.before.regValue .rsp + 0x20) 64 := eff0.writes
  have word := replyWord_at inv0 src0 sel0 (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    (onAt ip0N _ _ (by decide) (by decide))
  rw [regs .rax (List.mem_singleton_self _), v,
    BitVec.eq_of_toNat_eq (x := e0.before.regValue .rsp) (y := 0x4479b0) rsp0]
  exact word

/-- RSI at a live position of `sealLen`: the capacity plus the tag. -/
theorem sealLen_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ sealLen.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .rsi = 13873 := by
  obtain ⟨_, e0, _, _, inv0, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds sealLen_closed rfl rfl rfl inv src) rfl (gate_site F406580.row40658c) rfl
    pmem on
  have ip0N : e0.before.RIP.toNat = 0x40658c := by rw [ip0]; rfl
  have v : e0.after.regValue .rsi = e0.before.regValue .rax + 0x10 := eff0.writes
  have ax := sealRax_at inv0 src0 sel0 (List.mem_singleton_self _)
    (onAt ip0N _ _ (by decide) (by decide))
  rw [regs .rsi (List.mem_singleton_self _), v, ax]
  rfl

/-- R10 at a live position of `sealR10`: `phaseSP + 0x1e0`. -/
theorem sealR10_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ sealR10.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .r10 = 0x447bb0 := by
  obtain ⟨_, e0, _, _, inv0, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds sealR10_closed rfl rfl rfl inv src) rfl (gate_site F406580.row406584) rfl
    pmem on
  have ip0N : e0.before.RIP.toNat = 0x406584 := by rw [ip0]; rfl
  have v : e0.after.regValue .r10 = e0.before.regValue .rsi := eff0.writes
  rw [regs .r10 (List.mem_singleton_self _), v]
  exact replyRsi_at inv0 src0 sel0 (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    (onAt ip0N _ _ (by decide) (by decide))

/-- RSI at a live position of `sealRsi`: `phaseSP + 0x1e0`. -/
theorem sealRsi_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ sealRsi.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .rsi = 0x447bb0 := by
  obtain ⟨_, e0, _, _, inv0, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds sealRsi_closed rfl rfl rfl inv src) rfl (gate_site F406580.row406599) rfl
    pmem on
  have ip0N : e0.before.RIP.toNat = 0x406599 := by rw [ip0]; rfl
  have v : e0.after.regValue .rsi = e0.before.regValue .r10 := eff0.writes
  rw [regs .rsi (List.mem_singleton_self _), v]
  exact sealR10_at inv0 src0 sel0 (List.mem_singleton_self _)
    (onAt ip0N _ _ (by decide) (by decide))

/-- The wrapper's capacity word at a live position of `sealWord`. -/
theorem sealWord_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ sealWord.live)
    (on : onSpan h (ThreadContext.capture s) p) :
    memLoad s.external (BitVec.ofNat 64 0x4479b0) 64 = BitVec.ofNat 64 13873 :=
  word_load inv src sel (bytes_holds sealWord_closed rfl sealWord_quiet rfl inv src) rfl
    (gate_site F406580.row406595) rfl pmem on (List.mem_singleton_self _) (by decide)
    (x := 0x4479b0) (by decide +kernel)
    (fun {_ t v _ _} inv0 src0 sel0 ip0 rsp holds => by
      have ip0N : t.RIP.toNat = 0x406595 := by rw [ip0]; rfl
      have st : memLoad v.external (t.regValue .rsp + 0) 64 = t.regValue .rsi := holds.writes
      rw [BitVec.eq_of_toNat_eq (x := t.regValue .rsp) (y := 0x4479b0) rsp,
        sealLen_at inv0 src0 sel0 (List.mem_singleton_self _)
          (onAt ip0N _ _ (by decide) (by decide))] at st
      exact st)

/-! ### The secret-key frame -/

theorem secretRbp_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ secretRbp.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .rbp = 0x4479f0 := by
  obtain ⟨_, e0, _, _, _, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds secretRbp_closed rfl rfl rfl inv src) rfl (gate_site F4011a0P00.row40143a) rfl
    pmem on
  have rsp0 := rsp_pinned src0 sel0 (x := 0x4479d0) (by rw [ip0]; decide +kernel)
  have v : e0.after.regValue .rbp = e0.before.regValue .rsp + 0x20 := eff0.writes
  rw [regs .rbp (List.mem_singleton_self _), v,
    BitVec.eq_of_toNat_eq (x := e0.before.regValue .rsp) (y := 0x4479d0) rsp0]
  rfl

theorem secretR12_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p : Span} (pmem : p ∈ secretR12.live)
    (on : onSpan h (ThreadContext.capture s) p) : s.regValue .r12 = 0x447ac8 := by
  obtain ⟨_, e0, _, _, _, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor inv src sel
    (regs_holds secretR12_closed rfl rfl rfl inv src) rfl (gate_site F4011a0P00.row40143f) rfl
    pmem on
  have rsp0 := rsp_pinned src0 sel0 (x := 0x4479d0) (by rw [ip0]; decide +kernel)
  have v : e0.after.regValue .r12 = e0.before.regValue .rsp + 0xf8 := eff0.writes
  rw [regs .r12 (List.mem_singleton_self _), v,
    BitVec.eq_of_toNat_eq (x := e0.before.regValue .rsp) (y := 0x4479d0) rsp0]
  rfl

end DispatchFields

open DispatchFields

/-- The `p256_secret_key_from_bytes` call frame at `0x401547`. -/
theorem dispatchField_secret {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x401547) :
    Control.SecretKeyFrame u (LinuxUser.Machine.ThreadContext.capture u) := by
  have ipN := source_pc r rows_secret conts_secret (by rw [pc]; rfl)
  have ip : s.RIP = 0x401540 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ext := ext_of_fast r.inv r.on F4011a0P01.row401540 ip r.step (fun _ => rfl)
  have onS (lo hi : Nat) (l : lo ≤ 0x401540) (g : 0x401540 ≤ hi) :
      onSpan h (ThreadContext.capture s) ⟨lo, hi, []⟩ := onAt ipN lo hi l g
  have keep (reg : X86.Syntax.Reg) (ok : keepsAt reg 0x401540 = true) :
      u.regValue reg = s.regValue reg :=
    keeps_step r.inv r.on r.step (by rw [ipN]; exact ok)
  -- the registers at the source
  have rsi : s.regValue .rsi = 1 := by
    obtain ⟨_, e0, _, _, _, _, _, _, eff0, _, _, regs, _⟩ := since_anchor r.inv r.src r.on
      (regs_holds secretRsi_closed rfl rfl rfl r.inv r.src) rfl (fast_site F4011a0P01.row401522)
      rfl (List.mem_singleton_self _) (onS _ _ (by decide) (by decide))
    exact (regs .rsi (List.mem_singleton_self _)).trans eff0.writes
  have r8 : s.regValue .r8 = 73 := by
    obtain ⟨_, e0, _, _, _, _, _, _, eff0, _, _, regs, _⟩ := since_anchor r.inv r.src r.on
      (regs_holds secretR8_closed rfl rfl rfl r.inv r.src) rfl (fast_site F4011a0P01.row401527)
      rfl (List.mem_singleton_self _) (onS _ _ (by decide) (by decide))
    exact (regs .r8 (List.mem_singleton_self _)).trans eff0.writes
  have rdi : s.regValue .rdi = 0x447b10 := by
    obtain ⟨_, e0, _, _, _, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor r.inv r.src r.on
      (regs_holds secretRdi_closed rfl rfl rfl r.inv r.src) rfl (fast_site F4011a0P01.row40152d)
      rfl (List.mem_singleton_self _) (onS _ _ (by decide) (by decide))
    have rsp0 := rsp_pinned src0 sel0 (x := 0x4479d0) (by rw [ip0]; decide +kernel)
    have v : e0.after.regValue .rdi = e0.before.regValue .rsp + 0x140 := eff0.writes
    rw [regs .rdi (List.mem_singleton_self _), v,
      BitVec.eq_of_toNat_eq (x := e0.before.regValue .rsp) (y := 0x4479d0) rsp0]
    rfl
  have rdx : s.regValue .rdx = 0x447ac8 := by
    obtain ⟨_, e0, _, _, inv0, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor r.inv r.src
      r.on (regs_holds secretRdx_closed rfl rfl rfl r.inv r.src) rfl
      (fast_site F4011a0P01.row401535) rfl (List.mem_singleton_self _)
      (onS _ _ (by decide) (by decide))
    have ip0N : e0.before.RIP.toNat = 0x401535 := by rw [ip0]; rfl
    have v : e0.after.regValue .rdx = e0.before.regValue .r12 := eff0.writes
    rw [regs .rdx (List.mem_singleton_self _), v]
    exact secretR12_at inv0 src0 sel0 (List.mem_cons_self ..) (onAt ip0N _ _ (by decide) (by decide))
  have rcx : s.regValue .rcx = 0x447bb0 := by
    obtain ⟨_, e0, _, _, _, src0, sel0, ip0, eff0, _, _, regs, _⟩ := since_anchor r.inv r.src r.on
      (regs_holds secretRcx_closed rfl rfl rfl r.inv r.src) rfl (fast_site F4011a0P01.row401538)
      rfl (List.mem_singleton_self _) (onS _ _ (by decide) (by decide))
    have rsp0 := rsp_pinned src0 sel0 (x := 0x4479d0) (by rw [ip0]; decide +kernel)
    have v : e0.after.regValue .rcx = e0.before.regValue .rsp + 0x1e0 := eff0.writes
    rw [regs .rcx (List.mem_singleton_self _), v,
      BitVec.eq_of_toNat_eq (x := e0.before.regValue .rsp) (y := 0x4479d0) rsp0]
    rfl
  -- the words at the source
  have ptr := word_load r.inv r.src r.on
    (bytes_holds secretPtr_closed rfl secretPtr_quiet rfl r.inv r.src) rfl
    (fast_site F4011a0P01.row401492) rfl (List.mem_singleton_self _)
    (onS _ _ (by decide) (by decide)) (List.mem_singleton_self _) (by decide)
    (x := 0x4479d0) (by decide +kernel)
    (n := 0x4479f0)
    (fun {_ t v _ _} inv0 src0 sel0 ip0 rsp holds => by
      have ip0N : t.RIP.toNat = 0x401492 := by rw [ip0]; rfl
      have st : memLoad v.external (t.regValue .rsp + 0x140) 64 = t.regValue .rbp := holds.writes
      rw [BitVec.eq_of_toNat_eq (x := t.regValue .rsp) (y := 0x4479d0) rsp,
        secretRbp_at inv0 src0 sel0 (List.mem_cons_self ..)
          (onAt ip0N _ _ (by decide) (by decide))] at st
      exact st)
  have len := word_load r.inv r.src r.on
    (bytes_holds secretLen_closed rfl secretLen_quiet rfl r.inv r.src) rfl
    (fast_site F4011a0P01.row40149a) rfl (List.mem_singleton_self _)
    (onS _ _ (by decide) (by decide)) (List.mem_singleton_self _) (by decide)
    (x := 0x4479d0) (by decide +kernel)
    (n := 32)
    (fun {_ t v _ _} _ _ _ _ rsp holds => by
      have st : memLoad v.external (t.regValue .rsp + 0xf8) 64 = (0x20 : BitVec 32).signExtend 64 :=
        holds.writes
      rw [BitVec.eq_of_toNat_eq (x := t.regValue .rsp) (y := 0x4479d0) rsp] at st
      exact st)
  have arg := word_load r.inv r.src r.on
    (bytes_holds secretArg_closed rfl secretArg_quiet rfl r.inv r.src) rfl
    (fast_site F4011a0P01.row40151a) rfl (List.mem_singleton_self _)
    (onS _ _ (by decide) (by decide)) (List.mem_singleton_self _) (by decide)
    (x := 0x4479d0) (by decide +kernel)
    (n := 0)
    (fun {_ t v _ _} _ _ _ _ rsp holds => by
      have st : memLoad v.external (t.regValue .rsp + 0) 64 = (0 : BitVec 32).signExtend 64 :=
        holds.writes
      rw [BitVec.eq_of_toNat_eq (x := t.regValue .rsp) (y := 0x4479d0) rsp] at st
      exact st)
  -- the step to the CALL sets R9
  obtain ⟨effU, _⟩ := fast_site F4011a0P01.row401540 r.inv.endpoint.refined.machine r.on ip r.step
  have r9 : u.regValue .r9 = 0x301000 := effU.writes
  obtain ⟨bs, size, scalar⟩ :=
    bss_memory r.inv r.on (a := 0x4479f0) (n := 32) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, r.target.pid1Ctx.df r.after, ?_, ?_, ?_, ?_⟩
  · rw [capture_get, keep .rdi (by decide), rdi]; rfl
  · rw [capture_get, keep .rsi (by decide), rsi]
  · rw [capture_get, keep .rdx (by decide), rdx]; rfl
  · rw [capture_get, keep .rcx (by decide), rcx]; rfl
  · rw [capture_get, keep .r8 (by decide), r8]
  · rw [capture_get, r9]
  · exact frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide) ptr)
  · exact frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide) len)
  · exact frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide) arg)
  · exact ⟨bs, size, by rw [memory_of_ext ext]; exact scalar⟩

/-- The READY seal call at `0x401319`: the stacked length word and R9. -/
theorem dispatchField_readySeal {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x401319) :
    Control.frameWord u Control.phaseSP 21 ∧
      (LinuxUser.Machine.ThreadContext.capture u).get .r9 = 5 := by
  have ipN := source_pc r rows_ready conts_ready (by rw [pc]; rfl)
  have ip : s.RIP = 0x401312 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ext := ext_of_step r.inv r.on F4011a0P00.row401312 ip r.step (fun _ => rfl)
  refine ⟨frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide) ?_), ?_⟩
  · exact word_load r.inv r.src r.on
      (bytes_holds readyWord_closed rfl readyWord_quiet rfl r.inv r.src) rfl
      (gate_site F4011a0P00.row4012f5) rfl (List.mem_singleton_self _)
      (onAt ipN _ _ (by decide) (by decide)) (List.mem_singleton_self _) (by decide)
      (x := 0x4479d0) (by decide +kernel)
      (fun {_ t v _ _} _ _ _ _ rsp holds => by
        have st : memLoad v.external (t.regValue .rsp + 0) 64 = (0x15 : BitVec 32).signExtend 64 :=
          holds.writes
        rw [BitVec.eq_of_toNat_eq (x := t.regValue .rsp) (y := 0x4479d0) rsp] at st
        exact st)
  · obtain ⟨_, e0, _, _, _, _, _, _, eff0, _, _, regs, _⟩ := since_anchor r.inv r.src r.on
      (regs_holds readyR9_closed rfl rfl rfl r.inv r.src) rfl (gate_site F4011a0P00.row401302) rfl
      (List.mem_singleton_self _) (onAt ipN _ _ (by decide) (by decide))
    have r9s : s.regValue .r9 = 5 := (regs .r9 (List.mem_singleton_self _)).trans eff0.writes
    have keep := keeps_step r.inv r.on r.step (reg := .r9) (by rw [ipN]; decide)
    rw [capture_get, keep, r9s]

/-- The reply call at `0x403af3`: the stacked length word and RSI. -/
theorem dispatchField_replyCall {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x403af3) :
    Control.frameWord u Control.phaseSP 13857 ∧
      ((LinuxUser.Machine.ThreadContext.capture u).get .rsi).toNat = Control.phaseSP + 0x1e0 := by
  have ipN := source_pc r rows_reply conts_reply (by rw [pc]; rfl)
  have ip : s.RIP = 0x403aec := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ext := ext_of_fast r.inv r.on F4011a0P10.row403aec ip r.step (fun _ => rfl)
  refine ⟨frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide)
    (replyWord_at r.inv r.src r.on (List.mem_cons_self ..) (onAt ipN _ _ (by decide) (by decide)))),
    ?_⟩
  have keep := keeps_step r.inv r.on r.step (reg := .rsi) (by rw [ipN]; decide)
  rw [capture_get, keep, replyRsi_at r.inv r.src r.on (List.mem_cons_self ..)
    (onAt ipN _ _ (by decide) (by decide))]
  rfl

/-- The reply seal at `0x40659f`: the wrapper frame words, RSP, R9 and RSI. -/
theorem dispatchField_replySeal {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x40659f) :
    ((LinuxUser.Machine.ThreadContext.capture u).get .rsp).toNat = Control.phaseSP - 32 ∧
      Control.frameWord u Control.phaseSP 13857 ∧
      Control.frameWord u (Control.phaseSP - 32) 13873 ∧
      (LinuxUser.Machine.ThreadContext.capture u).get .r9 = 13857 ∧
      ((LinuxUser.Machine.ThreadContext.capture u).get .rsi).toNat = Control.phaseSP + 0x1e0 := by
  have ipN := source_pc r rows_seal conts_seal (by rw [pc]; rfl)
  have ip : s.RIP = 0x40659c := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ext := ext_of_step r.inv r.on F406580.row40659c ip r.step (fun _ => rfl)
  have onS (lo hi : Nat) (l : lo ≤ 0x40659c) (g : 0x40659c ≤ hi) :
      onSpan h (ThreadContext.capture s) ⟨lo, hi, []⟩ := onAt ipN lo hi l g
  have keep (reg : X86.Syntax.Reg) (ok : keepsAt reg 0x40659c = true) :
      u.regValue reg = s.regValue reg :=
    keeps_step r.inv r.on r.step (by rw [ipN]; exact ok)
  have rsp := rsp_pinned r.src r.on (x := 0x4479b0) (by rw [ipN]; decide +kernel)
  obtain ⟨effU, _⟩ := gate_site F406580.row40659c r.inv.endpoint.refined.machine r.on ip r.step
  have r9 : u.regValue .r9 = s.regValue .rax := effU.writes
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [capture_get, keep .rsp (by decide), rsp]; rfl
  · exact frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide)
      (replyWord_at r.inv r.src r.on (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (onS _ _ (by decide) (by decide))))
  · exact frameWord_of_ext ext (frame_of_load r.inv r.on (by decide) (by decide)
      (sealWord_at r.inv r.src r.on (List.mem_singleton_self _) (onS _ _ (by decide) (by decide))))
  · rw [capture_get, r9, sealRax_at r.inv r.src r.on (List.mem_singleton_self _)
      (onS _ _ (by decide) (by decide))]
  · rw [capture_get, keep .rsi (by decide), sealRsi_at r.inv r.src r.on (List.mem_singleton_self _)
      (onS _ _ (by decide) (by decide))]
    rfl

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
