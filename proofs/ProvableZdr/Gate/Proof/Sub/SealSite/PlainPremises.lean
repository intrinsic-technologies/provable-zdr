import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSite
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Phase
import ProvableZdr.Gate.Proof.Sub.Kept.Check

/-! The reply plaintext: the named premises of the child path and the anchors of its rows.

`ChildJoin` (`PlainHeader.lean`) is proved by walks along the rows of `PlainSite.lean`: `KillW`
from the kill call, `Mem2` across the `memset` of the scratch, `Split` on the marker count, then
`PathA` (count 1) or `PathB` (count ≠ 1), and `Hdr` to the join. This file has

* the facts proved elsewhere, used as named premises:
  - `Launch.KillPhase` (`Kill/Phase.lean` in the main proof; proved as `Kill.killPhase_ofSite`),
    `Launch.MarkerReadSite`, `Launch.OutputReadSite` and `Launch.PostForkCalls` (the launch sites,
    `Launch/Interface.lean` in the main proof), used as they are;
  - `CallReturns` (`PlainSteps.lean`; kernel): a call PID 1 carries returns only on PID 1's own
    reply or resume edge;
  - `PipeReadEdge` and `OutputPipeAppends`, below: what PID 1's read of a pipe
    copies and consumes, and prefix preservation during live collection while the reader is retained. With them the walk of
    the output path carries the record past the output as "zero, or the next bytes of the pipe".
  A read keeps every byte of PID 1's BSS outside its buffer (`carried_bytes` with the main proof's
  `SyscallWriteDisjoint`), so the `ReadTail` bounds are not needed;
* `since_at`: the anchor step of a "since" fact of a row with one anchor PC, and the rows'
  `Row.closed` checks. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.CryptoBridge

/-! ### Kernel facts about the output pipe -/

/-- The unread bytes of pipe `id`, buffer by buffer (none when the pipe is gone). -/
def pipeContent (k : KernelData) (id : PipeId) : List UInt8 :=
  match k.pipe? id with
  | some p => p.buffers.flatMap (·.bytes)
  | none => []

/-- The two pipe-read facts (kernel; from the read-reply frame, `Sink.read_nonempty` and `Sink.read_closed` at
the handler). An edge that reports PID 1's `read` of pipe `id` with a nonzero count copies a prefix
of the pipe's bytes to the front of the buffer and keeps the rest of the buffer; the pipe loses
the bytes the call returns, and none on an error or while the call waits; a call that returns 0
found the pipe empty. -/
def PipeReadEdge : Prop :=
  ∀ {h s w d u es c f id}, Invariant installed h s w → Engine.step P s d = .next u es →
    (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 → c.args.arg3 ≠ 0 →
    (Edge.mk s d u es).callFile c = some f → f.target = .pipe id →
    ∃ copied consumed, copied ≤ c.args.arg3.toNat ∧ copied ≤ (pipeContent s.external id).length ∧
      consumed ≤ copied ∧
      (∀ k, k < copied → Control.gateByte u (c.args.arg2.toNat + k) = (pipeContent s.external id)[k]?) ∧
      (∀ a, c.args.arg2.toNat + copied ≤ a → a < c.args.arg2.toNat + c.args.arg3.toNat →
        Control.gateByte u a = Control.gateByte s a) ∧
      pipeContent u.external id = (pipeContent s.external id).drop consumed ∧
      (∀ m, c.result = some m → (0 ≤ m → m.toNat = consumed) ∧ (m < 0 → consumed = 0)) ∧
      (c.result = none → consumed = 0) ∧
      (c.result = some 0 → pipeContent s.external id = [])

/-! ### The anchor of a row -/

/-- The anchor step of a "since" fact of a row with the one anchor PC `pc` and no crypto
returns, and what the row keeps from it. -/
theorem since_at {r : Row} {pc : Nat} (one : r.anchors = [Span.at pc]) (plain : r.returns = [])
    {h : List Edge} {s : KernelState} {w : Cursor} {val : X86.Syntax.Reg → BitVec 64}
    (inv : Invariant installed h s w) (since : r.Since h s val) :
    ∃ (h0 : List Edge) (s0 u0 : KernelState) (i0 : StepInputs) (es0 : List Event) (w0 w1 : Cursor)
      (rest : List Edge), h = h0 ++ ⟨s0, .run i0, u0, es0⟩ :: rest ∧
      Invariant installed h0 s0 w0 ∧ Control.selected s0 ∧ s0.RIP.toNat = pc ∧
      Engine.step P s0 (.run i0) = .next u0 es0 ∧
      Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 ∧
      (∀ reg ∈ r.regs, val reg = u0.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte u0 a) := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, regs, bytes, _, _⟩ := since
  obtain ⟨p, mem, lo, hi, _⟩ := anchored_plain plain anchored
  obtain ⟨s0, d0, u0, es0⟩ := e0
  cases (show d0 = .run i0 from run0)
  rw [one, List.mem_singleton] at mem
  subst mem
  have step0 : Engine.step P s0 (.run i0) = .next u0 es0 :=
    reached_edge inv.reached ⟨s0, .run i0, u0, es0⟩ (by rw [split]; simp)
  obtain ⟨_, ⟨w1, inv1⟩⟩ := inv_around inv split
  exact ⟨h0, s0, u0, i0, es0, w0, w1, rest, split, inv0, sel0, Nat.le_antisymm hi lo, step0, inv1,
    regs, bytes⟩

/-! ### The rows close -/

theorem ForkOn_closed : ForkOn.closed = true := by decide +kernel
theorem KillW_closed : KillW.closed = true := by decide +kernel
theorem Mem2_closed : Mem2.closed = true := by decide +kernel
theorem Split_closed : Split.closed = true := by decide +kernel
theorem PathB_closed : PathB.closed = true := by decide +kernel
theorem Bx_closed : Bx.closed = true := by decide +kernel
theorem R15_closed : R15.closed = true := by decide +kernel
theorem RecA_closed : RecA.closed = true := by decide +kernel
theorem Hdr_closed : Hdr.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
