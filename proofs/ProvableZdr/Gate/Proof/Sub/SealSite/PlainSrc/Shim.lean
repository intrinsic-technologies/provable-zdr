import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSiteSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterSupp
import ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.EngineZ

/-! # Source-local stand-ins for the dirty lemmas the reply-plaintext route calls

The mirror modules (`SealSite/PlainSrc/`) refer to these lemmas by their original names. The names
below, in the mirror namespace `SealSite.Plain.Src`, shadow them: each takes an `InvSrc` and is the
source-local twin applied to its two parts.

| original (dirty module) | stand-in uses |
|---|---|
| `Kept.OwnStepKeeps`, `Kept.CallMisses` (Row) | `OwnStepKeeps`, `CallMisses` on `InvSrc`, used through `OwnStepKeepsSrc`, `KillSrc.CallMissesZ` |
| `Kept.Row.holds`, `Row.holds_regs` (OfInv), `Row.holds_src`, `Row.holds_regs_src` | `KillSrc.Row.holds_srcZ`, `Row.holds_regs_srcN` (OfSrc) |
| `Kept.Session.rbx_at` (SessionRbx) | `Kept.Session.Src.rbx_at` (SessionSrc) |
| `Kept.LibStores.cleanup_400487` (CleanupLoop) | `cleanup_400487S` (LibStoresSrc) |
| `Coverage.gateTransferCoverage_local` (HistoryInduction) | `gateTransferCoverageAt` (PlainOuterSupp) |
| `SealSite.ReplyPlaintext` (AesFrame, on `Invariant`) | `ReplyPlaintext` on `InvSrc` |
| `HandlerWalks.readSiteFacts` (PostFork, sites on `Invariant`) | the same proof with the sites on `InvSrc` |
| `ChildAssembly.waitSite` (WaitSite) | `ChildAssembly.waitSite_src` (WaitSiteSrc) | -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov Sub.Kept

/-- `Kept.OwnStepKeeps` on `InvSrc`: a `byHand` store bound may use the source facts. -/
def OwnStepKeeps (r : Kept.Row) (pc : Nat) : Prop :=
  ∀ {h s w i u es}, InvSrc h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → (∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) →
    Engine.step P s (.run i) = .next u es →
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a

theorem OwnStepKeeps.toSrc {r : Kept.Row} {pc : Nat} (keeps : OwnStepKeeps r pc) :
    Kept.OwnStepKeepsSrc r pc :=
  fun src inv parts past => keeps ⟨inv, src⟩ parts past

/-- `Kept.CallMisses` on `InvSrc`: a call obligation may use the source facts (e.g. a saved call's
buffer bound read off its issuing edge). -/
structure CallMisses (r : Kept.Row) (p : Span) : Prop where
  pending : ∀ {h s w}, InvSrc h s w → Parts h s →
    ∀ call : KernelData.PendingSyscall s.external pid1,
      onSpan h (Pid1Prov.savedIssueContext call.entry) p →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context)
  blocked : ∀ {h s w}, InvSrc h s w → Parts h s →
    ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      onSpan h (Pid1Prov.savedIssueContext entry) p → PrefixResume.WaitWriteDisjoint r.Q pid1 wait
  crypto : ∀ {h w im e ret}, InvSrc h e.before w → Parts h e.before →
    CryptoCall im e ret → onSpan h (ThreadContext.capture e.before) p →
    ∀ a, r.Q a → ¬ CryptoBridge.inRange (im.output e.after) a

theorem CallMisses.toSrc {r : Kept.Row} {p : Span} (calls : CallMisses r p) :
    Kept.KillSrc.CallMissesZ (fun h s => SourceFacts h s) r p :=
  ⟨fun inv src parts _ => calls.pending ⟨inv, src⟩ parts,
    fun inv src parts _ => calls.blocked ⟨inv, src⟩ parts,
    fun inv src parts _ => calls.crypto ⟨inv, src⟩ parts⟩

theorem CallMisses.ofKept {r : Kept.Row} {p : Span} (calls : Kept.CallMisses r p) :
    CallMisses r p :=
  ⟨fun g => calls.pending g.toInvariant, fun g => calls.blocked g.toInvariant,
    fun g => calls.crypto g.toInvariant⟩

theorem Row.holds_src (r : Kept.Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (calls : ∀ p ∈ r.live, CallMisses r p)
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Kept.KillSrc.Row.holds_srcZ r closed (fun pc mem => OwnStepKeeps.toSrc (hand pc mem))
    (fun p mem => CallMisses.toSrc (calls p mem)) (fun p mem => Kept.Never.on (never p mem) _) inv src

theorem Row.holds_regs_src (r : Kept.Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) (noBytes : r.bytes = [])
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Kept.Row.holds_regs_srcN r closed (fun pc mem => OwnStepKeeps.toSrc (hand pc mem)) noBytes
    (fun p mem => Kept.Never.on (never p mem) _) inv src

theorem Row.holds (r : Kept.Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (calls : ∀ p ∈ r.live, CallMisses r p)
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : InvSrc h s w) : r.Holds h s :=
  Row.holds_src r closed hand calls never inv.toInvariant inv.src

theorem Row.holds_regs (r : Kept.Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) (noBytes : r.bytes = [])
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : InvSrc h s w) : r.Holds h s :=
  Row.holds_regs_src r closed hand noBytes never inv.toInvariant inv.src

/-- `SealSite.ReplyPlaintext` (AesFrame) on `InvSrc`: the mirror's conclusion. -/
def ReplyPlaintext : Prop :=
  ∀ {h s w}, InvSrc h s w → Control.selected s → s.RIP = 0x40659f →
    ∃ keys r f m, (monAt installed h).session.phase = .waitingToReply keys w.next r f ∧
      sealRep keys w.next m = some f ∧ bytesAt s 0x5510f1 m

theorem Session.rbx_at (n : Nat) {h s w} (len : h.length ≤ n) (inv : InvSrc h s w) :
    ∀ ctx, Here s ctx → (∃ p ∈ Kept.Session.rbxRow.live, onSpan h ctx p) → ctx.get .rbx = 0x44e040 :=
  Kept.Session.Src.rbx_at n len inv.toInvariant inv.src

theorem LibStores.cleanup_400487 {h s w i u es} (inv : InvSrc h s w) (_parts : Parts h s)
    (_past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400487) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, (a < 0x451080 ∨ 0x451098 ≤ a) → Control.gateByte u a = Control.gateByte s a :=
  Kept.LibStores.cleanup_400487S inv.toInvariant inv.src sel pc step

theorem Coverage.gateTransferCoverage_local : GateTransferCoverage :=
  fun g => gateTransferCoverageAt g.toInvariant g.src

theorem ChildAssembly.waitSite : WaitSite :=
  fun g => Sub.ChildAssembly.waitSite_src g.toInvariant g.src

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
