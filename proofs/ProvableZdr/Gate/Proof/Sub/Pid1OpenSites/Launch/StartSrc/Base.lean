import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartCrypto
import ProvableZdr.Gate.Proof.ReceiveArgs
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.Receive.Pid1KeepCore

/-! # The REQ/END walk's premises on `InvSrc` (`launchStartingAt`)

`Launch/StartWalk.lean` proves `LaunchStarting` from premises stated at every reached state
(`∀ {h s w}, Invariant installed h s w → …`). Only the history induction supplies those. The
modules under `Launch/StartSrc/` copy the walk's lemmas that take such premises onto `InvSrc`
(`SealSite/PlainSrc/Base.lean`: `Invariant installed` with `SourceFacts`), in the namespace
`Launch.StartSrc`. Each premise here is its main-proof form with `Invariant installed` replaced by
`InvSrc`, so a state with source facts supplies it (`StartSrc/Close.lean`).

The lemmas of `Launch/Start*.lean` that take no such premise are used as they are: they take the
invariant and the engine's parts at one state.

* `inv_step_source`, `archive_step`: the main-proof helpers (`Receive.inv_step_source`,
  `Receive.archive_step`) with the source facts at the earlier state.
* `record_open_history_src`: `Receive.record_open_history` with the wrapper's setup at the CALL's
  history (`Crypto.SetupAt`, from the source facts there) in place of `Crypto.AtCall`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Receive
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge

/-! ## The premises on `InvSrc` -/

/-- `Receive.ReachedMachineInv` on `InvSrc`. -/
def MachineSrc : Prop := ∀ {h s w}, InvSrc h s w → MachineInv s

/-- `Coverage.Pid1LiveFramesOwn` on `InvSrc`. -/
def LiveFramesSrc : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, InvSrc h s w → LiveFrames h s

/-- `Receive.Pid1RetAlignedOwn` on `InvSrc`. -/
def RetAlignedSrc : Prop :=
  ∀ {h s w}, InvSrc h s w → Control.selected s →
    0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
    Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
    ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot

/-- `Receive.Pid1OnlyStartEntersMain` on `InvSrc`. -/
def OnlyStartSrc : Prop :=
  ∀ {h s w i u es}, InvSrc h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat) →
    stackChange ⟨s, .run i, u, es⟩ ≠ .pop →
    InMain u → s.RIP = 0x40000a

/-- `Launch.RequestWindowSite` (O1) on `InvSrc`. -/
def WindowSiteSrc : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, InvSrc h s w → Control.selected s →
    s.RIP = 0x400eaf → siteAt h s = .request ∨ siteAt h s = .finish

/-- `Launch.ReqEntryArrival` (K) on `InvSrc`. -/
def ReqEntrySrc : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, InvSrc h s w → Control.selected s →
    s.RIP = 0x400e89 → (s.regValue .r12).setWidth 32 = 2 →
    ∃ (h0 : List Edge) (s0 : KernelState) (w0 : Cursor) (keys : Keys) (index : Nat)
      (body : ByteArray),
      Pid1Entries.Since h0 s0 w0 h s ∧
      (monAt installed h0).session.phase = .ready keys index ∧ body.size = 1048 ∧
      (monAt installed h).session =
        Spec.Gate.step {(monAt installed h0).session with pending := .empty}
          (.wire (Frame.mk 2 body).encode) ∧
      bytesAt s 0x4510c0 body ∧ s.regValue .r14 = 1048 ∧
      keysAt s keys ∧ bytesAt s 0x5510d0 (littleBytes 8 index) ∧ index < 2^64 ∧
      (∀ i q, (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
        q.pipes = #[] ∧ q.inputClosed = false)

/-- `Crypto.AtCall Crypto.openOp` with the setup at each history with source facts. -/
def AuthSrc : Prop :=
  (∀ {h s w}, InvSrc h s w → Crypto.SetupAt Crypto.openOp h) ∧ Crypto.Contract Crypto.openOp

/-- `Launch.LaunchStarting` on `InvSrc`. -/
def LaunchStartingSrc : Prop :=
  ∀ {h s w}, InvSrc h s w → Control.selected s → s.RIP = 0x400eb5 → PreClock h

/-! ## Invariants at earlier states with their source facts -/

/-- The source facts just after an edge of the history (as `SealSite.src_after`). -/
theorem src_after {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState} {w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) (src : SourceFacts (h0 ++ e0 :: rest) s) :
    SourceFacts (h0 ++ [e0]) e0.after := by
  obtain ⟨-, path⟩ := CallSetup.last_segment (pre := h0) (e := e0) inv.reached
  cases path with
  | nil => exact src
  | @cons k d u es tail v step allow rest =>
    exact Sub.Kept.src_prefix src (pre := h0 ++ [e0]) (e := ⟨e0.after, d, u, es⟩) (tail := tail)
      (by simp)

/-- `Receive.inv_step_source` with the source facts at the edge's source. -/
theorem inv_step_source {h s w front e back} (inv : InvSrc h s w)
    (split : h = front ++ e :: back) : ∃ c, InvSrc front e.before c := by
  obtain ⟨c, i⟩ := Receive.inv_step_source inv.toInvariant split
  exact ⟨c, i, Sub.Kept.src_prefix inv.src split⟩

/-- `Receive.archive_step` with the source facts just after the edge. -/
theorem archive_step {h s w front e back} (inv : InvSrc h s w)
    (split : h = front ++ e :: back) : ∃ v, InvSrc (front ++ [e]) e.after v := by
  obtain ⟨v, i⟩ := Receive.archive_step inv.toInvariant split
  subst split
  exact ⟨v, i, src_after inv.toInvariant inv.src⟩

/-! ## The AES open's result from the setup at the CALL -/

/-- `Receive.record_open_history` with `AuthSrc`: the setup at the CALL's history comes from its
source facts, which `InvSrc` carries to every prefix. -/
theorem record_open_history_src {pre post e t w keys index} {f : Frame} (finish : Bool)
    (inv : InvSrc (pre ++ e :: post) t w) (call : CryptoCall .aesGcm e 0x40125b)
    (pc : e.before.RIP = 0x401256)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40125b ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40125b ∧ reg t .rsp = reg e.before .rsp)
    (cert : ImageCertificate .aesGcm) (auth : AuthSrc)
    (keysIn : keysAt e.before keys) (body : bytesAt e.before 0x4510c0 f.body)
    (size : 8 ≤ f.body.size ∧ f.body.size ≤ 1048)
    (iv : bytesAt e.before (Control.phaseSP + 0x1e0) (nonce (if finish then 1 else 0) index))
    (keyPtr : reg e.before .rdi = 0x451060) (ivPtr : reg e.before .rsi = Control.phaseSP + 0x1e0)
    (aadPtr : reg e.before .rdx = 0x407000 + (if finish then OpenLabel.finish else .request).offset)
    (aadLen : reg e.before .rcx = 15) (dataPtr : reg e.before .r8 = 0x4510c8)
    (dataLen : reg e.before .r9 = f.body.size - 8) :
    OpenReturn t 0x4510c8 keys.req (nonce (if finish then 1 else 0) index)
      (if finish then endAAD else reqAAD) (f.body.extract 8 f.body.size) := by
  obtain ⟨old, before⟩ := inv_step_source inv (front := pre) (e := e) (back := post) rfl
  have machine := before.endpoint.refined.machine
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401256 → r.2.1 = 0x30001240 := by decide +kernel
  have entry := row _ call.call (by rw [pc]; rfl)
  have site : e.before.RIP.toNat ∈ Crypto.openOp.sites := by rw [pc]; decide
  have setup : Crypto.SetupAt Crypto.openOp pre := auth.1 before
  obtain ⟨a, seen⟩ := (setup before.reached before.toInvariant site call entry).2.1
  have actual := openReturn (Crypto.AtCall.resultOfHistory_at .openGcm setup auth.2 inv.toInvariant
    site call entry inside returned cert a seen)
  obtain ⟨k, n, ad, d, buffer⟩ := record_observed finish machine call pc seen keysIn body size iv
    keyPtr ivPtr aadPtr aadLen dataPtr dataLen
  simpa only [buffer, k, n, ad, d] using actual

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc
