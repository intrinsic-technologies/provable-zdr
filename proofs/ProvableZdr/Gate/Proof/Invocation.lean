import ProvableZdr.Gate.CryptoBridge.Observation
import ProvableZdr.Gate.CryptoBridge.Entries
import ProvableZdr.Gate.Proof.ReleaseSites
import ProvableZdr.Gate.CryptoBridge.Frame
import ProvableZdr.Gate.CryptoBridge.Interval
import ProvableZdr.Gate.CryptoBridge.FootprintInterval
import ProvableZdr.Gate.CryptoBridge.Return

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate X86 X86.Machine X86.UserProcess LinuxUser LinuxUserProofs.Bridge

inductive CryptoImage | aesGcm | p256 | hkdf
  deriving DecidableEq

def CryptoImage.text : CryptoImage → CryptoBridge.Text
  | .aesGcm => CryptoBridge.aesText
  | .p256 => CryptoBridge.p256Text
  | .hkdf => CryptoBridge.hkdfText

/-- The real gate CALL, with its hardware-pushed continuation and callee stack. -/
structure CryptoCall (im : CryptoImage) (e : Edge) (ret : Nat) : Prop where
  run : ∃ inputs, e.decision = .run inputs ∧ Ordinary pid1 e.before inputs e.after
  events : e.events = []
  call : (e.before.RIP.toNat, e.after.RIP.toNat, ret) ∈ ReleasePC.cryptoCalls
  image : ∃ w : CryptoBridge.Wrapper, w.text = im.text ∧ e.after.RIP.toNat = w.text.base + w.offset
  saved : memory e.after pid1 (e.after.regValue .rsp).toNat 8 =
    some (octets (Hpke.be 8 ret).toList.reverse)
  stack : (e.after.regValue .rsp).toNat + 8 = (e.before.regValue .rsp).toNat

/-- The result buffer at the measured SysV entry. P-256 includes its length word;
seal appends its tag, and open may update the input buffer in place. -/
def CryptoImage.output (im : CryptoImage) (s : KernelState) : Nat × Nat :=
  let val := fun reg => (s.regValue reg).toNat
  match im with
  | .p256 => (val .rcx, val .r8)
  | .aesGcm => (val .r8, val .r9 + (if s.RIP.toNat = 0x30001380 then 16 else 0))
  | .hkdf => if s.RIP.toNat = 0x20001420 then (val .r9, 32) else (val .r8, val .r9)

/-- The six integer registers a SysV AMD64 callee preserves across a call. -/
def SysVPreserved {σ τ : Type} (initial : X86.State σ) (final : X86.State τ) : Prop :=
  ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], final.regValue g = initial.regValue g

/-- A certificate starts at the reached post-CALL state. Its stronger relations and
marked sites may depend on the image, the arguments and the actual invocation. -/
structure CertifiedInvocation [Bindings] (im : CryptoImage) (e : Edge) (ret : Nat) where
  boundary : ReturnBoundary
  ram : RamState
  final : RamState
  fuel : Nat
  watch : BitVec 64 → Prop
  forms : RamState → Prop
  live : RamState → KernelState → Prop
  watchesReturn : ∀ i < 8, watch (e.after.regValue .rsp + BitVec.ofNat 64 i)
  watchesOutput : ∀ i < (im.output e.after).2, watch (BitVec.ofNat 64 ((im.output e.after).1 + i))
  nearReturn : Prelude.nearReturn64Boundary ram = .ok boundary
  returnPC : boundary.rip.toNat = ret
  returnSP : boundary.rsp = e.before.regValue .rsp
  path : Path boundary fuel ram final
  entry : live ram e.after
  /-- The model's other accepted decisions include switches, child steps and peer traffic. -/
  cert : Certificate pid1 boundary (fun _ _ _ => True) forms live (CryptoBridge.Done pid1 boundary watch)
  formBytes : ∀ {r}, forms r → ∃ bytes, im.text.Site r.RIP.toNat bytes ∧
    CryptoBridge.HoldsBytes r.external r.RIP.toNat bytes
  active : ∀ {r k}, live r k → k.external.current = some pid1 →
    Ascon.AtCPU watch r k ∧ ∃ ref, k.external.userExecution? pid1 = some ref
  fetch : ∀ {r k}, live r k → k.external.current = some pid1 →
    ∀ {bytes}, im.text.Site r.RIP.toNat bytes → X86Proofs.CodeIn (codeRange k.RIP bytes) k
  parked : ∀ {r k}, live r k → k.external.current ≠ some pid1 →
    ∃ ctx space, CryptoBridge.Parked pid1 watch r k ctx space
  inside : ∀ {r k}, live r k → k.external.current = some pid1 →
    ¬ (k.RIP = boundary.rip ∧ k.regValue .rsp = boundary.rsp)
  wrapper : CryptoBridge.Wrapper
  wrapperImage : wrapper.text = im.text
  wrapperEntry : e.after.RIP.toNat = wrapper.text.base + wrapper.offset
  /-- Write list supplied by the image instance for this instruction and input. An instance
  identifies this function with its decoder's evaluated writes, including same-value stores. -/
  writes : KernelState → StepInputs → List X86Proofs.Write
  ownFrame : ∀ {r k i u}, live r k → Ordinary pid1 k i u →
    CryptoBridge.FootprintFrame (writes k i)
      (wrapper.writeFootprint (im.output e.after) (e.after.regValue .rsp).toNat
        (e.before.regValue .rsp).toNat) k u
  calleeSaved : SysVPreserved ram final
  /-- Tighter than `ownFrame`: no write reaches the invocation's own return slot or above. -/
  entryFrame : ∀ {r k i u}, live r k → Ordinary pid1 k i u →
    CryptoBridge.FootprintFrame (writes k i)
      (wrapper.writeFootprint (im.output e.after) (e.after.regValue .rsp).toNat
        (e.after.regValue .rsp).toNat) k u
  /-- PID 1, selected in user execution inside the call, is ready to step (`RunCorePid1`'s crypto
  branch). -/
  ready : ∀ {r k}, live r k → k.external.current = some pid1 →
    (k.external.task? pid1).map Task.phase = some .user → _root_.X86Proofs.ReadyToStepCore k

theorem CertifiedInvocation.measured {im e ret} [Bindings] (c : CertifiedInvocation im e ret)
    (w : CryptoBridge.Wrapper) (pc : e.after.RIP.toNat = w.text.base + w.offset) : c.wrapper = w := by
  have same := c.wrapperEntry.symm.trans pc
  generalize c.wrapper = actual at same ⊢
  cases actual <;> cases w <;> first | rfl | (exfalso; revert same; decide +kernel)

end ProvableZdr.Gate.Proof
