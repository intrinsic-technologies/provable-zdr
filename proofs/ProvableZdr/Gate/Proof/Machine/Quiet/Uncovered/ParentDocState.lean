import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateSince
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.SendStateSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.StateStepSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

/-! # The state byte at the DOC copy's CALL

`docState_byte`: at gate_phase's ATTEST copy `CALL memcpy` (`0x40309a`) the state byte is 1.

Row `docState` holds there: PID 1's last anchor step was the state store `0x402d77`
(`movb $1, 0x1030a0(%rbx)`), and it has stayed on the ATTEST arm `0x402d7e .. 0x40309a` and the
callees it reaches from there (the encoder, the NSM ioctl wrapper and the CBOR decoders, each under
the chains of its CALL sites) since. The live spans are the positions reachable from the store's
successors that can reach the CALL (generated, crypto calls opaque). The row holds no bytes, so
`Row.holds_regs_src` applies with no hand steps. No live span holds a state writer
(`docState_off`), so the byte is the byte after the store (`since_byteS`), which is 1
(`writerValuesS`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser
open Sub.Kept
open LinuxUser.Machine (ThreadContext)

/-- From the state store `0x402d77` to the ATTEST copy's CALL `0x40309a`. -/
def docState : Row where
  anchors := [.at 0x402d77]
  live := [
    ⟨0x402d7e, 0x40309a, []⟩,
    ⟨0x4000e0, 0x4000f8, [0x402efc]⟩,
    ⟨0x406060, 0x406299, [0x402f84]⟩,
    ⟨0x406060, 0x406299, [0x403005]⟩,
    ⟨0x4062b0, 0x406304, [0x402f52]⟩,
    ⟨0x4062b0, 0x406304, [0x402fd3]⟩,
    ⟨0x406310, 0x40639b, [0x40304d]⟩,
    ⟨0x4063b0, 0x406407, [0x402df9]⟩,
    ⟨0x4063b0, 0x406407, [0x402e47]⟩,
    ⟨0x4063b0, 0x406407, [0x402e89]⟩,
    ⟨0x406520, 0x406577, [0x402e68]⟩,
    ⟨0x406520, 0x406577, [0x402eab]⟩,
    ⟨0x4066d0, 0x406714, [0x402d90]⟩,
    ⟨0x405e70, 0x405ffb, [0x406073, 0x402f84]⟩,
    ⟨0x405e70, 0x405ffb, [0x406073, 0x403005]⟩,
    ⟨0x405e70, 0x405ffb, [0x4062bd, 0x402f52]⟩,
    ⟨0x405e70, 0x405ffb, [0x4062bd, 0x402fd3]⟩,
    ⟨0x405e70, 0x405ffb, [0x406320, 0x40304d]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402df9]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402e47]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402e89]⟩,
    ⟨0x406410, 0x406516, [0x406536, 0x402e68]⟩,
    ⟨0x406410, 0x406516, [0x406536, 0x402eab]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402df9]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e47]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e89]⟩,
    ⟨0x4067f0, 0x40681e, [0x406560, 0x402e68]⟩,
    ⟨0x4067f0, 0x40681e, [0x406560, 0x402eab]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406073, 0x402f84]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406073, 0x403005]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd, 0x402f52]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd, 0x402fd3]⟩,
    ⟨0x406010, 0x40604a, [0x405f35, 0x406320, 0x40304d]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406073, 0x402f84]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406073, 0x403005]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd, 0x402f52]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd, 0x402fd3]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406320, 0x40304d]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406073, 0x402f84]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406073, 0x403005]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd, 0x402f52]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd, 0x402fd3]⟩,
    ⟨0x406010, 0x40604a, [0x405fa8, 0x406320, 0x40304d]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem docState_closed : docState.closed = true := by kept_closed docState

theorem docState_off : WritersOff docState = true := by decide +kernel

/-- **The state byte is 1 at the ATTEST copy's CALL.** -/
theorem docState_byte {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40309a) :
    Control.gateByte s stateAddr = some 1 := by
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have on : ∃ p ∈ docState.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x402d7e, 0x40309a, []⟩, List.mem_cons_self .., by show 0x402d7e ≤ s.RIP.toNat; omega,
      by show s.RIP.toNat ≤ 0x40309a; omega, List.nil_prefix⟩
  have holds := Row.holds_regs_src docState docState_closed
    (fun _ m => by rw [show docState.byHand = [] from rfl] at m; cases m) rfl
    (fun _ m => by rw [show docState.dead = [] from rfl] at m; cases m) inv src
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, byte⟩ :=
    since_byteS docState_off (stateStepS_of_spill Pid1Prov.outputSpill) inv src (holds _ here on)
  have src0 : SourceFacts h0 e0.before := src_prefix src eq
  have pc0 : e0.before.RIP.toNat = 0x402d77 := anchor_pc_src rfl rfl anch
  have stepE := anchor_step_src inv.reached eq dec
  rw [byte]
  exact (writerValuesS inv0 src0 sel0 stepE).1 pc0

end ProvableZdr.Gate.Proof.Pid1Entries.State
