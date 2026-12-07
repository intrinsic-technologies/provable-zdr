import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsResultRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsOutcomes
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsReadyKeys
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsRejections

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census CallSetup
open Sub.Kept

namespace Weights

/-- The sign flag consumed by the main WEIGHTS branch is the sign of its returned RAX. -/
theorem failSign {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e1d) (run : Engine.step P s (.run i) = .next u es)
    (taken : u.RIP = 0x40114b) : (s.regValue .rax).msb = true := by
  obtain ⟨_, _, _, dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x400e1d) (cc := 8) (d := 0x328)
    (T := 0x40114b) (F := 0x400e23) inv.endpoint.refined.machine sel pc (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) run
  have sf : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true := by
    cases fl : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rw [fl, taken] at dest; exact absurd dest (by decide)
    | true => exact fl
  obtain ⟨_, e, _, _, _, _, src, _, active, ip, st, _, cap⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp
      ProvableZdr.Gate.Proof.Pid1Entries.State.cmp_history)
      (Invariant.prefixMachineInv inv) (Pid1Phase.prior_transfers inv) inv sel
      0x400e1a 0x400e1d pc (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  obtain ⟨eff, ext⟩ := plain F400980P1.row400e1a src.endpoint.refined.machine active ip st (fun _ => rfl)
  have same := cap (Receive.selected_of_tables active (by unfold CryptoBridge.KernelTables; rw [ext]))
  have flags : s.RFLAGS = e.after.RFLAGS := congrArg ThreadContext.RFLAGS same
  have value : s.regValue .rax = e.after.regValue .rax := congrArg (fun c : ThreadContext => c.get .rax) same
  have sign : (StatusFlags.ofRFLAGS e.after.RFLAGS).SF = (e.before.regValue .rax).msb := by
    have a : (testFlags (e.before.regValue .rax &&& e.before.regValue .rax)).Allows
        (StatusFlags.ofRFLAGS e.after.RFLAGS) := eff.flags
    have sf0 := a.2.2.2.2.1
    change (StatusFlags.ofRFLAGS e.after.RFLAGS).SF = (e.before.regValue .rax &&& e.before.regValue .rax).msb at sf0
    simpa only [BitVec.and_self] using sf0
  rw [flags, sign] at sf
  rw [value, RegRows.R400980P1.reg400e1a src active (congrArg BitVec.toNat ip) st .rax (by decide)]
  exact sf

/-- The shared failure epilogue, restricted to the WEIGHTS caller. -/
def FailureExit : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4057dd →
    chain <+: callSites h → (monAt installed h).session.phase = .sending fail .paused

end Weights
open Weights

/-- A taken sign branch in gate_main came from gate_phase's negative exit.
The epilogue and the two wipes preserve its sending phase. -/
theorem weightsFailSending_of_exit (failure : Weights.FailureExit) : WeightsFailSending := by
  intro h s w i u es inv sel pc run taken
  have sign := failSign inv sel pc run taken
  have onV : ∃ p ∈ restoredRax.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400dc3, 0x400e1d, []⟩, by simp [restoredRax], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨hV, v, _, _, invV, selV, stV, pV, regsV, keepV⟩ :=
    resultSource restoredRax restoredRax_closed rfl rfl rfl (by simp [restoredRax])
      (by decide +kernel) inv sel onV
  obtain ⟨_, pmV, vOn⟩ := pV
  obtain rfl := List.mem_singleton.mp pmV
  have ipV : v.before.RIP = 0x400043 := BitVec.eq_of_toNat_eq (rip_of_on vOn).1
  have onU : ∃ p ∈ savedR11.live, onSpan hV (ThreadContext.capture v.before) p :=
    ⟨⟨0x40002d, 0x400043, [0x400dbe]⟩, by simp [savedR11],
      by change _ ≤ v.before.RIP.toNat; rw [ipV]; decide,
      by change v.before.RIP.toNat ≤ _; rw [ipV]; decide, vOn.2.2⟩
  obtain ⟨hU, u0, _, _, invU, selU, stU, pU, regsU, keepU⟩ :=
    resultSource savedR11 savedR11_closed rfl rfl rfl (by simp [savedR11])
      (by decide +kernel) invV selV onU
  obtain ⟨_, pmU, uOn⟩ := pU
  obtain rfl := List.mem_singleton.mp pmU
  have ipU : u0.before.RIP = 0x40002a := BitVec.eq_of_toNat_eq (rip_of_on uOn).1
  have onT : ∃ p ∈ resultRax.live, onSpan hU (ThreadContext.capture u0.before) p :=
    ⟨⟨0x400025, 0x40002a, [0x400dbe]⟩, by simp [resultRax],
      by change _ ≤ u0.before.RIP.toNat; rw [ipU]; decide,
      by change u0.before.RIP.toNat ≤ _; rw [ipU]; decide, uOn.2.2⟩
  obtain ⟨_, t, _, _, invT, selT, stT, pT, regsT, keepT⟩ :=
    resultSource resultRax resultRax_closed rfl rfl rfl resultRax_never
      (by decide +kernel) invU selU onT
  obtain ⟨p, pm, on⟩ := pT
  simp only [resultRax, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl
  · have ipT : t.before.RIP = 0x4057dd := BitVec.eq_of_toNat_eq (rip_of_on on).1
    exact ⟨.paused, keepV _ _ (keepU _ _ (keepT _ _ (failure invT selT ipT on.2.2)))⟩
  · have ipT : t.before.RIP = 0x402bd8 := BitVec.eq_of_toNat_eq (rip_of_on on).1
    have zero := (F4011a0P06.row402bd8.step invT.endpoint.refined.machine selT ipT stT).1.writes
    have vreg : v.after.regValue .rax = v.before.regValue .r11 :=
      (F400014.row400043.step invV.endpoint.refined.machine selV ipV stV).1.writes
    have ureg : u0.after.regValue .r11 = u0.before.regValue .rax :=
      (F400014.row40002a.step invU.endpoint.refined.machine selU ipU stU).1.writes
    rw [regsV .rax (by decide), vreg, regsU .r11 (by decide), ureg, regsT .rax (by decide)] at sign
    change t.after.regValue .rax =
      ((t.before.regValue .rax).setWidth 32 ^^^ (t.before.regValue .rax).setWidth 32).setWidth 64 at zero
    simp only [BitVec.xor_self] at zero
    rw [zero] at sign
    exact absurd sign (by decide)

/-- A negative return at the WEIGHTS branch carries the parser's pending failure frame. -/
theorem weightsFailSending_holds (spill : SlotCalls.OutputSpill) : WeightsFailSending := by
  have entry : Receive.WeightsEntry := weightsEntry_of_spill_all spill
  intro h s w i u es inv sel pc run taken
  exact weightsFailSending_of_exit (failureSource entry (openRejected entry) (headerRejected entry))
    inv sel pc run taken

/-- The READY seal call sends the frame sealed under the reply key stored in PID 1. -/
theorem readyCallSending_holds (spill : SlotCalls.OutputSpill) : ReadyCallSending :=
  readyCallSending_of_fall (readyFall_of_spill spill)

end ProvableZdr.Gate.Proof.Pid1Entries
