import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestSpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsArms
import ProvableZdr.Gate.Census.Rows.F4011a0P07

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census CallSetup
open Sub.Kept

/-- The sign flag consumed by the main REQ/END branch is the sign of its returned RAX. -/
theorem failSign {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400ea5) (run : Engine.step P s (.run i) = .next u es)
    (taken : u.RIP = 0x401005) : (s.regValue .rax).msb = true := by
  obtain ⟨_, _, _, dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x400ea5) (cc := 8) (d := 0x15a)
    (T := 0x401005) (F := 0x400eab) inv.endpoint.refined.machine sel pc (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) run
  have sf : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true := by
    cases fl : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rw [fl, taken] at dest; exact absurd dest (by decide)
    | true => exact fl
  obtain ⟨_, e, _, _, _, _, src, _, active, ip, st, _, cap⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp
      ProvableZdr.Gate.Proof.Pid1Entries.State.cmp_history)
      (Invariant.prefixMachineInv inv) (Pid1Phase.prior_transfers inv) inv sel
      0x400ea2 0x400ea5 pc (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  obtain ⟨eff, ext⟩ := plain F400980P1.row400ea2 src.endpoint.refined.machine active ip st (fun _ => rfl)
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
  rw [value, RegRows.R400980P1.reg400ea2 src active (congrArg BitVec.toNat ip) st .rax (by decide)]
  exact sf

/-- The shared failure epilogue, restricted to the REQ/END caller. -/
def FailureExit : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4057dd →
    chain <+: callSites h → ∃ next, (monAt installed h).session.phase = .sending fail next

private theorem statusRax_never : ∀ p ∈ statusRax.dead, Never p := by
  intro p mem
  apply State.dead_never walkPremises.coverage (fun inv => parts_of_inv inv)
  rcases List.mem_cons.mp mem with rfl | rest
  · decide
  · obtain rfl := List.mem_singleton.mp rest
    decide

/-- A taken sign branch in gate_main came from gate_phase's negative exit.
The epilogue and the two wipes preserve its sending phase. -/
theorem requestFailSending_of_exit (failure : FailureExit) : RequestFailSending := by
  intro h s w i u es inv sel pc run taken
  have sign := failSign inv sel pc run taken
  have onV : ∃ p ∈ restored.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400ea2, 0x400ea5, []⟩, by simp [restored], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨hV, v, _, _, invV, selV, stV, pV, regsV, keepV⟩ :=
    Weights.resultSource restored restored_closed rfl rfl rfl (by simp [restored])
      (by decide +kernel) inv sel onV
  obtain ⟨_, pmV, vOn⟩ := pV
  obtain rfl := List.mem_singleton.mp pmV
  have ipV : v.before.RIP = 0x400043 := BitVec.eq_of_toNat_eq (rip_of_on vOn).1
  have onU : ∃ p ∈ saved.live, onSpan hV (ThreadContext.capture v.before) p :=
    ⟨⟨0x40002d, 0x400043, [0x400e9d]⟩, by simp [saved],
      by change _ ≤ v.before.RIP.toNat; rw [ipV]; decide,
      by change v.before.RIP.toNat ≤ _; rw [ipV]; decide, vOn.2.2⟩
  obtain ⟨hU, u0, _, _, invU, selU, stU, pU, regsU, keepU⟩ :=
    Weights.resultSource saved saved_closed rfl rfl rfl (by simp [saved])
      (by decide +kernel) invV selV onU
  obtain ⟨_, pmU, uOn⟩ := pU
  obtain rfl := List.mem_singleton.mp pmU
  have ipU : u0.before.RIP = 0x40002a := BitVec.eq_of_toNat_eq (rip_of_on uOn).1
  have onT : ∃ p ∈ statusRax.live, onSpan hU (ThreadContext.capture u0.before) p :=
    ⟨⟨0x400025, 0x40002a, [0x400e9d]⟩, by simp [statusRax],
      by change _ ≤ u0.before.RIP.toNat; rw [ipU]; decide,
      by change u0.before.RIP.toNat ≤ _; rw [ipU]; decide, uOn.2.2⟩
  obtain ⟨_, t, _, _, invT, selT, stT, pT, regsT, keepT⟩ :=
    Weights.resultSource statusRax statusRax_closed rfl rfl rfl statusRax_never
      (by decide +kernel) invU selU onT
  obtain ⟨p, pm, on⟩ := pT
  simp only [statusRax, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl
  · have ipT : t.before.RIP = 0x4057dd := BitVec.eq_of_toNat_eq (rip_of_on on).1
    obtain ⟨next, sent⟩ := failure invT selT ipT on.2.2
    exact ⟨next, keepV _ _ (keepU _ _ (keepT _ _ sent))⟩
  · have ipT : t.before.RIP = 0x4030e0 := BitVec.eq_of_toNat_eq (rip_of_on on).1
    have zero := (F4011a0P07.row4030e0.step invT.endpoint.refined.machine selT ipT stT).1.writes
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

end ProvableZdr.Gate.Proof.Pid1Entries.Request
