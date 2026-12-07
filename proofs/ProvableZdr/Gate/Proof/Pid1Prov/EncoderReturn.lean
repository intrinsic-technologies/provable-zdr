import LinuxUserProofs.Step.Execution
import ProvableZdr.Gate.Census.Prov.FixedTable
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import X86Proofs.Refine.Regions

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup WriteCensus

def encoderCopyContinuations : List (BitVec 64) := [0x4063f6, 0x406566]

private theorem encoderCopyCaller {dst caller : BitVec 64} (cont : dst ∈ encoderCopyContinuations)
    (ip : previousStart dst.toNat = some caller.toNat) :
    caller = 0x4063f0 ∨ caller = 0x406560 := by
  simp only [encoderCopyContinuations, List.mem_cons, List.not_mem_nil, or_false] at cont
  rcases cont with rfl | rfl
  · exact .inl (BitVec.toNat_inj.mp (Option.some.inj
      (ip.symm.trans (show previousStart 0x4063f6 = some 0x4063f0 by decide +kernel))))
  · exact .inr (BitVec.toNat_inj.mp (Option.some.inj
      (ip.symm.trans (show previousStart 0x406566 = some 0x406560 by decide +kernel))))

private def object : PointerAlternative := ⟨none, ⟨⟨.phase, 0⟩, 0x5f8⟩⟩

private theorem checked : ∀ pc ∈ encoderCopyContinuations,
    pointerStoreAt pc.toNat = some ⟨.regDisp 3 16 8, [object]⟩ ∧
      ReleasePC.reached pc.toNat = true ∧ (wrapperState pc.toNat).isNone = true ∧
      pc.toNat ∉ sessionBlock ∧ pc.toNat ∉ drawPrelude ∧ pc.toNat ∉ retryBody ∧
      pc.toNat ∉ sessionIngress ∧ pc.toNat ∉ spillLive ∧ pc.toNat ∉ sealR15Sites ∧
      pc.toNat ∉ sealSpillSites ∧ pc.toNat ≠ 0x401450 ∧ pc.toNat ≠ 0x401458 := by
  intro pc listed
  simp only [encoderCopyContinuations, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl <;> exact ⟨rfl, by decide +kernel⟩

private theorem encoderCursorCovers {h s ctx} (rbx : ctx.get .rbx = 0x447a50) :
    object.object.Covers (.regDisp 3 16 8) h s ctx := by
  refine ⟨Control.phaseSP, ⟨_, rfl, rfl⟩, by decide, ?_⟩
  intro byte write
  obtain ⟨j, small, rfl⟩ := write
  change Control.phaseSP ≤ (ctx.get .rbx + 16 + BitVec.ofNat 64 j).toNat ∧
    (ctx.get .rbx + 16 + BitVec.ofNat 64 j).toNat < Control.phaseSP + 0x5f8
  rw [rbx, show ((0x447a50 : BitVec 64) + 16) = 0x447a60 from rfl,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  change 0x4479d0 ≤ (0x447a60 + j) % (2^64) ∧ (0x447a60 + j) % (2^64) < 0x447fc8
  rw [Nat.mod_eq_of_lt (show 0x447a60 + j < 2^64 by omega)]
  omega

/-- Both string encoders keep their object pointer across the measured copy. -/
theorem encoderCopyRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ip : s.RIP = 0x40681e) (cont : u.RIP ∈ encoderCopyContinuations)
    (base : EncoderReturnBase h s) (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [ip]; decide +kernel
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on lo hi opcode run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have atHead : (callStack h).head? = some f := by rw [head]; rfl
  have arrived : parentAt u u.RIP := ⟨_, Control.activeContext active.1 active.2, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, previous, _, _, _, _⟩ :=
    ret_origin_of_slot inv on lo hi opcode run arrived head (live f member) top
  have rbx := (kept .rbx (by decide)).trans (base on ip f atHead (encoderCopyCaller cont previous))
  obtain ⟨store, reached, wrapper, session, prelude, retry, ingress, spill, r15, spillWord, draw⟩ := checked _ cont
  refine table_of_pointer (ctx := ThreadContext.capture u) store List.mem_cons_self ?_
    (fixedLanding reached (Option.isNone_iff_eq_none.mp wrapper)
      session prelude retry ingress spill r15 spillWord draw)
  exact ⟨by simp [object, PointerAlternative.Case], fun p hit => by
    obtain rfl := List.mem_singleton.mp hit
    exact encoderCursorCovers rbx, by simp [PointerAlternative.Case]⟩

end ProvableZdr.Gate.Proof.Pid1Prov
