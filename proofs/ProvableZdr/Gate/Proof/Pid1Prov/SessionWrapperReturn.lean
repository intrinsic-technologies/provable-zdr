import ProvableZdr.Gate.Census.Prov.SpillRows
import ProvableZdr.Gate.Proof.Pid1Prov.RetContinuation

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup

private structure SessionWrapperReturn where
  ret : Nat
  continuation : Nat
  caller : Nat
  wrapper : Nat × List Instruction

private def sessionWrapperReturns : List SessionWrapperReturn := [
  ⟨0x400216, 0x4037aa, 0x4037a5, (0x400214, Wrappers.pre400214)⟩,
  ⟨0x400234, 0x4037de, 0x4037d9, (0x400232, Wrappers.pre400232)⟩,
  ⟨0x400234, 0x403802, 0x4037fd, (0x400232, Wrappers.pre400232)⟩,
  ⟨0x400234, 0x403826, 0x403821, (0x400232, Wrappers.pre400232)⟩,
  ⟨0x40034b, 0x40384e, 0x403849, (0x400349, Wrappers.pre400349)⟩,
  ⟨0x400297, 0x403865, 0x403860, (0x400295, Wrappers.pre400295)⟩,
  ⟨0x400272, 0x40389a, 0x403895, (0x400270, Wrappers.pre400270)⟩]

def sessionWrapperReturnPairs : List (Nat × Nat) :=
  sessionWrapperReturns.map fun row => (row.ret, row.continuation)

private theorem sessionWrapperReturns_checked : ∀ row ∈ sessionWrapperReturns,
    0x400000 ≤ row.ret ∧ row.ret < 0x407000 ∧
    Qemu.image.byte (0x23000 + (row.ret - 0x400000)) = 0xc3 ∧
    row.continuation < 2^64 ∧ ReleasePC.reached row.continuation = true ∧
    row.continuation ∈ sessionIngress ∧ sealValues row.continuation = [sealR15] ∧
    previousStart row.continuation = some row.caller ∧ ReleasePC.reached row.caller = true ∧
    row.caller ∈ sessionIngress ∧
    row.caller ∈ sealR15Sites ∧ row.wrapper ∈ loopWrappers ∧
    gateCallLength row.caller = some 5 ∧ relativeBranchAt row.caller = some (wrapperEntryPC row.wrapper) := by
  decide +kernel

/-- The early session wrapper RETs restore the caller's session base and output register. -/
theorem sessionWrapperRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (site : (s.RIP.toNat, (stackTop s).toNat) ∈ sessionWrapperReturnPairs)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (arch : TableArchive gateTable h)
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨row, listed, eq⟩ := List.mem_map.mp site
  obtain ⟨lo, hi, op, small, reached, ingress, sealFacts, prev, callerReached, source, sourceSeal, wrap, direct, target⟩ :=
    sessionWrapperReturns_checked row listed
  have ip : row.ret = s.RIP.toNat := congrArg Prod.fst eq
  have word : stackTop s = BitVec.ofNat 64 row.continuation := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact (congrArg Prod.snd eq).symm
  have next := retContinuation_lands inv on (ip ▸ lo) (ip ▸ hi) (ip ▸ op) run word
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on (ip ▸ lo) (ip ▸ hi) (ip ▸ op) run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned (ip ▸ lo) (ip ▸ hi) (ip ▸ op)
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have arrived : parentAt u (BitVec.ofNat 64 row.continuation) :=
    ⟨_, Control.activeContext active.1 active.2, next⟩
  obtain ⟨pre, rest, _, _, split, _, _, _, _, callerActive, _, previous, _, _, _, _⟩ :=
    ret_origin_of_slot inv on (ip ▸ lo) (ip ▸ hi) (ip ▸ op) run arrived head (live f member) top
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, prev] at previous
  have caller : f.edge.before.RIP.toNat = row.caller := (Option.some.inj previous).symm
  have facts := arch (pre := pre) (tail := rest) split callerActive (caller ▸ callerReached)
  have rbx := sessionIngressBase_of_table (ctx := ThreadContext.capture f.edge.before)
    (show f.edge.before.RIP.toNat ∈ sessionIngress from caller ▸ source) facts
  have r15 := sealR15_of_table (ctx := ThreadContext.capture f.edge.before)
    (show f.edge.before.RIP.toNat ∈ sealR15Sites from caller ▸ sourceSeal) facts
  have atHead : (callStack h).head? = some f := by rw [head]; rfl
  have saved := liveWrapperRegisters wrap inv machines atHead
    (show gateCallLength f.edge.before.RIP.toNat = some 5 from caller ▸ direct)
    (show relativeBranchAt f.edge.before.RIP.toNat = some (wrapperEntryPC row.wrapper) from caller ▸ target)
    (Control.activeContext on.1 on.2)
  have pos : (ThreadContext.capture u).RIP.toNat = row.continuation := by
    change u.RIP.toNat = row.continuation
    exact (congrArg BitVec.toNat next).trans (Nat.mod_eq_of_lt small)
  refine sessionIngressLanding (ctx := ThreadContext.capture u) (pos ▸ reached) (pos ▸ ingress)
    ((kept .rbx (by decide)).trans ((saved .rbx (by decide)).trans rbx)) ?_
  intro fact mem
  rw [pos, sealFacts] at mem
  obtain rfl := List.mem_singleton.mp mem
  apply exactValue_iff.mpr
  change (u.regValue .r15).toNat = 0x5510f1
  rw [(kept .r15 (by decide)).trans ((saved .r15 (by decide)).trans r15)]
  rfl

end ProvableZdr.Gate.Proof.Pid1Prov
