import ProvableZdr.Gate.Proof.Pid1Prov.KillReturn
import ProvableZdr.Gate.Census.Prov.SpillRows

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup

def memsetContinuations : List (BitVec 64) := [0x402c02, 0x403910]

private theorem memsetCaller {dst caller : BitVec 64} (cont : dst ∈ memsetContinuations)
    (ip : previousStart dst.toNat = some caller.toNat) :
    dst = 0x402c02 ∧ caller = 0x402bfc ∨ dst = 0x403910 ∧ caller = 0x40390a := by
  simp only [memsetContinuations, List.mem_cons, List.not_mem_nil, or_false] at cont
  rcases cont with rfl | rfl
  · exact .inl ⟨rfl, BitVec.toNat_inj.mp (Option.some.inj
      (ip.symm.trans (show previousStart 0x402c02 = some 0x402bfc by decide +kernel)))⟩
  · exact .inr ⟨rfl, BitVec.toNat_inj.mp (Option.some.inj
      (ip.symm.trans (show previousStart 0x403910 = some 0x40390a by decide +kernel)))⟩

/-- The two constrained memset continuations retain the session base. The
scratch clear before 0x403910 also preserves the seal pointer word. -/
theorem memsetRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ip : s.RIP = 0x406714) (cont : u.RIP ∈ memsetContinuations)
    (frame : MemsetReturnFrame h s) (run : Engine.step P s (.run i) = .next u es) :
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
  rcases memsetCaller cont previous with ⟨request, caller⟩ | ⟨scratch, caller⟩
  · apply sessionReturnStoreLanding (ctx := ThreadContext.capture u) (d := 0x1030b1) (n := 4)
    · change (u.RIP.toNat, (0x1030b1 : BitVec 64), 4) ∈ sessionReturnStores
      rw [request]; decide
    · exact (kept .rbx (by decide)).trans (frame on ip f atHead (.inl caller)).1
  · obtain ⟨base, spill⟩ := frame on ip f atHead (.inr caller)
    refine sessionIngressLanding (ctx := ThreadContext.capture u)
      (by change ReleasePC.reached u.RIP.toNat = true; rw [scratch]; decide +kernel)
      (by change u.RIP.toNat ∈ sessionIngress; rw [scratch]; decide)
      ((kept .rbx (by decide)).trans base) ?_
    intro fact mem
    change fact ∈ sealValues u.RIP.toNat at mem
    rw [scratch, show sealValues ((0x403910 : BitVec 64).toNat) = [sealWord] by decide +kernel] at mem
    obtain rfl := List.mem_singleton.mp mem
    have word := spill caller
    exact sealWord_iff.mpr ⟨word.1, word.2.1, fun j lt => by
      simpa only [Control.gateByte, ext] using word.2.2 j lt⟩

end ProvableZdr.Gate.Proof.Pid1Prov
