import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Contracts.CallSetup.PanicReturn
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import ProvableZdr.Gate.Proof.Pid1Prov.WrapperLive

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup

theorem retContinuation_lands {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat)
    (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3)
    (run : Engine.step P s (.run i) = .next u es)
    {k : BitVec 64} (saved : X86Proofs.stackTop s = k) : u.RIP = k := by
  exact (CallSetup.gate_ret_step inv.endpoint.refined.machine on lo hi opcode run).1.trans saved

/-- The getrandom RET restores the draw-loop row from its matched CALL.
The wrapper census keeps the saved registers through the syscall and resume. -/
theorem getrandomRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ip : s.RIP = 0x400157) (word : stackTop s = 0x401458)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (arch : TableArchive gateTable h)
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
    rw [ip]; decide +kernel
  have next := retContinuation_lands inv on lo hi opcode run word
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on lo hi opcode run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have arrived : parentAt u 0x401458 :=
    ⟨_, Control.activeContext active.1 active.2, next⟩
  obtain ⟨pre, body, _, _, split, _, _, before, _, callerActive, _, previous, _, _, _, sp⟩ :=
    ret_origin_of_slot inv on lo hi opcode run arrived head (live f member) top
  have caller : f.edge.before.RIP = 0x401453 :=
    BitVec.toNat_inj.mp (Option.some.inj (previous.symm.trans wrapper_previous_calls.1))
  have callerRsp := Census.phaseRsp_eq before.endpoint.refined.machine callerActive caller (by decide)
  have callRow := retryRegisters_of_table
    (ctx := ThreadContext.capture f.edge.before) (by change f.edge.before.RIP.toNat ∈ retryBody; rw [caller]; decide)
    (arch (pre := pre) (tail := body) split callerActive (by rw [caller]; decide +kernel))
  have atHead : (callStack h).head? = some f := by rw [head]; rfl
  have saved := liveWrapperRegisters
    (b := (0x400155, Wrappers.pre400155)) (by decide +kernel) inv machines atHead
    (by rw [caller]; decide +kernel) (by rw [caller]; decide +kernel)
    (Control.activeContext on.1 on.2)
  have bp : s.regValue .rbp = 0x4479f0 := (saved .rbp (by decide)).trans callRow.2.1
  have r12 : s.regValue .r12 = 0x447ac8 := (saved .r12 (by decide)).trans callRow.2.2.1
  have r13 : s.regValue .r13 = 0x447bb8 := (saved .r13 (by decide)).trans callRow.2.2.2
  apply drawLanding (ctx := ThreadContext.capture u)
  · change ReleasePC.reached u.RIP.toNat = true
    rw [next]; decide +kernel
  · change u.RIP.toNat ∈ retryBody
    rw [next]; decide +kernel
  · change u.RIP.toNat ≠ 0x401453
    rw [next]; decide
  · exact ⟨sp.trans callerRsp, (kept .rbp (by decide)).trans bp,
      (kept .r12 (by decide)).trans r12, (kept .r13 (by decide)).trans r13⟩

/-- The overflow panic CALL retires its stack before any gate RET.
Its numerical continuation is also a branch target from 0x403928. -/
theorem nonreturningRetExcluded {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ret : Pid1Phase.RetSuccessor s) (run : Engine.step P s (.run i) = .next u es) :
    u.RIP ≠ 0x405734 := by
  intro atContinuation
  obtain ⟨lo, hi, opcode⟩ := ret
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have dest := (gate_ret_step inv.endpoint.refined.machine on lo hi opcode run).1
  have saved := (live f member).stackTop_eq on top
  exact overflowPanicFrame_not_at_ret inv member opcode (saved.symm.trans (dest.symm.trans atContinuation))

end ProvableZdr.Gate.Proof.Pid1Prov
