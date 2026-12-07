import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Public
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ScalarContinuation

/-! # The public-key call succeeds on every path entering its continuation -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Receive Sub.Kept Pid1Entries.Phase
open Sub.AttestIoctl.Key ProvableZdr.Gate.Contracts.Wire

private def publicReturnRow : Row where
  anchors := []
  returns := [Span.at 0x40191a]
  live := [Span.at 0x40191f]
  regs := [.rax]
  bytes := [(0x447bb0,0x447bb8)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem publicReturn_closed : publicReturnRow.closed = true := by kept_closed publicReturnRow

/-- Both the return code and the 65-byte size come from the public-key contract
on the archived call that actually returned to this instruction. -/
theorem public_success_at_return (auth : Crypto.AtCall Crypto.publicOp) (image : ImageCertificate .p256)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40191f) :
    success s ∧ wordAt s 0x447bb0 65 := by
  have held := Row.holds publicReturnRow publicReturn_closed (by simp [publicReturnRow])
    (fun p m => by
      obtain rfl := List.mem_singleton.mp m
      exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)) (by simp [publicReturnRow]) inv
  have onS : ∃ p ∈ publicReturnRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x40191f ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x40191f; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨g, e, v, rest, i, eq, src, dec, on, anch, regs, keep, _, _⟩ := held _ (here_of sel) onS
  rcases anch with ⟨_, p, mem, _⟩ | ⟨p, mem, _, old, _, _, ret, _, oldCall, _, onCall, live, back⟩
  · cases mem
  obtain rfl := List.mem_singleton.mp mem
  have caller : old.before.RIP = 0x40191a := pc_of_at rfl rfl onCall.1 onCall.2.1
  have rets : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x40191a → r.2.2 = 0x40191f := by decide +kernel
  have rpc : ret = 0x40191f := rets _ oldCall.call (by rw [caller]; rfl)
  have arrived : e.after.RIP.toNat = 0x40191f := by rw [back,rpc]; rfl
  obtain ⟨vA, after⟩ := attest_after_edge (e := e) (eq ▸ inv)
  have shape : (⟨e.before,.run i,e.after,e.events⟩ : Edge) = e := by cases e; simp_all
  obtain ⟨pre, call, mid, im, r, w0, split, orig, issued, target, _, _, inside, returned⟩ :=
    cryptoFirstReturnHistory live on.1 (anchor_step inv eq dec) (shape.symm ▸ after)
      (by rw [arrived]; decide) (by rw [arrived]; decide)
  have rEq : r = 0x40191f := target.symm.trans arrived
  cases rEq
  have tab : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x40191f →
      row.1 = 0x40191a ∧ row.2.1 = Crypto.publicOp.entry := by decide +kernel
  obtain ⟨site, entry⟩ := tab _ issued.call rfl
  have ip : call.before.RIP = 0x40191a := BitVec.toNat_inj.mp site
  change call.after.RIP.toNat = Crypto.publicOp.entry at entry
  have isP : im = .p256 := by
    obtain ⟨wrapper, text, loc⟩ := issued.image
    rw [entry, text] at loc
    cases im with
    | p256 => rfl
    | aesGcm => change 0x101d10 = 0x30000000 + wrapper.offset at loc; omega
    | hkdf => change 0x101d10 = 0x20000000 + wrapper.offset at loc; omega
  subst im
  obtain ⟨seed, seen⟩ := (auth.1 orig.reached orig (by rw [ip]; decide) issued entry).2.1
  obtain ⟨key, encoded⟩ := Option.isSome_iff_exists.mp seen.2.2
  rw [shape] at inside
  have full : Invariant installed (pre ++ call :: (mid ++ [e])) e.after vA := by
    simpa only [split,List.append_assoc,List.cons_append] using after
  obtain ⟨status, word, _⟩ := attest_public_result auth full ip issued inside returned image seen encoded
  have ptr := ((call_push orig.endpoint.refined.machine issued).registers .rcx (by decide)).trans
    (congrArg BitVec.toNat (public_regs orig (CallSetup.active issued) ip).1)
  rw [ptr, attestation_public_key_size encoded] at word
  have ax : s.regValue .rax = e.after.regValue .rax := regs _ (by decide)
  refine ⟨by simpa only [success,ax] using status, ?_⟩
  obtain ⟨_,found,_⟩ := inv.endpoint.pid1Process.task
  apply bytesAt_of_gateByte inv.endpoint.refined.machine found word
  intro j bound
  rw [Crypto.littleBytes_size] at bound
  exact keep _ ⟨(0x447bb0,0x447bb8), List.mem_singleton_self _, by dsimp; omega, by dsimp; omega⟩

end ProvableZdr.Gate.Proof.Pid1Crypto
