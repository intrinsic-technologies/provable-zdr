import ProvableZdr.Gate.Proof.Sub.SealSite.ServingSites
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Serving
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ParentNoCall
import ProvableZdr.Gate.Contracts.Reply.ScalarEvents
import ProvableZdr.Gate.Contracts.Reply.ParentDispatch
import ProvableZdr.Gate.Contracts.Cleanup.RetrySilence
import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.Sub.SealSite.ServingStream
import ProvableZdr.Gate.Proof.Sub.SealSite.ServingHand
import ProvableZdr.Gate.Proof.Sub.SealSite.ServingClosed
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.OutputToClock
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1

/-! The serving cut before the reply seal. At the earlier launch call the source
invariant identifies the two keys and ready counter. The call pushes below both
buffers. The serving row then keeps their bytes, and the silent suffix keeps the cursor. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude X86Proofs CallSetup Sub.Kept
open Sub.Pid1OpenSites.Launch (PreClockCalls PostForkCalls LaunchStarting)
open WriteCensus

private theorem launch_push_apart {h s w a} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400eca) (served : ServCalls.Served a) :
    ¬ (WriteKind.call 5).MayWrite s a := by
  have bounds := Sub.Pid1Stack.rsp_in_of_selected (parts_of_inv inv).frames.2.1 sel
  rw [pc, show Sub.Pid1Stack.rspIn 0x400eca = (0x44bfa0, 0x44bfa0) by decide] at bounds
  have rsp : s.regValue .rsp = 0x44bfa0 :=
    BitVec.eq_of_toNat_eq (by simp only at bounds; show _ = 0x44bfa0; omega)
  have push : pushAddr s = 0x44bf98 := by
    change s.regValue .rsp - 8 = _
    rw [rsp]
    decide
  rintro ⟨j, small, rfl⟩
  rw [push] at served
  simp only [ServCalls.Served, BitVec.toNat_add, BitVec.toNat_ofNat] at served
  have lit : (0x44bf98 : BitVec 64).toNat = 0x44bf98 := by decide
  omega

private def ServingRawSuffix : Prop :=
  ∀ {h s w h0 e0 rest}, Invariant installed h s w → h = h0 ++ e0 :: rest →
    (∀ pre e tail, rest = pre ++ e :: tail → ∀ ctx, Here e.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ servRow.live ++ servRow.anchors, onSpan (h0 ++ e0 :: pre) ctx p) →
    rawAt installed h = rawAt installed (h0 ++ [e0])

private theorem serving_of_suffix (spill : SlotCalls.OutputSpill) (suffix : ServingRawSuffix)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x403aec) :
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next) := by
  have rip : s.RIP = 0x403aec := BitVec.eq_of_toNat_eq pc
  have atP : parentAt s 0x403aec := ⟨_, Control.activeContext sel.1 sel.2, rip⟩
  have chain := Sub.PhaseWindows.chain_at_clock inv
    (Sub.ChildAssembly.PostFork.launch_frames inv atP (by decide +kernel))
  have live : ∃ p ∈ servRow.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x403a61, 0x403aec, [0x400020, 0x400eca]⟩, by decide, ?_, ?_, chain⟩
    · show 0x403a61 ≤ s.RIP.toNat
      omega
    · show s.RIP.toNat ≤ 0x403aec
      omega
  obtain ⟨pre, e, w0, rest, i, split, source, run, selected, anchor, _, kept, stay, _⟩ :=
    Row.holds servRow serv_closed serv_hand (serv_calls spill) serv_never inv _ (here_capture sel) live
  have ip : e.before.RIP.toNat = 0x400eca := by
    rcases anchor with ⟨_, p, member, lo, hi, _⟩ | ⟨p, member, _⟩
    · simp only [servRow, List.mem_singleton] at member
      subst p
      change 0x400eca ≤ e.before.RIP.toNat at lo
      change e.before.RIP.toNat ≤ 0x400eca at hi
      omega
    · simp [servRow] at member
  obtain ⟨k, loaded, ⟨reqSize, repSize, req, rep⟩, ready, bound, counter⟩ :=
    source.endpoint.memory.serving selected.1 (by rw [ip]; decide)
  have step := Cleanup.reached_member_step inv.reached (e := e) (by rw [split]; simp)
  rw [run] at step
  have same (a : Nat) (inRange : ServCalls.Served a) :
      Control.gateByte s a = Control.gateByte e.before a :=
    (kept a (serv_Q ▸ inRange)).trans ((W400980P1.write400eca source selected
      (BitVec.eq_of_toNat_eq ip) step).1 a (launch_push_apart source selected ip inRange))
  have events := (ReceiveEndSilent.pid1_run_silent (parts_of_inv source).machine selected.1 step).1
  have anchor := Pid1Entries.Serving.vsockOut_quiet_append pre [e] (by
    intro x mem
    have eq : x = e := List.mem_singleton.mp mem
    simp [eq, events])
  have raw := (suffix inv split stay).trans (congrArg (fun outs => (channels outs).session) anchor)
  rw [split] at raw
  have cursor := Cut.cursor_of_suffix source (split ▸ inv) (congrArg records raw) raw
  subst w
  have has := Pid1Entries.Serving.hasKeys_append (e :: rest) loaded
  refine ⟨k, split ▸ has, ⟨reqSize, repSize, ?_, ?_⟩, ready, bound, ?_⟩
  · exact Receive.bytesAt_of_gateByte_eq req (by omega) fun j hj =>
      same _ (Or.inl ⟨by omega, by omega⟩)
  · exact Receive.bytesAt_of_gateByte_eq rep (by omega) fun j hj =>
      same _ (Or.inl ⟨by omega, by omega⟩)
  · have size := Crypto.littleBytes_size w0.next
    exact Receive.bytesAt_of_gateByte_eq counter (by omega) fun j hj =>
      same _ (Or.inr ⟨by omega, by omega⟩)

/-! ## The silent suffix after the launch call (inlined from the former `SealSite.ServingQuiet`,
since `sealServing_of` still uses `serv_suffix_quiet`) -/

/-- The same cut from the launch starting phase and the output-read spill word. -/
theorem sealServing_of_starting (spill : SlotCalls.OutputSpill) (starting : LaunchStarting)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x403aec) :
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next) :=
  serving_of_suffix spill (fun inv split stay => serv_suffix_raw starting inv split stay) inv sel pc

end ProvableZdr.Gate.Proof.Sub.SealSite
