import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxWalk

/-! # `Dec::map_max(1)` (`0x4062b0`)

`mapMaxLegP`: the contract for `map_max`, as `MapMaxLegP` (`MapMaxStatement.lean`: `MapMaxLeg`
with the reported fixes), with `head`'s contract `HeadLegP` crossing the inner CALL at `0x4062bd`.
At a RET (`0x4062f6` `Err`, `0x406304` `Ok`) `ret_split` gives the outer CALL (`0x402f52` or
`0x402fd3`, `rsp = 0x4479d0`) and the body; the body is `walk`ed from the CALL's after-state
(`mapMax_initial`), and the RET gives the relation (`live_exit`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup
open ProvableZdr.Gate.Proof.AttestEnc

/-- The outer CALL lands in `map_max`'s own frame. -/
private theorem mapMax_initial {h c j} {e : Edge} (inv : Invariant installed h e.before c)
    (sel : Control.selected e.before)
    (site : e.before.RIP.toNat = 0x402f52 ∨ e.before.RIP.toNat = 0x402fd3)
    (sp : e.before.regValue .rsp = 0x4479d0)
    (step : Engine.step P e.before (.run j) = .next e.after e.events) : Lv e.before e.after := by
  obtain ⟨tables, rip, _⟩ := gate_call_direct_mem (target := 0x4062b0)
    inv.endpoint.refined.machine sel
    (by rcases site with h | h <;> rw [h] <;> decide +kernel)
    (by rcases site with h | h <;> rw [h] <;> decide +kernel) step (by rw [sp]; decide)
  exact ⟨Receive.selected_of_tables sel tables, by rw [rip]; decide,
    fun o d b raw pos ok => live_entry ok rfl inv sel site step⟩

/-- **`Dec::map_max(1)`.** -/
theorem mapMaxLegP (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (head : HeadLegP) : MapMaxLegP := by
  intro h0 e0 w0 i site inv0 sel0 ret _dec step mem chain
  have pcR : e0.before.RIP.toNat = 0x4062f6 ∨ e0.before.RIP.toNat = 0x406304 := by
    simpa using ret
  have retG : GateRet e0.before.RIP.toNat := by
    rcases pcR with r | r <;> rw [r] <;> exact ⟨by decide, by decide, by decide +kernel⟩
  obtain ⟨pre, f, body, c, j, split, stackEq, sitesEq, arch, selC, callPC, _, len, stC,
    interval, path, ext0, _, spRet⟩ := ret_split retAligned liveFrames inv0 sel0 retG step chain
  have siteMem : site = 0x402f52 ∨ site = 0x402fd3 := by simpa using mem
  have sitePC : f.edge.before.RIP.toNat = 0x402f52 ∨ f.edge.before.RIP.toNat = 0x402fd3 := by
    rw [callPC]; exact siteMem
  have five : f.length = 5 := by
    have h5 : gateCallLength site = some 5 := by
      rcases siteMem with rfl | rfl <;> decide +kernel
    rw [len] at h5
    exact Option.some.inj h5
  have frameEq : f = ⟨f.edge, 5⟩ := by
    cases f
    simp only at five
    rw [five]
  have sp : f.edge.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply arch.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext selC.1 selC.2)
    left
    change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4
    rcases sitePC with h | h <;> rw [h] <;> decide
  have first : Lv f.edge.before f.edge.after := mapMax_initial arch selC sitePC sp stC
  have invB : Invariant installed ((pre ++ [f.edge]) ++ body) e0.before w0 := by
    simpa [split] using inv0
  rcases walk retAligned liveFrames head (B := pre ++ [f.edge]) first interval path invB with
    ⟨_, ⟨_, _, liveE⟩, sels⟩ | ⟨g, rest, _, _, ab, _⟩
  · refine ⟨pre, f.edge, body, c, split, frameEq ▸ stackEq, sitesEq, arch, selC, callPC, ?_, ?_⟩
    · intro o d b raw pos args
      have ok : ArgsOK ⟨f.edge.before, o, d, b, raw, pos⟩ := ⟨args, sp⟩
      exact live_exit ok inv0 sel0 (liveE o d b raw pos ok) pcR step ext0 spRet
    · intro y my
      rcases List.mem_cons.mp my with rfl | m
      · exact selC
      · exact sels y m
  · simp at ab

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
