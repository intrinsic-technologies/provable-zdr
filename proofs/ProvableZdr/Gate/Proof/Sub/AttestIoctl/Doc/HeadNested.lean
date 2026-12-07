import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadCross
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadControl
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxCross

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

open MapMaxDraft

private theorem take_rets : All.allEntries.all (retOk 0x406010 [0x40602e, 0x40604a]) = true := by
  decide +kernel

private theorem unwrap_rets : All.allEntries.all (retOk 0x405e60 []) = true := by decide +kernel

private theorem unwrapLeg : LegP [0x405ffd] [] (fun _ _ => False) := by
  intro h e w i site inv sel ret
  cases ret

/-- A matched nested return can only be from take. The panic call at 0x405ffd
    enters a function whose census has no returning instruction. -/
theorem nested_return (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn)
    {P0 mid : List Edge} {call ret : Edge} {w}
    (inv : Invariant installed (P0 ++ call :: mid) ret.before w)
    (push : stackChange call = .push ⟨call, 5⟩) (interval : FrameInterval mid [])
    (pop : stackChange ret = .pop) (step : Engine.step P ret.before ret.decision = .next ret.after ret.events)
    (site : call.before.RIP.toNat ∈ innerSites) :
    (∃ t : TS, call.before.RIP = t.call) ∧
    (CalleeSaved call.before ret.after ∧ ret.after.regValue .rsi = call.before.regValue .rsi ∧
      Take.TakeR call.before ret.after) ∧ (∀ y ∈ call :: mid, Control.selected y.before) ∧
    ret.after.RIP = call.before.RIP + 5 ∧ Control.selected ret.after := by
  simp only [innerSites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with s | s | s | s
  · exact ⟨⟨.k4, BitVec.eq_of_toNat_eq s⟩, cross_leg (sites := [0x405f35, 0x405f6f, 0x405fa8]) (rets := [0x40602e, 0x40604a])
      (R := fun s u => CalleeSaved s u ∧ u.regValue .rsi = s.regValue .rsi ∧ Take.TakeR s u)
      aligned frames (takeLeg aligned frames)
      (callee := 0x406010) (by decide) (by decide +kernel) take_rets (by decide +kernel)
      (by decide +kernel) inv push interval pop step s⟩
  · exact ⟨⟨.k8, BitVec.eq_of_toNat_eq s⟩, cross_leg (sites := [0x405f35, 0x405f6f, 0x405fa8]) (rets := [0x40602e, 0x40604a])
      (R := fun s u => CalleeSaved s u ∧ u.regValue .rsi = s.regValue .rsi ∧ Take.TakeR s u)
      aligned frames (takeLeg aligned frames)
      (callee := 0x406010) (by decide) (by decide +kernel) take_rets (by decide +kernel)
      (by decide +kernel) inv push interval pop step s⟩
  · exact ⟨⟨.k2, BitVec.eq_of_toNat_eq s⟩, cross_leg (sites := [0x405f35, 0x405f6f, 0x405fa8]) (rets := [0x40602e, 0x40604a])
      (R := fun s u => CalleeSaved s u ∧ u.regValue .rsi = s.regValue .rsi ∧ Take.TakeR s u)
      aligned frames (takeLeg aligned frames)
      (callee := 0x406010) (by decide) (by decide +kernel) take_rets (by decide +kernel)
      (by decide +kernel) inv push interval pop step s⟩
  · exact (cross_leg (sites := [0x405ffd]) (rets := []) (R := fun _ _ => False) aligned frames unwrapLeg (callee := 0x405e60) (by decide) (by decide +kernel)
      unwrap_rets (by decide) (by decide +kernel) inv push interval pop step s).1.elim

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
