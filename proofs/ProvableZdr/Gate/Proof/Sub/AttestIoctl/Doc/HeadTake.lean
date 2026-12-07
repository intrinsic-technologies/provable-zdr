import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Take
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxStatement

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

open Take MapMaxDraft

/-- The two returning positions of take still have the original decoder register. -/
private theorem rsi_at_return {s t u h w i es} (inv : Invariant installed h t w)
    (sel : Control.selected t) (body : TBody s (snap t)) (ret : t.RIP.toNat ∈ takeRets)
    (step : Engine.step P t (.run i) = .next u es) : u.regValue .rsi = s.regValue .rsi := by
  obtain ⟨p, rip, _, args, _⟩ := body
  have ip : t.RIP = p.pc := rip
  have member : p.pc.toNat ∈ takeRets := ip ▸ ret
  have early : p.early = true := by
    cases p <;> first | rfl | contradiction
  have old : t.regValue .rsi = s.regValue .rsi := (args early).2.1
  simp only [takeRets, List.mem_cons, List.not_mem_nil, or_false] at ret
  rcases ret with r | r
  · exact (Sub.Kept.RegRows.R406010.reg40602e inv sel r step .rsi (by decide)).trans old
  · exact (Sub.Kept.RegRows.R406010.reg40604a inv sel r step .rsi (by decide)).trans old

private theorem takeLegWithRsi (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) :
    LegS [0x405f35, 0x405f6f, 0x405fa8] [0x40602e, 0x40604a]
      (fun s u => u.regValue .rsi = s.regValue .rsi ∧ TakeR s u) :=
  leg_core retAligned liveFrames (R := fun s u => u.regValue .rsi = s.regValue .rsi ∧ TakeR s u) (fun s t => TBody s (snap t))
    (fun site mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> decide +kernel)
    (fun r mem => by
      simp only [takeRets, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact ⟨by decide, by decide, by decide +kernel⟩)
    (by decide)
    (fun inv sel site st => take_enter inv sel site st)
    (fun _ {_ t _} inv sel body => by
      obtain ⟨p, rip, _⟩ := body
      exact dec_solo inv sel (by rw [show t.RIP = p.pc from rip]; exact p.dec))
    (fun s {t u} view body => by
      show TBody s (snap u)
      rw [snap_of_view view]
      exact body)
    (fun _ {_ _ _ _ _ _ _ _} inv invU sel body notRet st => take_step inv invU sel body notRet st)
    (fun _ _ body _ r mem => by
      obtain ⟨_, _, saved, _⟩ := body
      exact saved r mem)
    (fun _ {_ _ _ _ _ _} inv sel body ret step ext _ =>
      ⟨rsi_at_return inv sel body ret step, take_exit inv sel body ret ext⟩)

/-- Frame, preserved registers and returned slice of the nested decoder. -/
theorem takeLeg (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn) :
    LegP [0x405f35, 0x405f6f, 0x405fa8] [0x40602e, 0x40604a]
      (fun s u => CalleeSaved s u ∧ u.regValue .rsi = s.regValue .rsi ∧ TakeR s u) := by
  intro h e w i site inv sel ret dec step mem chain
  obtain ⟨pre, call, body, c, cut, stack, sites, arch, on, pc, saved, rel, selected⟩ :=
    takeLegWithRsi aligned frames inv sel ret dec step mem chain
  exact ⟨pre, call, body, c, cut, stack, sites, arch, on, pc, ⟨saved, rel⟩, selected⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
