import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.LegCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxLive
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R405e70

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup MapMaxDraft
open AttestEnc (gateByte_of_ext)

abbrev headSites : List Nat := [0x406073, 0x4062bd, 0x406320]

/-- The RET only changes the instruction and stack pointers. The tag and payload
    have already been stored and the epilogue has restored the saved registers. -/
theorem result_of_return {h t w i u es} {a : KernelState}
    (inv : Invariant installed h t w) (sel : Control.selected t)
    (pc : t.RIP.toNat = 0x405fee) (step : Engine.step P t (.run i) = .next u es)
    (ext : u.external = t.external) (sp : u.regValue .rsp = a.regValue .rsp)
    (body : ∀ o d b raw pos, ArgsF a o 0x18 d b raw pos →
      HPos.fee.holds ⟨a, o, d, b, raw, pos⟩ t) : HeadR a u := by
  intro o d b raw pos args
  let E : Env := ⟨a, o, d, b, raw, pos⟩
  obtain ⟨_, (com : Com E t), _, bx, r14, r15, res⟩ := body o d b raw pos args
  have regs (r : X86.Syntax.Reg) (hr : r ≠ .rsp) : u.regValue r = t.regValue r :=
    Sub.Kept.RegRows.R405e70.reg405fee inv sel pc step r (by simpa using hr)
  have saved : CalleeSaved a u := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (regs _ (by decide)).trans bx
    · exact (regs _ (by decide)).trans com.rbp
    · exact (regs _ (by decide)).trans com.r12
    · exact (regs _ (by decide)).trans com.r13
    · exact (regs _ (by decide)).trans r14
    · exact (regs _ (by decide)).trans r15
    · exact sp
  obtain ⟨_, _, dec, _, ro, rd, rb, _, _, bend, od, bo, bd⟩ := args
  have mem : ∀ z, ¬ ((o ≤ z ∧ z < o+24) ∨ (d+16 ≤ z ∧ z < d+24) ∨
      ((a.regValue .rsp).toNat - 56 ≤ z ∧ z < (a.regValue .rsp).toNat)) →
      Control.gateByte t z = Control.gateByte a z := com.mem
  have frame : FrameK a u o 0x18 d 0x400 := by
    intro z noO noD noStack
    exact (gateByte_of_ext ext z).trans (mem z (by omega))
  refine ⟨saved, frame, ?_⟩
  rcases res with ⟨tag, m, v, p, major, word, posAt, spec, endPos, vlt, mlt⟩ | err
  · have machine := inv.endpoint.refined.machine
    have posLt : p < 2^64 := by change p ≤ raw.size at endPos; omega
    unfold MapMaxDraft.Apart at od bo bd
    have dec' : DecAt t d b raw p := by
      refine ⟨wordAt_same machine sel (fun j hj => mem _ (by omega)) dec.1,
        wordAt_same machine sel (fun j hj => mem _ (by omega)) dec.2.1,
        word_of_attest machine sel posLt posAt,
        (mem _ (by omega)).trans dec.2.2.2.1,
        bytesAt_same machine sel (fun j hj => mem _ (by omega)) dec.2.2.2.2⟩
    have majorNat : (UInt8.ofNat m).toNat = m := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt mlt]
    refine .inl ⟨(gateByte_of_ext ext _).trans tag, UInt8.ofNat m, v, p,
      (gateByte_of_ext ext _).trans major,
      mapMax_bytesAt_of_ext ext (word_of_attest machine sel vlt word),
      decAt_of_ext ext dec', ?_⟩
    simpa only [majorNat] using spec
  · exact .inr ((gateByte_of_ext ext _).trans err)

/-- Facts accumulated from the head CALL through the instruction immediately before RET. -/
def ReturnWalk : Prop :=
  ∀ {pre body : List Edge} {call : Edge} {c j t w},
    Invariant installed pre call.before c → Control.selected call.before →
    call.before.RIP.toNat ∈ headSites → call.decision = .run j →
    Engine.step P call.before (.run j) = .next call.after call.events →
    FrameInterval body [] → DispatcherPath call.after body t →
    Invariant installed (pre ++ call :: body) t w → t.RIP.toNat = 0x405fee →
    (∀ e ∈ body, Control.selected e.before) ∧
    ∀ o d b raw pos, ArgsF call.before o 0x18 d b raw pos →
      HPos.fee.holds ⟨call.before, o, d, b, raw, pos⟩ t

/-- Identify the five-byte CALL in this history, run the body proof, and return its result. -/
theorem headLegP_of_walk (aligned : Receive.Pid1RetAlignedOwn)
    (frames : Coverage.Pid1LiveFramesOwn) (walk : ReturnWalk) : HeadLegP := by
  intro h e w i site inv sel atRet _ step mem chain
  have pc : e.before.RIP.toNat = 0x405fee := by simpa using atRet
  have ret : GateRet e.before.RIP.toNat := by
    rw [pc]
    exact ⟨by decide, by decide, by decide +kernel⟩
  obtain ⟨pre, f, body, c, j, split, stack, sites, arch, on, callPC, decision, len, st,
    interval, path, ext, _, sp⟩ := ret_split aligned frames inv sel ret step chain
  have five : f.length = 5 := by
    have h5 : gateCallLength site = some 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> decide +kernel
    exact Option.some.inj (len.symm.trans h5)
  have frame : f = ⟨f.edge, 5⟩ := by cases f; simp_all
  obtain ⟨selected, result⟩ := walk arch on (callPC ▸ mem) decision st interval path
    (split ▸ inv) pc
  refine ⟨pre, f.edge, body, c, split, frame ▸ stack, sites, arch, on, callPC,
    result_of_return inv sel pc step ext sp result, ?_⟩
  intro edge member
  rcases List.mem_cons.mp member with rfl | m
  · exact on
  · exact selected edge m

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
