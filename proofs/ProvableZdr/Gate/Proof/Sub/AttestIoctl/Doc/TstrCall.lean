import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrDefs

/-! Relate the outer CALL, the saved stack slots and the nested CBOR header result. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup X86 X86Proofs AttestEnc
open MapMaxDraft (ArgsF Sep Apart FrameK HeadR)

/-- The CALL at either document-key site. -/
structure Entry (s A : KernelState) : Prop where
  sp : s.regValue .rsp = 0x4479d0
  regs : ∀ r : Syntax.Reg, r ≠ .rsp → A.regValue r = s.regValue r
  mem : ∀ z, z < 0x4479c8 ∨ 0x4479d0 ≤ z → Control.gateByte A z = Control.gateByte s z

theorem entry {h s w A i es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (site : s.RIP.toNat = 0x402f84 ∨ s.RIP.toNat = 0x403005)
    (step : Engine.step P s (.run i) = .next A es) :
    Entry s A ∧ A.RIP = 0x406060 ∧ A.regValue .rsp = 0x4479c8 ∧ Control.selected A := by
  have sp : s.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply inv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2)
    left
    change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
    rcases site with a | b <;> simp [*]
  obtain ⟨tbl, rip, spA, _, regs, mem⟩ := gate_call_direct_mem (target := 0x406060)
    inv.endpoint.refined.machine sel
    (by rcases site with h | h <;> rw [h] <;> decide +kernel)
    (by rcases site with h | h <;> rw [h] <;> decide +kernel) step (by rw [sp]; decide)
  rw [sp] at mem spA
  exact ⟨⟨sp, regs, mem⟩, rip, spA, selected_of_tables tbl sel⟩

theorem afterHead {h g w s A H : _} (arch : Invariant installed h g w) (sel : Control.selected g)
    (ent : Entry s A) (pro : Pro.call.holds A (snap g)) (head : HeadR g H)
    (landing : H.RIP = g.RIP + 5) {o d b raw pos} (args : ArgsF s o 16 d b raw pos) :
    let C := TCtx.mk A H o d b raw pos
    TFacts C ∧ FrameK s H o 16 d 0x1000 ∧ Post.p078.holds C (snap H) := by
  let C := TCtx.mk A H o d b raw pos
  obtain ⟨di, si, dec, fit, sep⟩ := args
  obtain ⟨og, dg, bg, oh, dh, bh, od, bo, bd⟩ := sep
  have spS : (s.regValue .rsp).toNat = 0x4479d0 := by rw [ent.sp]; rfl
  rw [spS] at og dg bg
  obtain ⟨pc, sp, bx, r14, argO, k, «slots»⟩ := pro
  simp only [snap_rip, snap_reg] at pc sp bx r14 argO
  have spG : (g.regValue .rsp).toNat = 0x447990 := by rw [sp]; rfl
  have dA : (A.regValue .rsi).toNat = d := by rw [ent.regs _ (by decide), si]
  have oA : (A.regValue .rdi).toNat = o := by rw [ent.regs _ (by decide), di]
  obtain ⟨_, r12, r13, r15, rsi, mem⟩ := k
  simp only [snap_reg] at rsi r12 r13 r15
  have argsG : ArgsF g 0x447998 0x18 d b raw pos := by
    refine ⟨by rw [argO]; rfl, by rw [rsi]; exact dA, ?_, fit, ?_⟩
    · refine MapMaxDraft.decAt_of_same arch.endpoint.refined.machine sel (fun z range => ?_) dec
      have hi : 0x4479d0 ≤ z := by rcases range with h | h <;> omega
      exact (mem z (.inr (by omega))).trans (ent.mem z (.inr hi))
    · unfold MapMaxDraft.Sep
      rw [spG]
      exact ⟨by decide, by omega, by omega, by decide, dh, bh, .inl (by omega), .inr (by omega), bd⟩
  obtain ⟨abi, frame, result⟩ := head _ _ _ _ _ argsG
  have slot {z} (lo : 0x4479b0 ≤ z) (hi : z < 0x4479c8) :
      Control.gateByte H z = Control.gateByte g z :=
    frame z (by omega) (by omega) (by rw [spG]; omega)
  have slotsH : ProSlots A (snap H) :=
    ⟨AW.mono (fun z lo hi => slot (by omega) (by omega)) «slots».1,
     AW.mono (fun z lo hi => slot (by omega) (by omega)) «slots».2.1,
     AW.mono (fun z lo hi => slot (by omega) (by omega)) «slots».2.2⟩
  refine ⟨⟨oA, dA, og, dg, oh, dh, bh, od, bo, bd, result, slotsH⟩, ?_, ?_⟩
  · intro z _ noD noS
    rw [spS] at noS
    exact (frame z (by omega) noD (by rw [spG]; omega)).trans
      ((mem z (by omega)).trans (ent.mem z (by omega)))
  · refine ⟨by rw [snap_rip, landing, pc]; rfl, ⟨(abi .rsp (by decide)).trans sp,
      (abi .rbx (by decide)).trans bx, (abi .r14 (by decide)).trans r14,
      ⟨(abi .r12 (by decide)).trans r12, (abi .r13 (by decide)).trans r13,
       (abi .r15 (by decide)).trans r15⟩, (fun _ _ _ => rfl)⟩, fun _ _ => rfl⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
