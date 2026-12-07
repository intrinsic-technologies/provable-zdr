import ProvableZdr.Gate.Contracts.CallSetup.AgreementSessionMachine
import ProvableZdr.Gate.Contracts.Receive.LoadAgreement
import ProvableZdr.Gate.Census.Rows.F4011a0P04

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P03 Census.F4011a0P04

private abbrev PreservesR15 := {row : FastEffectSite // ∀ s : KernelState,
  Component.reg 15 ∉ (row.effect s).components}

private def kept (row : FastEffectSite) (keep : ∀ s : KernelState,
    Component.reg 15 ∉ (row.effect s).components := by
      intro t
      first
      | (change Component.reg 15 ∉ [Component.mem _ _,.rip]; simp)
      | (change Component.reg 15 ∉ [Component.reg _,.rip]; decide)
      | (change Component.reg 15 ∉ [Component.reg _,.flags,.rip]; decide)
      | (change Component.reg 15 ∉ [Component.flags,.rip]; decide)) : PreservesR15 := ⟨row,keep⟩

private theorem keepsRegister {rows : List PreservesR15} {h s i u es} (m : Control.MachineControl h s)
    (act : Control.selected s) (site : s.RIP ∈ rows.map (fun r => r.val.pc))
    (step : Engine.step P s (.run i) = .next u es) : KernelTables s u ∧ u.regValue .r15 = s.regValue .r15 := by
  obtain ⟨row,_,pc⟩ := List.mem_map.mp site
  obtain ⟨eff,_,ext⟩ := row.val.step m act pc.symm step
  exact ⟨by unfold KernelTables; rw [ext],eff.agrees.agree (.reg 15) (row.property _) rfl⟩

private noncomputable def agreementRows : List PreservesR15 := [
  kept row40218e, kept row402197, kept row4021a0, kept row4021a9, kept row4021b2,
  kept row4021ba, kept row4021c2, kept row4021ca, kept row4021d6, kept row4021e2,
  kept row4021ea, kept row4021f6, kept row402202, kept row40220e, kept row40221a,
  kept row402226, kept row402232, kept row40223e, kept row40224a, kept row402256,
  kept row40225e, kept row402266, kept row40226e, kept row402276, kept row40227b,
  kept row402281]

private noncomputable def publicRows : List PreservesR15 := [
  kept row40228d, kept row40228f, kept row402292, kept row40229b, kept row40229e,
  kept row4022a0, kept row4022a4, kept row4022ac, kept row4022b1, kept row4022b9,
  kept row4022be, kept row4022c6, kept row4022ce, kept row4022d3, kept row4022d8,
  kept row4022e0, kept row4022e8, kept row4022f0, kept row4022f8, kept row402300,
  kept row402308, kept row402310, kept row402318, kept row402320, kept row402328,
  kept row402330, kept row402338, kept row402340, kept row402348, kept row402350,
  kept row402358, kept row402360, kept row402368, kept row402370, kept row402378,
  kept row402380, kept row402388, kept row402390, kept row402398, kept row4023a0,
  kept row4023a8, kept row4023b0, kept row4023b8, kept row4023c0, kept row4023c8,
  kept row4023d0, kept row4023d8, kept row4023e0, kept row4023e8, kept row4023f0,
  kept row4023f8, kept row402400, kept row402408, kept row402410, kept row402418,
  kept row402420, kept row402428, kept row402430, kept row402438, kept row402440,
  kept row402448, kept row402450, kept row402458, kept row402460, kept row402468,
  kept row402470, kept row402478, kept row402480, kept row402488, kept row402490,
  kept row402498, kept row4024a0, kept row4024a8, kept row4024b0, kept row4024b8,
  kept row4024c0, kept row4024c8, kept row4024d0, kept row4024d8, kept row4024e0,
  kept row4024e8, kept row4024f0, kept row4024f8, kept row402500, kept row402508,
  kept row402510, kept row402518, kept row402520]

/-- The argument setup at the ECDH call leaves R15 pointing at the session scalar. -/
theorem agreementCallerR15 (cover : GateTransferCoverage) {h s w} (frames : FramesAt h)
    (base : ∀ {pre rest t v}, h = pre ++ rest → FramesAt pre → Invariant installed pre t v →
      Control.selected t → t.RIP = 0x402187 → t.regValue .rbx = 0x44e040)
    (inv : Invariant installed h s w) (act : Control.selected s) (pc : s.RIP = 0x402288) :
    s.regValue .r15 = 0x451040 := by
  let Q (pre : List Edge) := FramesAt pre ∧ ∃ rest, h = pre ++ rest
  refine (field_of_path_steps_when (b := Receive.agreementPath) Q ?_ (fun _ prior => Receive.agreement_incoming cover prior)
    0 (fun _ t => t.regValue .r15 = 0x451040) (by decide +kernel)
    (fun view old => (Receive.register_view view .r15).trans old) ?_ ⟨frames,[],(List.append_nil h).symm⟩ inv
    (k := 27) (by decide) (by decide +kernel) ⟨_,Control.activeContext act.1 act.2,pc⟩).2
  · rintro hist e ⟨fr,rest,split⟩
    exact ⟨fr.prefix,e :: rest,by simpa [List.append_assoc] using split⟩
  · intro j _ hist t v i u es q prior sel ip prev run
    by_cases first : j.val = 0
    · rw [first] at ip
      have whereAt : t.RIP = 0x402187 := ip
      obtain ⟨eff,_,ext⟩ := row402187.step prior.endpoint.refined.machine sel whereAt run
      obtain ⟨rest,split⟩ := q.2
      have assigned : u.regValue .r15 = t.regValue .rbx + 0x3000 := eff.writes
      rw [base split q.1 prior sel whereAt] at assigned
      exact ⟨by unfold KernelTables; rw [ext],assigned⟩
    · have listed : ∀ k : Fin Receive.agreementPath.steps, k.val ≠ 0 →
          Receive.agreementPath.pc k.val ∈ agreementRows.map (fun r => r.val.pc) := by decide +kernel
      obtain ⟨tables,keep⟩ := keepsRegister prior.endpoint.refined.machine sel (ip ▸ listed j first) run
      exact ⟨tables,keep.trans (prev (by omega))⟩

theorem agreementCallerR15_when {Q : List Edge → Prop} (L : LateFacts Q) {h s w} (qh : Q h) (frames : FramesAt h)
    (base : ∀ {pre rest t v}, h = pre ++ rest → Q pre → FramesAt pre → Invariant installed pre t v →
      Control.selected t → t.RIP = 0x402187 → t.regValue .rbx = 0x44e040)
    (inv : Invariant installed h s w) (act : Control.selected s) (pc : s.RIP = 0x402288) :
    s.regValue .r15 = 0x451040 := by
  let W (pre : List Edge) := FramesAt pre ∧ ∃ rest, h = pre ++ rest
  refine (field_of_path_steps_when (b := Receive.agreementPath) W ?_
    (fun {pre _ _} w prior => by
      have wq : FramesAt pre ∧ ∃ rest, h = pre ++ rest := w
      obtain ⟨rest, split⟩ := wq.2
      exact Receive.agreement_incoming_on (L.past (L.within qh split)).transfers prior)
    0 (fun _ t => t.regValue .r15 = 0x451040) (by decide +kernel)
    (fun view old => (Receive.register_view view .r15).trans old) ?_ ⟨frames,[],(List.append_nil h).symm⟩ inv
    (k := 27) (by decide) (by decide +kernel) ⟨_,Control.activeContext act.1 act.2,pc⟩).2
  · rintro hist e ⟨fr,rest,split⟩
    exact ⟨fr.prefix,e :: rest,by simpa [List.append_assoc] using split⟩
  · intro j _ hist t v i u es q prior sel ip prev run
    by_cases first : j.val = 0
    · rw [first] at ip
      have whereAt : t.RIP = 0x402187 := ip
      obtain ⟨eff,_,ext⟩ := row402187.step prior.endpoint.refined.machine sel whereAt run
      obtain ⟨rest,split⟩ := q.2
      have assigned : u.regValue .r15 = t.regValue .rbx + 0x3000 := eff.writes
      rw [base split (L.within qh split) q.1 prior sel whereAt] at assigned
      exact ⟨by unfold KernelTables; rw [ext],assigned⟩
    · have listed : ∀ k : Fin Receive.agreementPath.steps, k.val ≠ 0 →
          Receive.agreementPath.pc k.val ∈ agreementRows.map (fun r => r.val.pc) := by decide +kernel
      obtain ⟨tables,keep⟩ := keepsRegister prior.endpoint.refined.machine sel (ip ▸ listed j first) run
      exact ⟨tables,keep.trans (prev (by omega))⟩

/-- All ordinary instructions on the ECDH result path preceding the second
public-key setup preserve R15, including both outcomes of the length check. -/
noncomputable def publicSessionSources : List (BitVec 64) :=
  0x4022a2 :: 0x402522 :: publicRows.map (fun r => r.val.pc)

theorem publicSource_keepsR15 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (site : s.RIP ∈ publicSessionSources) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .r15 = s.regValue .r15 := by
  simp only [publicSessionSources,List.mem_cons] at site
  rcases site with pc | pc | row
  · obtain ⟨ext,regs,_⟩ := (JumpForm.jcc8 4 0x34).step m sel (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,regs]⟩
  · obtain ⟨ext,regs,_⟩ := (JumpForm.jcc32 5 0x3ab).step m sel (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,regs]⟩
  · exact keepsRegister m sel row run

end ProvableZdr.Gate.Proof.CallSetup
