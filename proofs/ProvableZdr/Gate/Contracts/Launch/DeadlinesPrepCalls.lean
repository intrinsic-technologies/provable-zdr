import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

/-! # CALL helpers for the request-prep region (`0x402bfc`, `0x402c62`, and the 5 direct calls)

Provides:
* `prep_memset1_call` (`0x402bfc`) and `prep_memset2_call` (`0x402c62`): indirect GOT calls to
  `memset` (`0x4066d0`) with exact return-slot and backing-store bounds.
* `prep_direct_call_step`: generic helper for the 5 direct calls (`0x402c16`, `0x402c2e`,
  `0x402c3f`, `0x403379`, `0x403409`) to `pipe2`, `write`, and `close`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Indirect `memset` CALL helpers (`0x402bfc` and `0x402c62`) -/

private theorem prep_memset_call_aux {h s i u es}
    (pc : BitVec 64) (rel : BitVec 32) (retPC : BitVec 64)
    (loc : Control.Location) (placed : Control.locate pc = some loc)
    (text : ∀ x ∈ codeRange pc (encodeCallM64 (.rip rel)), x ∈ Img.code)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (single : pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree (encodeCallM64 (.rip rel)) = true)
    (short : (encodeCallM64 (.rip rel)).length < 2^32)
    (hret : pc + BitVec.ofNat 64 (callMemLen (.rip rel)) = retPC)
    (hcallLen : gateCallLength pc.toNat = some 6)
    (hne : pc.toNat ≠ 0x400083)
    (hguard : ∀ st, Control.guards pc st loc.body →
      ForAllInputs (DataCallMemPre pc (.rip rel)) st ∧
      (callEffect (callMemPtr pc (.rip rel)) retPC st).rip = 0x4066d0)
    (m : Control.MachineControl h s) (solo : Solo pid1 s)
    (atPC : s.RIP = pc) (hrsp : s.regValue .rsp = 0x4479d0)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x4066d0 ∧ u.regValue .rsp = 0x4479c8 ∧
      SlotWord u retPC ∧
      (∀ g : BitVec 5, g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g]) ∧
      (∃ xs, u.external = {s.external with backing := (Cleanup.applyByteStores
          (LinuxUserProofs.Memory.space s.external) s.external.backing xs)} ∧
        ∀ x ∈ xs, 0x4479c8 ≤ x.1 ∧ x.1 < 0x4479d0) ∧
      stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, []⟩, 6⟩ ∧ es = [] := by
  have active := selected_of_solo_prep solo
  have gate := m.gateAt active (atPC ▸ lo) (atPC ▸ hi)
  have ready := gate.ready (atPC ▸ single) i
  obtain ⟨ref, user, _⟩ := m.user active
  have g0 := gate.pre (atPC.symm ▸ placed) i
  rw [atPC] at g0
  obtain ⟨guard, target⟩ := hguard _ g0
  have fetch := m.fetch active text
  obtain ⟨placedCode, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP _) s from atPC ▸ fetch)
    (refusalFree_ne_nil free) short
  have allow := refusal_of_codeAt s _ free placedCode low
  have ord := ordinary_of_accepted_effect ref user ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data pc (.rip rel) (by trivial) rfl rfl) _ _)
    fetch guard allow run
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data pc (.rip rel) (by trivial) rfl rfl) _ _)
    (StepExactAt.of_models (fun _ => call_m64_effect_exact_data pc (.rip rel) (by trivial) rfl rfl) _ _)
    fetch guard allow
  obtain ⟨huv, hes⟩ := Step.Result.next.inj (run.symm.trans step)
  subst huv; subst hes
  have hrip : u.RIP = 0x4066d0 := by
    have hr := holds.rip
    rw [hret] at hr
    exact hr.trans target
  have hrspU : u.regValue .rsp = 0x4479c8 := by
    have hw : u.regValue .rsp = s.regValue .rsp - 8 := holds.writes.1
    rw [hw, hrsp]; decide
  have hregs : ∀ g : BitVec 5, g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g] := by
    intro g hg
    exact holds.agrees.agree (.reg g) (by simpa [callEffect, pushEffect, Effect.components] using hg) rfl
  have hmem : memLoad u.external 0x4479c8 64 = retPC := by
    have hw : memLoad u.external (s.regValue .rsp - 8) 64 = pc + BitVec.ofNat 64 (callMemLen (.rip rel)) :=
      holds.writes.2
    rw [hrsp, hret] at hw
    exact hw
  have hxs : ∃ xs, u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing xs)} ∧
      ∀ x ∈ xs, 0x4479c8 ≤ x.1 ∧ x.1 < 0x4479d0 := by
    refine ⟨((callEffect (callMemPtr pc (.rip rel)) (pc + BitVec.ofNat 64 (callMemLen (.rip rel)))
      (attemptState s i.bits)).writes).flatMap writeBytes,
      back.trans (applyWrites_byteStores ..), ?_⟩
    intro x hx
    simp only [callEffect, pushEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      writeBytes] at hx
    rcases List.mem_append.mp hx with hbad | hgood
    · cases hbad
    · have hmem' : x ∈ writeBytes ⟨Operand.mem (s.regValue .rsp - 8),
          pc + BitVec.ofNat 64 (callMemLen (.rip rel))⟩ := hgood
      exact bytes_in_range (m := 0x4479c8) (by rw [hrsp]; decide) (by decide) x hmem'
  obtain ⟨xs, hext, hbounds⟩ := hxs
  have hkeep : u.external = {s.external with backing := u.external.backing} := by rw [hext]
  have hslot : SlotWord u retPC := SlotWord.of_memLoad m active hkeep hmem
  have soloU : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [hext])
  have sc : stackChange ⟨s, .run i, u, []⟩ = .push ⟨⟨s, .run i, u, []⟩, 6⟩ := by
    unfold stackChange
    simp only [active, ord, and_self, ↓reduceIte, atPC, hcallLen]
    have hne' : (pc.toNat == 0x400083) = false := beq_false_of_ne hne
    rw [hne']; rfl
  exact ⟨soloU, hrip, hrspU, hslot, hregs, ⟨xs, hext, hbounds⟩, sc, rfl⟩

theorem prep_memset1_call {h s i u es} (m : Control.MachineControl h s) (solo : Solo pid1 s)
    (atPC : s.RIP = 0x402bfc) (hrsp : s.regValue .rsp = 0x4479d0)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x4066d0 ∧ u.regValue .rsp = 0x4479c8 ∧
      SlotWord u 0x402c02 ∧
      (∀ g : BitVec 5, g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g]) ∧
      (∃ xs, u.external = {s.external with backing := (Cleanup.applyByteStores
          (LinuxUserProofs.Memory.space s.external) s.external.backing xs)} ∧
        ∀ x ∈ xs, 0x4479c8 ≤ x.1 ∧ x.1 < 0x4479d0) ∧
      stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, []⟩, 6⟩ ∧ es = [] :=
  prep_memset_call_aux 0x402bfc 0x46f6 0x402c02
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 63, 946, Img.Fn.f_4011a0.b63 Img.place_f_4011a0⟩
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x2bfc 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide)
    (by intro st g; exact (dl_lifted_pre g,10))
    m solo atPC hrsp run

theorem prep_memset2_call {h s i u es} (m : Control.MachineControl h s) (solo : Solo pid1 s)
    (atPC : s.RIP = 0x402c62) (hrsp : s.regValue .rsp = 0x4479d0)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x4066d0 ∧ u.regValue .rsp = 0x4479c8 ∧
      SlotWord u 0x402c68 ∧
      (∀ g : BitVec 5, g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g]) ∧
      (∃ xs, u.external = {s.external with backing := (Cleanup.applyByteStores
          (LinuxUserProofs.Memory.space s.external) s.external.backing xs)} ∧
        ∀ x ∈ xs, 0x4479c8 ≤ x.1 ∧ x.1 < 0x4479d0) ∧
      stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, []⟩, 6⟩ ∧ es = [] :=
  prep_memset_call_aux 0x402c62 0x4690 0x402c68
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 70, 967, Img.Fn.f_4011a0.b70 Img.place_f_4011a0⟩
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x2c62 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide)
    (by intro st g; exact (dl_lifted_pre g,11))
    m solo atPC hrsp run

/-! ## Generic direct CALL helper for `pipe2`, `write`, `close` -/

theorem prep_direct_call_step {h s i u es pc target retPC}
    (m : Control.MachineControl h s) (solo : Solo pid1 s)
    (atPC : s.RIP = pc) (hrsp : s.regValue .rsp = 0x4479d0)
    (measured : gateCallLength pc.toNat = some 5)
    (htarget : relativeBranchAt pc.toNat = some target)
    (hret : pc + 5 = retPC) (hne : pc.toNat ≠ 0x400083)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = target ∧ u.regValue .rsp = 0x4479c8 ∧
      SlotWord u retPC ∧
      (∀ g : BitVec 5, g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g]) ∧
      (∃ xs, u.external = {s.external with backing := (Cleanup.applyByteStores
          (LinuxUserProofs.Memory.space s.external) s.external.backing xs)} ∧
        ∀ x ∈ xs, 0x4479c8 ≤ x.1 ∧ x.1 < 0x4479d0) ∧
      stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, []⟩, 5⟩ ∧ es = [] := by
  have active := selected_of_solo_prep solo
  obtain ⟨row, _, atRow, hlen⟩ := gateCallSite_of_length (atPC ▸ measured)
  have hform : ∃ d, row.form = .relative d := by
    cases hf : row.form with
    | relative d => exact ⟨d, rfl⟩
    | throughRip _ => rw [hf] at hlen; cases hlen
    | throughR12 => rw [hf] at hlen; cases hlen
  obtain ⟨d, hform⟩ := hform
  have hes : es = [] := callRow_rel32_es_nil row m active atRow hform run
  subst hes
  obtain ⟨holds, stored⟩ := row.effect m active atRow run
  have hformLen : row.form.length = 5 := by rw [hform]; rfl
  have hrowPC : row.pc = pc := atRow.symm.trans atPC
  obtain ⟨task, live, _⟩ := m.user active
  have range := row.control
  rw [← atRow] at range
  have gate := m.gateAt active range.1 range.2.1
  have fetch := m.fetch active row.encoded
  have hvalid := row.valid
  have hpre := row.pre gate atRow i
  have hacc := row.accepted
  rw [hform] at fetch hvalid hpre hacc
  have short : (CallForm.relative d).encoding.length < 2^32 := by
    simp [CallForm.encoding, encodeCallRel32, immBytes]
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP _) s from atRow ▸ fetch)
    (refusalFree_ne_nil hacc) short
  have ord := ordinary_of_accepted_effect task live (gate.ready range.2.2 i)
    (StepEffectAt.of_models (fun hl => call_rel32_effect_step_data row.pc d (by rw [hl]; exact hvalid)) _ _)
    fetch hpre (refusal_of_codeAt s _ hacc encoded low) run
  have hxs : ∃ xs, u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing xs)} ∧
      ∀ x ∈ xs, 0x4479c8 ≤ x.1 ∧ x.1 < 0x4479d0 := by
    refine ⟨((callEffect (row.form.target row.pc) (BitVec.add row.pc (BitVec.ofNat 64 row.form.length))
      (attemptState s i.bits)).writes).flatMap writeBytes,
      stored.trans (applyWrites_byteStores ..), ?_⟩
    intro x hx
    simp only [callEffect, pushEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      writeBytes] at hx
    rcases List.mem_append.mp hx with hbad | hgood
    · cases hbad
    · have hmem' : x ∈ writeBytes ⟨Operand.mem (s.regValue .rsp - 8),
          BitVec.add row.pc (BitVec.ofNat 64 row.form.length)⟩ := hgood
      exact bytes_in_range (m := 0x4479c8) (by rw [hrsp]; decide) (by decide) x hmem'
  obtain ⟨xs, hext, hbounds⟩ := hxs
  have soloU : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [hext])
  have selU := selected_of_solo_prep soloU
  have hrspU : u.regValue .rsp = 0x4479c8 := by
    have hw : u.regValue .rsp = s.regValue .rsp - 8 := holds.writes.1
    rw [hw, hrsp]; decide
  have hmem : memLoad u.external 0x4479c8 64 = retPC := by
    have hw : memLoad u.external (s.regValue .rsp - 8) 64 =
        BitVec.add row.pc (BitVec.ofNat 64 row.form.length) := holds.writes.2
    rw [hrsp, hrowPC, hformLen] at hw
    exact hw.trans hret
  have hslot : SlotWord u retPC := SlotWord.of_memLoad m active (by rw [hext]) hmem
  have hregs : ∀ g : BitVec 5, g ≠ 4 → u.GPR[gprIndex g] = s.GPR[gprIndex g] :=
    fun g hg => row.register m active atRow run g hg
  have hrip : u.RIP = target := by
    have ht := (direct_call_target m active (atPC ▸ measured) run (target := u.RIP)
      ⟨_, Control.activeContext selU.1 selU.2, rfl⟩).2.2
    rw [atPC] at ht
    exact Option.some.inj (ht.symm.trans htarget)
  have sc : stackChange ⟨s, .run i, u, []⟩ = .push ⟨⟨s, .run i, u, []⟩, 5⟩ := by
    unfold stackChange
    simp only [active, ord, and_self, ↓reduceIte, atPC, measured]
    have hne' : (pc.toNat == 0x400083) = false := beq_false_of_ne hne
    rw [hne']; rfl
  exact ⟨soloU, hrip, hrspU, hslot, hregs, ⟨xs, hext, hbounds⟩, sc, rfl⟩

end ProvableZdr.Gate.Proof.Launch
