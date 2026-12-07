import ProvableZdr.Gate.Contracts.CallSetup.PendingPC
import ProvableZdr.Gate.Census.Forward
import ProvableZdr.Gate.Contracts.CallSetup.JumpCensus
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Proof.Machine.Pid1PhaseDefs
import ProvableZdr.Gate.Contracts.CallSetup.IndexedArrival
import ProvableZdr.Gate.Contracts.CallSetup.EffectSite

/-! # Unified per-instruction step specifications for the PID-1 gate census

Every reached gate instruction boundary `pc` gets a computable `StepKind` describing its
exact `StackEffect` (update to `RSP` and `stackChange`) and `NextPC` (exact successor PC(s)),
together with a kernel-checked theorem `StepSpec pc kind`.

From this single table we derive:
* `Pid1Phase.RunRow` (task, current, DF = 0) and `Pid1Phase.Issued` (SYSCALL);
* `StrictStaticSuccessor` / `Pid1Phase.StaticSuccessor` / `GateArrival` (with `falls`);
* `Receive.Pid1OnlyStartEntersMain` via `decide +kernel`;
* `Receive.Pid1RetAlignedOwn` and `SwitchBounds` via static CFG checking. -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup

/-! ### Computable step descriptors -/

/-- How an ordinary gate instruction updates RSP and the historical call stack. -/
inductive StackEffect where
  | keep
  | add (delta : BitVec 64)
  | setConst (val : BitVec 64)
  | retireConst (val : BitVec 64)
  | fromR12
  | callPush (len : Nat)
  | retPop
  deriving DecidableEq

/-- Exact control-flow successor shape of an ordinary gate instruction. -/
inductive NextPC where
  | fall (next : BitVec 64)
  | branch (target : BitVec 64) (fallOpt : Option (BitVec 64))
  | callDirect (target : BitVec 64)
  | callIndirect (target : BitVec 64)
  | rep (fall : BitVec 64)
  | switch (j : GateJumpTable)
  | ret
  deriving DecidableEq

/-- Computable classification of one reached gate instruction. -/
inductive StepKind where
  | ord (se : StackEffect) (np : NextPC)
  | sys
  deriving DecidableEq

def StackEffect.Holds (se : StackEffect) (s u : KernelState) (i : StepInputs) (es : List Event) : Prop :=
  match se with
  | .keep => stackPtr u = stackPtr s ∧ stackChange ⟨s, .run i, u, es⟩ = .keep
  | .add d => stackPtr u = stackPtr s + d ∧ stackChange ⟨s, .run i, u, es⟩ = .keep
  | .setConst v => stackPtr u = v ∧ stackChange ⟨s, .run i, u, es⟩ = .keep
  | .retireConst v => stackPtr u = v ∧ stackChange ⟨s, .run i, u, es⟩ = .retire
  | .fromR12 => stackPtr u = s.regValue .r12 ∧ stackChange ⟨s, .run i, u, es⟩ = .keep
  | .callPush len => stackPtr u = stackPtr s - 8 ∧ stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, len⟩
  | .retPop => stackPtr u = stackPtr s + 8 ∧ stackChange ⟨s, .run i, u, es⟩ = .pop

def NextPC.Holds (np : NextPC) (s u : KernelState) : Prop :=
  match np with
  | .fall next =>
      u.RIP = next ∧ previousStart next.toNat = some s.RIP.toNat ∧
      Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) ≠ 0xc3
  | .branch target fallOpt =>
      0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
      relativeBranchAt s.RIP.toNat = some target ∧
      Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) ≠ 0xc3 ∧
      (u.RIP = target ∨ ∃ f, fallOpt = some f ∧ u.RIP = f ∧ previousStart f.toNat = some s.RIP.toNat)
  | .callDirect target =>
      u.RIP = target ∧ 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
      relativeBranchAt s.RIP.toNat = some target
  | .callIndirect target =>
      u.RIP = target ∧ target.toNat ∈ CallSetup.indirectTargets
  | .rep fallNext =>
      s.RIP.toNat ∈ ReleasePC.repeatString ∧
      previousStart fallNext.toNat = some s.RIP.toNat ∧
      Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) ≠ 0xc3 ∧
      (u.RIP = s.RIP ∨ u.RIP = fallNext)
  | .switch j =>
      s.RIP = j.pc ∧
      ((j.index s).toNat < j.count →
        u.RIP = rodataTarget (j.offset + 8 * (j.index s).toNat) ∧
        u.RIP.toNat ∈ CallSetup.indirectTargets)
  | .ret =>
      Pid1Phase.RetSuccessor s ∧ u.RIP = stackTop s

/-- Exact step specification at a reached gate PC. -/
def StepSpec (pc : BitVec 64) (kind : StepKind) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es →
    match kind with
    | .ord se np => Pid1Phase.RunRow s u ∧ se.Holds s u i es ∧ np.Holds s u
    | .sys =>
        ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
          Pid1Phase.Issued s entry ∧
          entry.context.get .rsp = stackPtr s ∧
          entry.context.get .r12 = s.regValue .r12

def StepRegion (entries : List (BitVec 64 × StepKind)) : Prop :=
  ∀ p ∈ entries, StepSpec p.1 p.2

/-! ### Helper lemmas and kernel-`rfl` footprint checkers -/

private theorem df_of_agree {s u : KernelState} {eff : X86Proofs.Effect}
    (holds : eff.Holds s u) (hno : Component.df ∉ eff.components) :
    u.RFLAGS.DF = s.RFLAGS.DF :=
  holds.agrees.agree .df hno rfl

private theorem rsp_of_agree {s u : KernelState} {eff : X86Proofs.Effect}
    (holds : eff.Holds s u) (hno : Component.reg 4 ∉ eff.components) :
    stackPtr u = stackPtr s :=
  holds.agrees.agree (.reg 4) hno rfl

private theorem runRow_of_external_df {s u : KernelState}
    (htask : u.external.task? pid1 = s.external.task? pid1)
    (hcur : u.external.current = s.external.current)
    (hdf : u.RFLAGS.DF = s.RFLAGS.DF) : Pid1Phase.RunRow s u :=
  ⟨htask, hcur, fun h0 => hdf.trans h0⟩

private theorem runRow_of_eq_external {s u : KernelState}
    (hext : u.external = s.external) (hdf : u.RFLAGS.DF = s.RFLAGS.DF) :
    Pid1Phase.RunRow s u :=
  ⟨by rw [hext], by rw [hext], fun h0 => hdf.trans h0⟩

private theorem runRow_of_backing {s u : KernelState} {b}
    (hext : u.external = { s.external with backing := b }) (hdf : u.RFLAGS.DF = s.RFLAGS.DF) :
    Pid1Phase.RunRow s u :=
  ⟨by rw [hext]; rfl, by rw [hext], fun h0 => hdf.trans h0⟩

private theorem user_phase_of_isUser {p : Task.Phase} (h : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | contradiction

/-- Computable check that a single write does not target DF (reduces by `rfl` even on symbolic addresses). -/
def writeIsDf (w : X86Proofs.Write) : Bool :=
  match w.component with
  | .df => true
  | _ => false

/-- Computable check that a single write does not target RSP (reduces by `rfl` even on symbolic addresses). -/
def writeIsRsp (w : X86Proofs.Write) : Bool :=
  match w.component with
  | .reg r => r == 4
  | _ => false

/-- True iff `e.writes` contains no DF write. Proved by `fun _ => rfl` on concrete effects! -/
def effectKeepsDf (e : X86Proofs.Effect) : Bool :=
  !(e.writes.any writeIsDf)

/-- True iff `e.writes` contains no RSP write. Proved by `fun _ => rfl` on concrete effects! -/
def effectKeepsRsp (e : X86Proofs.Effect) : Bool :=
  !(e.writes.any writeIsRsp)

theorem not_mem_components_df_of_keeps {e : X86Proofs.Effect} (h : effectKeepsDf e = true) :
    Component.df ∉ e.components := by
  have hno : ∀ w ∈ e.writes, writeIsDf w = false := by
    simp only [effectKeepsDf, Bool.not_eq_true', List.any_eq_false] at h
    intro w hw
    cases hdf : writeIsDf w with
    | false => rfl
    | true => exact (h w hw hdf).elim
  unfold Effect.components
  intro hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (⟨w, hw, heq⟩ | hfl) | hrip
  · have hwf := hno w hw
    unfold writeIsDf at hwf
    rw [heq] at hwf
    cases hwf
  · cases hf : e.flags <;> simp [hf] at hfl
  · cases hrip

theorem not_mem_components_rsp_of_keeps {e : X86Proofs.Effect} (h : effectKeepsRsp e = true) :
    Component.reg 4 ∉ e.components := by
  have hno : ∀ w ∈ e.writes, writeIsRsp w = false := by
    simp only [effectKeepsRsp, Bool.not_eq_true', List.any_eq_false] at h
    intro w hw
    cases hr : writeIsRsp w with
    | false => rfl
    | true => exact (h w hw hr).elim
  unfold Effect.components
  intro hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (⟨w, hw, heq⟩ | hfl) | hrip
  · have hwf := hno w hw
    unfold writeIsRsp at hwf
    rw [heq] at hwf
    simp at hwf
  · cases hf : e.flags <;> simp [hf] at hfl
  · cases hrip

/-- Single-check bundle for straight-line fallthrough rows (avoids 3 separate `decide +kernel` calls per row). -/
def checkFallSite (pc next : Nat) : Bool :=
  (previousStart next == some pc) &&
  gateKeepsFrames pc &&
  (Qemu.image.byte (0x23000 + (pc - 0x400000)) != 0xc3)

private theorem fallSite_parts {pc next : Nat} (h : checkFallSite pc next = true) :
    previousStart next = some pc ∧ gateKeepsFrames pc = true ∧
    Qemu.image.byte (0x23000 + (pc - 0x400000)) ≠ 0xc3 := by
  simp only [checkFallSite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### 1. Straight-line `GateEffectSite` rows -/

theorem stepSpec_keep (row : GateEffectSite) {next : BitVec 64}
    (hrip : ∀ st, (row.effect st).rip = next)
    (hsite : checkFallSite row.pc.toNat next.toNat = true := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl)
    (hrsp : ∀ st, effectKeepsRsp (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord .keep (.fall next)) := by
  obtain ⟨hadj, hkeep, hnotret⟩ := fallSite_parts hsite
  intro h s w i u es inv active atPC run
  obtain ⟨holds, ext⟩ := row.step inv.endpoint.refined.machine active atPC run
  refine ⟨runRow_of_backing ext (df_of_agree holds (not_mem_components_df_of_keeps (hdf _))),
    ⟨rsp_of_agree holds (not_mem_components_rsp_of_keeps (hrsp _)), stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

theorem stepSpec_add (row : GateEffectSite) {next delta : BitVec 64}
    (hrip : ∀ st, (row.effect st).rip = next)
    (hrsp : ∀ s u (i : StepInputs), (row.effect (attemptState s i.bits)).Holds s u → stackPtr u = stackPtr s + delta)
    (hsite : checkFallSite row.pc.toNat next.toNat = true := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord (.add delta) (.fall next)) := by
  obtain ⟨hadj, hkeep, hnotret⟩ := fallSite_parts hsite
  intro h s w i u es inv active atPC run
  obtain ⟨holds, ext⟩ := row.step inv.endpoint.refined.machine active atPC run
  refine ⟨runRow_of_backing ext (df_of_agree holds (not_mem_components_df_of_keeps (hdf _))),
    ⟨hrsp s u i holds, stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

theorem stepSpec_setConst (row : GateEffectSite) {next val : BitVec 64}
    (hrip : ∀ st, (row.effect st).rip = next)
    (hrsp : ∀ s u (i : StepInputs), (row.effect (attemptState s i.bits)).Holds s u → stackPtr u = val)
    (hsite : checkFallSite row.pc.toNat next.toNat = true := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord (.setConst val) (.fall next)) := by
  obtain ⟨hadj, hkeep, hnotret⟩ := fallSite_parts hsite
  intro h s w i u es inv active atPC run
  obtain ⟨holds, ext⟩ := row.step inv.endpoint.refined.machine active atPC run
  refine ⟨runRow_of_backing ext (df_of_agree holds (not_mem_components_df_of_keeps (hdf _))),
    ⟨hrsp s u i holds, stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

theorem stepSpec_retireConst (row : GateEffectSite) {next val : BitVec 64}
    (hpc : row.pc = 0x400083)
    (hrip : ∀ st, (row.effect st).rip = next)
    (hrsp : ∀ s u (i : StepInputs), (row.effect (attemptState s i.bits)).Holds s u → stackPtr u = val)
    (hadj : previousStart next.toNat = some row.pc.toNat := by decide +kernel)
    (hnotret : Qemu.image.byte (0x23000 + (row.pc.toNat - 0x400000)) ≠ 0xc3 := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord (.retireConst val) (.fall next)) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨ref, existsRef, _⟩ := m.user active
  have region := row.range
  rw [← atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have guards := gate.pre (atPC.symm ▸ row.placed) i
  rw [atPC] at guards
  have text := m.fetch active row.text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  have ord := ordinary_of_accepted_effect ref existsRef (gate.ready region.2.2 i)
    (row.model _ _) text (row.guard _ guards) (refusal_of_codeAt s row.bytes row.free encoded low) run
  obtain ⟨holds, ext⟩ := row.step m active atPC run
  have hretire : stackChange ⟨s, .run i, u, es⟩ = .retire := by
    have hpc' : s.RIP.toNat = 0x400083 := by rw [atPC, hpc]; rfl
    simp [stackChange, active, ord, hpc']
  refine ⟨runRow_of_backing ext (df_of_agree holds (not_mem_components_df_of_keeps (hdf _))),
    ⟨hrsp s u i holds, hretire⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

theorem stepSpec_fromR12 (row : GateEffectSite) {next : BitVec 64}
    (hrip : ∀ st, (row.effect st).rip = next)
    (hrsp : ∀ s u (i : StepInputs), (row.effect (attemptState s i.bits)).Holds s u → stackPtr u = s.regValue .r12)
    (hsite : checkFallSite row.pc.toNat next.toNat = true := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord .fromR12 (.fall next)) := by
  obtain ⟨hadj, hkeep, hnotret⟩ := fallSite_parts hsite
  intro h s w i u es inv active atPC run
  obtain ⟨holds, ext⟩ := row.step inv.endpoint.refined.machine active atPC run
  refine ⟨runRow_of_backing ext (df_of_agree holds (not_mem_components_df_of_keeps (hdf _))),
    ⟨hrsp s u i holds, stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

/-! ### 2. Relative JMP/Jcc (`JumpForm`) -/

private theorem jumpForm_step_df {h s i u es} (f : JumpForm) (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : f.check s.RIP = true) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.RFLAGS.DF = s.RFLAGS.DF ∧ stackPtr u = stackPtr s ∧
      (u.RIP = f.target s.RIP ∨ (f.conditional = true ∧ u.RIP = BitVec.add s.RIP (BitVec.ofNat 64 f.length))) := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active lo hi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched, low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (exactModel : StepExactAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (guard : pre (attemptState s i.bits))
      (empty : (eff (attemptState s i.bits)).writes = [])
      (components : (eff (attemptState s i.bits)).components = [.rip]) :
      u.external = s.external ∧ u.RFLAGS.DF = s.RFLAGS.DF ∧ stackPtr u = stackPtr s ∧
        u.RIP = (eff (attemptState s i.bits)).rip := by
    obtain ⟨_, ran, _, hold, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready model exactModel code guard allowed
    cases (Step.Result.next.inj (ran.symm.trans run)).1
    refine ⟨by simpa only [empty, applyWrites, List.foldl_nil] using mem,
      df_of_agree hold (by simp [components]), rsp_of_agree hold (by simp [components]), hold.rip⟩
  cases f with
  | jmp8 d =>
    obtain ⟨ext, df, rsp, dest⟩ := one (jmp_rel8_effect_step_data s.RIP d target)
      (jmp_rel8_effect_exact_data s.RIP d target) rfl rfl rfl
    exact ⟨ext, df, rsp, .inl dest⟩
  | jmp32 d =>
    obtain ⟨ext, df, rsp, dest⟩ := one (jmp_rel32_effect_step_data s.RIP d target)
      (jmp_rel32_effect_exact_data s.RIP d target) rfl rfl rfl
    exact ⟨ext, df, rsp, .inl dest⟩
  | jcc8 cc d =>
    obtain ⟨ext, df, rsp, dest⟩ := one (jcc_rel8_effect_step s.RIP cc d)
      (jcc_rel8_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl rfl
    refine ⟨ext, df, rsp, ?_⟩
    simp only [jccEffect, branchEffect] at dest
    split at dest
    · exact .inl dest
    · exact .inr ⟨rfl, dest⟩
  | jcc32 cc d =>
    obtain ⟨ext, df, rsp, dest⟩ := one (jcc_rel32_effect_step s.RIP cc d)
      (jcc_rel32_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl rfl
    refine ⟨ext, df, rsp, ?_⟩
    simp only [jccEffect, branchEffect] at dest
    split at dest
    · exact .inl dest
    · exact .inr ⟨rfl, dest⟩

theorem stepSpec_of_jump {pc : BitVec 64} {f : JumpForm}
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (hjump : jumpAt pc.toNat = some f)
    (hkeep : gateKeepsFrames pc.toNat = true := by decide +kernel) :
    StepSpec pc (.ord .keep (.branch (f.target pc)
      (if f.conditional then some (BitVec.add pc (BitVec.ofNat 64 f.length)) else none))) := by
  intro h s w i u es inv active atPC run
  have hchk := jump_checked (atPC ▸ lo) (atPC ▸ hi) (atPC ▸ hjump)
  obtain ⟨_, _, _, _, _, _, _, _, encoded, previous⟩ := of_decide_eq_true (show decide _ = true from hchk)
  obtain ⟨ext, df, rsp, dest⟩ := jumpForm_step_df f inv.endpoint.refined.machine active (atPC ▸ lo) (atPC ▸ hi) hchk run
  refine ⟨runRow_of_eq_external ext df,
    ⟨rsp, stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨atPC ▸ lo, atPC ▸ hi, atPC ▸ encoded, relativeBranch_not_ret encoded, ?_⟩⟩
  rcases dest with taken | ⟨cond, fall⟩
  · exact .inl (taken.trans (by rw [atPC]))
  · right
    refine ⟨BitVec.add pc (BitVec.ofNat 64 f.length), by simp [cond], ?_, ?_⟩
    · rw [← atPC]; exact fall
    · rw [← atPC]; exact previous cond

def checkJumpSite (pc target : BitVec 64) (fallOpt : Option (BitVec 64)) : Bool :=
  match jumpAt pc.toNat with
  | some f =>
      decide (0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000) &&
      (f.target pc == target) &&
      ((if f.conditional then some (BitVec.add pc (BitVec.ofNat 64 f.length)) else none) == fallOpt) &&
      gateKeepsFrames pc.toNat
  | none => false

theorem stepSpec_of_jump_at {pc target : BitVec 64} {fallOpt : Option (BitVec 64)}
    (hchk : checkJumpSite pc target fallOpt = true := by decide +kernel) :
    StepSpec pc (.ord .keep (.branch target fallOpt)) := by
  unfold checkJumpSite at hchk
  cases hj : jumpAt pc.toNat with
  | none => rw [hj] at hchk; cases hchk
  | some f =>
    rw [hj] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨lo, hi⟩, htgt⟩, hfall⟩, hkeep⟩ := hchk
    rw [← htgt, ← hfall]
    exact stepSpec_of_jump lo hi hj hkeep

/-! ### 3. Direct and indirect near CALLs (`GateCallSite`) -/

private theorem callSite_step_common {h s i u es} (row : GateCallSite)
    (m : Control.MachineControl h s) (active : Control.selected s) (ip : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    Pid1Phase.RunRow s u ∧
      StackEffect.Holds (.callPush row.form.length) s u i es ∧
      u.RIP = row.form.target row.pc (attemptState s i.bits) := by
  obtain ⟨holds, _⟩ := row.effect m active ip run
  have htables := CryptoBridge.kernelTables_of_effect holds
  have hcur := htables.project KernelData.current (fun _ _ => rfl)
  have htask := htables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  have hdf : u.RFLAGS.DF = s.RFLAGS.DF :=
    df_of_agree holds (not_mem_components_df_of_keeps rfl)
  have hrsp : stackPtr u = stackPtr s - 8 := by
    simpa [stackPtr, pushAddr, attemptState] using holds.writes.1
  obtain ⟨task, live, _⟩ := m.user active
  have range := row.control
  rw [← ip] at range
  have gate := m.gateAt active range.1 range.2.1
  have fetch := m.fetch active row.encoded
  have short : row.form.encoding.length < 2^32 := by
    cases row.form with
    | relative d => simp [CallForm.encoding, encodeCallRel32, immBytes]
    | throughRip d => change 6 < 2^32; decide
    | throughR12 => decide
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.form.encoding) s from ip ▸ fetch)
    (refusalFree_ne_nil row.accepted) short
  have hmod : StepEffectAt i.tsc i.pageFaultPresent (row.form.guard row.pc) (codeRange row.pc row.form.encoding)
      (callEffect (row.form.target row.pc) (BitVec.add (n := 64) row.pc (BitVec.ofNat 64 row.form.length))) := by
    cases form : row.form with
    | relative d =>
      have hv := row.valid; rw [form] at hv
      exact StepEffectAt.of_models (fun eq => call_rel32_effect_step_data row.pc d (eq ▸ hv)) _ _
    | throughRip d =>
      exact StepEffectAt.of_models (fun _ => call_m64_effect_step_data row.pc (.rip d) (by trivial) rfl rfl) _ _
    | throughR12 =>
      exact StepEffectAt.of_models (fun _ => call_r64_rex_effect_step_data row.pc 0x41 0xd4 (by decide) rfl rfl) _ _
  have ord := ordinary_of_accepted_effect task live (gate.ready range.2.2 i) hmod
    fetch (row.pre gate ip i) (refusal_of_codeAt s row.form.encoding row.accepted encoded low) run
  have hne83 : row.pc.toNat ≠ 0x400083 := by
    intro eq
    have hlen := row.ghost
    rw [eq] at hlen
    have hnone : gateCallLength 0x400083 = none := by decide +kernel
    rw [hnone] at hlen; cases hlen
  have hchg : stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, row.form.length⟩ := by
    simp [stackChange, active, ord, ip, hne83, row.ghost]
  exact ⟨runRow_of_external_df htask hcur hdf, ⟨hrsp, hchg⟩, holds.rip⟩

private def directCallTargetCheck (r : GateCallSite) : Bool :=
  match r.form with
  | .relative d => relativeBranchAt r.pc.toNat == some (branchTarget r.pc 5 (d.signExtend 64))
  | _ => true

set_option maxRecDepth 8192 in
private theorem directCallTargets_ok : gateCallSites.all directCallTargetCheck = true := by
  decide +kernel

theorem stepSpec_of_direct_call {pc target : BitVec 64}
    (hdirect : gateCallLength pc.toNat = some 5 := by decide +kernel)
    (htgt : relativeBranchAt pc.toNat = some target := by decide +kernel) :
    StepSpec pc (.ord (.callPush 5) (.callDirect target)) := by
  intro h s w i u es inv active atPC run
  obtain ⟨row, listed, ip, hlen⟩ := gateCallSite_of_length (atPC ▸ hdirect)
  obtain ⟨rrow, hstack, hrip⟩ := callSite_step_common row inv.endpoint.refined.machine active ip run
  cases form : row.form with
  | throughRip d => simp [form, CallForm.length] at hlen
  | throughR12 => simp [form, CallForm.length] at hlen
  | relative d =>
    have hchk := List.all_eq_true.mp directCallTargets_ok row listed
    simp only [directCallTargetCheck, form, beq_iff_eq] at hchk
    have hdest : target = branchTarget row.pc 5 (d.signExtend 64) := by
      have h1 : relativeBranchAt row.pc.toNat = some target := by rw [← ip, atPC]; exact htgt
      exact Option.some.inj (h1.symm.trans hchk)
    rw [form] at hrip hstack
    refine ⟨rrow, hstack, ?_, ip ▸ row.control.1, ip ▸ row.control.2.1, atPC ▸ htgt⟩
    simpa [CallForm.target, hdest] using hrip

private def ripPointerCheck (row : GateCallSite) : Bool :=
  match row.form with
  | .throughRip d =>
    let addr := row.pc + 6 + d.signExtend 64
    let off := addr.toNat - 0x407000
    decide (addr = BitVec.ofNat 64 (0x407000 + off) ∧ off + 8 ≤ 0x318 ∧
      (rodataTarget off).toNat ∈ indirectTargets)
  | _ => true

set_option maxRecDepth 8192 in
private theorem ripPointers_ok : gateCallSites.all ripPointerCheck = true := by
  decide +kernel

theorem stepSpec_of_rip_call {pc target : BitVec 64}
    (hrip6 : gateCallLength pc.toNat = some 6 := by decide +kernel)
    (htgt : gateCallSites.all (fun row =>
      if row.pc == pc then
        match row.form with
        | .throughRip d => rodataTarget ((pc + 6 + d.signExtend 64).toNat - 0x407000) == target
        | _ => false
      else true) = true := by decide +kernel) :
    StepSpec pc (.ord (.callPush 6) (.callIndirect target)) := by
  intro h s w i u es inv active atPC run
  obtain ⟨row, listed, ip, hlen⟩ := gateCallSite_of_length (atPC ▸ hrip6)
  obtain ⟨rrow, hstack, hrip⟩ := callSite_step_common row inv.endpoint.refined.machine active ip run
  cases form : row.form with
  | relative d => simp [form, CallForm.length] at hlen
  | throughR12 => simp [form, CallForm.length] at hlen
  | throughRip d =>
    have hchk := List.all_eq_true.mp ripPointers_ok row listed
    simp only [ripPointerCheck, form, decide_eq_true_eq] at hchk
    obtain ⟨haddr, hroom, hmem⟩ := hchk
    have hrowpc : row.pc = pc := ip.symm.trans atPC
    have hteq : rodataTarget ((pc + 6 + d.signExtend 64).toNat - 0x407000) = target := by
      have hall := List.all_eq_true.mp htgt row listed
      simpa [hrowpc, form] using hall
    rw [form] at hrip hstack
    change u.RIP = memLoad s.external (row.pc + 6 + d.signExtend 64) 64 at hrip
    rw [haddr, reached_rodata_target inv active _ hroom, hrowpc] at hrip
    rw [hteq] at hrip
    refine ⟨rrow, hstack, hrip, ?_⟩
    rw [← hteq, ← hrowpc]
    exact hmem

theorem stepSpec_of_r12_call {pc : BitVec 64}
    (hlen3 : gateCallLength pc.toNat = some 3 := by decide +kernel)
    (hr12 : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc →
      ∀ i : StepInputs, (attemptState s i.bits).regValue .r12 = 0x4067f0) :
    StepSpec pc (.ord (.callPush 3) (.callIndirect 0x4067f0)) := by
  intro h s w i u es inv active atPC run
  obtain ⟨row, _, ip, hlen⟩ := gateCallSite_of_length (atPC ▸ hlen3)
  obtain ⟨rrow, hstack, hrip⟩ := callSite_step_common row inv.endpoint.refined.machine active ip run
  cases form : row.form with
  | relative d => simp [form, CallForm.length] at hlen
  | throughRip d => simp [form, CallForm.length] at hlen
  | throughR12 =>
    rw [form] at hrip hstack
    have hrange := row.control
    rw [← ip] at hrange
    have hgate := inv.endpoint.refined.machine.gateAt active hrange.1 hrange.2.1
    have hval := hr12 hgate atPC i
    have hrip' : u.RIP = 0x4067f0 := by
      simpa [CallForm.target, Operand.read, X86.State.regValue] using hrip.trans hval
    exact ⟨rrow, hstack, hrip', by decide +kernel⟩

/-! ### 4. Near RET (`0xC3`) -/

private theorem gate_ret_df {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3)
    (run : Engine.step P s (.run i) = .next u es) :
    u.RFLAGS.DF = s.RFLAGS.DF := by
  have gate := m.gateAt active lo hi
  obtain ⟨loc, located, _⟩ := gate.location
  have measured : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located
  have site := measured_ret_in_table lo hi measured opcode
  obtain ⟨r, mem, atPC⟩ := List.mem_map.mp site
  have hchk : (retGuardRows.map (fun r => r.pc.toNat)).all (fun n =>
      let off := n - 0x400000
      decide (chunkedRead Img.textSection.bytes off 1 = [0xc3] ∧ off + 1 ≤ Img.textSection.bytes.size ∧
        Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧ n ∉ ReleasePC.repeatString)) = true := by
    decide +kernel
  have checked := List.all_eq_true.mp hchk _ (List.mem_map.mpr ⟨r, mem, congrArg BitVec.toNat atPC⟩)
  simp only [BitVec.ofNat_toNat, decide_eq_true_eq] at checked
  obtain ⟨bytes, bounds, place, single⟩ := checked
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have fetch := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ 1 bytes (by decide) bounds place)
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _)
    fetch pre (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact df_of_agree holds (not_mem_components_df_of_keeps rfl)

theorem stepSpec_of_ret {pc : BitVec 64}
    (lo : 0x400000 ≤ pc.toNat := by decide) (hi : pc.toNat < 0x407000 := by decide)
    (opcode : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) = 0xc3 := by decide +kernel) :
    StepSpec pc (.ord .retPop .ret) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  have hlo : 0x400000 ≤ s.RIP.toNat := atPC ▸ lo
  have hhi : s.RIP.toNat < 0x407000 := atPC ▸ hi
  have hop : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := atPC ▸ opcode
  obtain ⟨_, hpop, hrip, hrsp, hext⟩ := gate_ret_execution m active hlo hhi hop run
  have hdf := gate_ret_df m active hlo hhi hop run
  exact ⟨runRow_of_eq_external hext hdf, ⟨hrsp, hpop⟩, ⟨⟨hlo, hhi, hop⟩, hrip⟩⟩

/-! ### 5. Measured `SYSCALL` (`0F 05`) -/

private theorem df_and_mask_10000 (rf : BitVec 64) :
    (rf &&& ~~~(0x10000 : BitVec 64)).extractLsb' 10 1 = rf.extractLsb' 10 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp

private theorem syscall_complete_df (s : KernelState) (bits : List Bool) (v : BitVec 64) :
    (SyscallEntry.complete ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))⟩ v).RFLAGS.DF =
      s.RFLAGS.DF := by
  have hr11 : (SyscallEntry.returnPoint ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))⟩).rflags = s.RFLAGS := by
    change (Syscall.afterSyscall (attemptState s bits)).GPR[11] = s.RFLAGS
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_self]
  change ((SyscallEntry.returnPoint ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))⟩).rflags &&&
    ~~~(0x10000 : BitVec 64)).extractLsb' 10 1 = s.RFLAGS.extractLsb' 10 1
  rw [hr11]
  exact df_and_mask_10000 s.RFLAGS

private theorem syscall_after_reg {s : KernelState} {bits : List Bool} {r : Syntax.Reg}
    (hne1 : 1 ≠ r.fin.val) (hne11 : 11 ≠ r.fin.val) :
    (ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))).get r = s.regValue r := by
  change (Syscall.afterSyscall (attemptState s bits)).GPR[r.fin.val] = s.GPR[r.fin.val]
  rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ hne11, Vector.getElem_set_ne _ _ hne1]

private theorem syscall_after_rcx (s : KernelState) (bits : List Bool) :
    (SyscallEntry.returnPoint ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))⟩).rip =
      BitVec.add s.RIP 2 := by
  change (Syscall.afterSyscall (attemptState s bits)).GPR[1] = BitVec.add (attemptState s bits).RIP 2#64
  rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide : (11 : Nat) ≠ 1), Vector.getElem_set_self]

theorem stepSpec_of_syscall {pc : BitVec 64} (placed : pc ∈ syscallPCs := by decide) :
    StepSpec pc .sys := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  have hplaced : s.RIP ∈ syscallPCs := atPC ▸ placed
  let check (n : Nat) := let off := n - 0x400000
    decide (chunkedRead Img.textSection.bytes off 2 = [0x0f, 0x05] ∧ off + 2 ≤ Img.textSection.bytes.size ∧
      Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧
      0x400000 ≤ n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString)
  have checked : (syscallPCs.map BitVec.toNat).all check = true := by decide +kernel
  have ⟨bytes, bounds, base, lo, hi, single⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨_, hplaced, rfl⟩))
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    _ 2 bytes (by decide) bounds (by simpa using base)
  obtain ⟨ref, _, _⟩ := m.user active
  obtain ⟨encoded, bound⟩ := codeAt_of_codeIn (m.fetch active text) (by decide) (by decide)
  have setup := m.syscall active
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 (TaskAt.lookup ref.toTaskAt)
    (user_phase_of_isUser ref.user) ref.spacePresent ((m.gateAt active lo hi).ready single i)
    setup.lstar setup.sce encoded bound
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  let entry : SyscallEntry := ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))⟩
  refine ⟨{ ref.task with phase := .syscall entry }, entry, ?_, rfl, ?_, ?_, ?_⟩
  · simp [Syscall.pending, task?_setTask]; rfl
  · refine ⟨hplaced, syscall_after_rcx s i.bits, ?_, ?_, fun v => syscall_complete_df s i.bits v⟩
    · exact Syscall.afterSyscall_rax (attemptState s i.bits)
    · unfold Engine.syscallArguments
      simp only [entry,
        syscall_after_reg (r := .rdi) (by decide) (by decide),
        syscall_after_reg (r := .rsi) (by decide) (by decide),
        syscall_after_reg (r := .rdx) (by decide) (by decide),
        syscall_after_reg (r := .r10) (by decide) (by decide),
        syscall_after_reg (r := .r8) (by decide) (by decide),
        syscall_after_reg (r := .r9) (by decide) (by decide)]
      rfl
  · exact syscall_after_reg (r := .rsp) (by decide) (by decide)
  · exact syscall_after_reg (r := .r12) (by decide) (by decide)

/-! ### 6. Repeated string instructions (`REP STOSB/STOSQ/MOVSB/MOVSQ`) -/

private theorem rep_step_common {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect} {repFlag : KernelState → Bool}
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hrep : pc.toNat ∈ ReleasePC.repeatString)
    (hcode : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (hfree : refusalFree bytes = true) (hshort : bytes.length < 2^32)
    (hkeep : gateKeepsFrames pc.toNat = true)
    (hnotret : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) ≠ 0xc3)
    (hadj : previousStart (pc + BitVec.ofNat 64 bytes.length).toNat = some pc.toNat)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs, pre (attemptState s i.bits))
    (hmodel : ∀ i : StepInputs, StepEffectRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff repFlag)
    (hexact : ∀ i : StepInputs, StepExactRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (hdf : ∀ st, effectKeepsDf (eff st) = true)
    (hrsp : ∀ st, effectKeepsRsp (eff st) = true)
    (hrip : ∀ st, (eff st).rip = pc ∨ (eff st).rip = pc + BitVec.ofNat 64 bytes.length) :
    StepSpec pc (.ord .keep (.rep (pc + BitVec.ofNat 64 bytes.length))) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨ref, live, _⟩ := m.user active
  have gate := m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)
  have fetch := m.fetch active hcode
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ fetch)
    (refusalFree_ne_nil hfree) hshort
  have free := refusal_of_codeAt s bytes hfree encoded low
  obtain ⟨v, ran, _, _, holds, ext⟩ := engineStep_of_stepEffectRep s pid1 ref i live (gate.mid i)
    (hmodel i) (hexact i) fetch (hpre gate atPC i) free
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans run)
  have htables : CryptoBridge.KernelTables s v := by
    unfold CryptoBridge.KernelTables
    rw [ext, applyWrites_byteStores]
  have hdfv : v.RFLAGS.DF = s.RFLAGS.DF := by
    have h0 := holds.agrees.agree .df (not_mem_components_df_of_keeps (hdf _)) rfl
    simpa [Component.Agrees, clearRep, X86.RFLAGS_Type.DF, dfBit] using h0
  have hrspv : stackPtr v = stackPtr s := by
    have h0 := holds.agrees.agree (.reg 4) (not_mem_components_rsp_of_keeps (hrsp _)) rfl
    simpa [Component.Agrees, clearRep, stackPtr] using h0
  have hripv : v.RIP = (eff (attemptState s i.bits)).rip := holds.rip
  refine ⟨runRow_of_external_df (htables.project (fun k => k.task? pid1) (fun _ _ => rfl))
      (htables.project KernelData.current (fun _ _ => rfl)) hdfv,
    ⟨hrspv, stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨atPC ▸ hrep, by rw [atPC]; exact hadj, by rw [atPC]; exact hnotret, ?_⟩⟩
  rcases hrip (attemptState s i.bits) with hsame | hnext
  · exact .inl (hripv.trans (hsame.trans atPC.symm))
  · exact .inr (hripv.trans hnext)

theorem stepSpec_of_rep_stosb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hrep : pc.toNat ∈ ReleasePC.repeatString := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xaa], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 1) (attemptState s i.bits))
    (hkeep : gateKeepsFrames pc.toNat = true := by decide +kernel)
    (hnotret : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) ≠ 0xc3 := by decide +kernel)
    (hadj : previousStart (pc + 2).toNat = some pc.toNat := by decide +kernel) :
    StepSpec pc (.ord .keep (.rep (pc + 2))) :=
  rep_step_common hlo hhi hrep hcode (by decide) (by decide) hkeep hnotret hadj hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data pc)
        (rep_stosb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data pc)
        (rep_stosb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repStosStepEffect; split <;> rfl)
    (fun st => by unfold repStosStepEffect; split <;> rfl)
    (fun st => by
      unfold repStosStepEffect
      split
      · exact .inr rfl
      · unfold repStosIterEffect; split
        · exact .inr rfl
        · exact .inl rfl)

theorem stepSpec_of_rep_stosq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hrep : pc.toNat ∈ ReleasePC.repeatString := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xab], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 8) (attemptState s i.bits))
    (hkeep : gateKeepsFrames pc.toNat = true := by decide +kernel)
    (hnotret : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) ≠ 0xc3 := by decide +kernel)
    (hadj : previousStart (pc + 3).toNat = some pc.toNat := by decide +kernel) :
    StepSpec pc (.ord .keep (.rep (pc + 3))) :=
  rep_step_common hlo hhi hrep hcode (by decide) (by decide) hkeep hnotret hadj hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repStosStepEffect; split <;> rfl)
    (fun st => by unfold repStosStepEffect; split <;> rfl)
    (fun st => by
      unfold repStosStepEffect
      split
      · exact .inr rfl
      · unfold repStosIterEffect; split
        · exact .inr rfl
        · exact .inl rfl)

theorem stepSpec_of_rep_movsb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hrep : pc.toNat ∈ ReleasePC.repeatString := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xa4], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 1) (attemptState s i.bits))
    (hkeep : gateKeepsFrames pc.toNat = true := by decide +kernel)
    (hnotret : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) ≠ 0xc3 := by decide +kernel)
    (hadj : previousStart (pc + 2).toNat = some pc.toNat := by decide +kernel) :
    StepSpec pc (.ord .keep (.rep (pc + 2))) :=
  rep_step_common hlo hhi hrep hcode (by decide) (by decide) hkeep hnotret hadj hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepEffectRep.repMovsStep (rep_movsb_zero_effect_step_data pc)
        (rep_movsb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepExactRep.repMovsStep (rep_movsb_zero_effect_exact_data pc)
        (rep_movsb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repMovsStepEffect; split <;> rfl)
    (fun st => by unfold repMovsStepEffect; split <;> rfl)
    (fun st => by
      unfold repMovsStepEffect
      split
      · exact .inr rfl
      · unfold repMovsIterEffect; split
        · exact .inr rfl
        · exact .inl rfl)

theorem stepSpec_of_rep_movsq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hrep : pc.toNat ∈ ReleasePC.repeatString := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xa5], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 8) (attemptState s i.bits))
    (hkeep : gateKeepsFrames pc.toNat = true := by decide +kernel)
    (hnotret : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) ≠ 0xc3 := by decide +kernel)
    (hadj : previousStart (pc + 3).toNat = some pc.toNat := by decide +kernel) :
    StepSpec pc (.ord .keep (.rep (pc + 3))) :=
  rep_step_common hlo hhi hrep hcode (by decide) (by decide) hkeep hnotret hadj hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepEffectRep.repMovsStep (rep_movsq_zero_effect_step_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepExactRep.repMovsStep (rep_movsq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repMovsStepEffect; split <;> rfl)
    (fun st => by unfold repMovsStepEffect; split <;> rfl)
    (fun st => by
      unfold repMovsStepEffect
      split
      · exact .inr rfl
      · unfold repMovsIterEffect; split
        · exact .inr rfl
        · exact .inl rfl)

/-! ### 7. Indexed switch jumps (`GateJumpTable`) -/

set_option maxRecDepth 8192 in
private theorem switch_table_in_indirect (j : GateJumpTable) :
    ∀ k : Fin j.count,
      (BitVec.ofNat 64 k.val <<< 3) + BitVec.ofNat 64 (0x407000 + j.offset) =
        BitVec.ofNat 64 (0x407000 + (j.offset + 8 * k.val)) ∧
      j.offset + 8 * k.val + 8 ≤ 0x318 ∧
      (rodataTarget (j.offset + 8 * k.val)).toNat ∈ CallSetup.indirectTargets := by
  cases j <;> decide +kernel

theorem stepSpec_of_switch (j : GateJumpTable) (site : GateEffectSite)
    (hpc : site.pc = j.pc)
    (hrip : ∀ st, (site.effect st).rip =
      memLoad st.external ((j.index st <<< 3) + BitVec.ofNat 64 (0x407000 + j.offset)) 64)
    (hdf : ∀ st, effectKeepsDf (site.effect st) = true := by intro _; rfl)
    (hrsp : ∀ st, effectKeepsRsp (site.effect st) = true := by intro _; rfl)
    (hkeep : gateKeepsFrames j.pc.toNat = true := by cases j <;> decide +kernel) :
    StepSpec j.pc (.ord .keep (.switch j)) := by
  intro h s w i u es inv active atPC run
  obtain ⟨holds, ext⟩ := site.step inv.endpoint.refined.machine active (atPC.trans hpc.symm) run
  refine ⟨runRow_of_backing ext (df_of_agree holds (not_mem_components_df_of_keeps (hdf _))),
    ⟨rsp_of_agree holds (not_mem_components_rsp_of_keeps (hrsp _)), stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨atPC, fun hbound => ?_⟩⟩
  let k : Fin j.count := ⟨(j.index s).toNat, hbound⟩
  obtain ⟨haddr, hroom, hmem⟩ := switch_table_in_indirect j k
  have hidx : j.index (attemptState s i.bits) = BitVec.ofNat 64 k.val := by
    change j.index s = BitVec.ofNat 64 (j.index s).toNat
    simp
  have hdest : u.RIP = memLoad s.external ((j.index (attemptState s i.bits) <<< 3) + BitVec.ofNat 64 (0x407000 + j.offset)) 64 := by
    simpa [attemptState] using holds.rip.trans (hrip (attemptState s i.bits))
  rw [hidx, haddr, reached_rodata_target inv active _ hroom] at hdest
  exact ⟨hdest, hdest ▸ hmem⟩

end ProvableZdr.Gate.Proof.Census
