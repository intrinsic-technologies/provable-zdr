import ProvableZdr.Gate.Contracts.CallSetup.LoadSessionRegisters
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P03

private theorem forwardBase {p : InstructionPath} (incoming : NoExceptionalIncoming p)
    (pcs : ∀ j : Fin p.steps, 0 ≤ j.val → ¬ ChildWindow (p.pc j.val).toNat ∧ p.pc (j.val+1) ≠ 0x400000)
    (entry : ∀ {h s w}, FramesAt h → Invariant installed h s w → Control.selected s →
      s.RIP = p.pc 0 → s.regValue .rbx = 0x44e040)
    (keep : ∀ (j : Fin p.steps) {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP = p.pc j.val → Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx)
    {h s w k} (past : 0 < k) (bound : k ≤ p.steps) (frames : FramesAt h)
    (inv : Invariant installed h s w) (active : Control.selected s) (pos : s.RIP = p.pc k) :
    s.regValue .rbx = 0x44e040 := by
  refine (field_of_path_steps_when (b := p) FramesAt (fun f => f.prefix) (fun _ prior => incoming prior)
    0 (fun _ t => t.regValue .rbx = 0x44e040) pcs
    (fun view old => (Receive.register_view view _).trans old) ?_ frames inv past bound
    ⟨_,Control.activeContext active.1 active.2,pos⟩).2
  intro j _ hist t v i u es localFrames prior sel ip prev run
  obtain ⟨tables,bx⟩ := keep j prior.endpoint.refined.machine sel ip run
  refine ⟨tables,bx.trans ?_⟩
  by_cases first : j.val = 0
  · exact entry localFrames prior sel (ip.trans (first ▸ rfl))
  · exact prev (by omega)

private theorem forwardBase_when {p : InstructionPath} {Q : List Edge → Prop} (L : LateFacts Q)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h p)
    (pcs : ∀ j : Fin p.steps, 0 ≤ j.val → ¬ ChildWindow (p.pc j.val).toNat ∧ p.pc (j.val+1) ≠ 0x400000)
    (entry : ∀ {h s w}, Q h → FramesAt h → Invariant installed h s w → Control.selected s →
      s.RIP = p.pc 0 → s.regValue .rbx = 0x44e040)
    (keep : ∀ (j : Fin p.steps) {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP = p.pc j.val → Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx)
    {h s w k} (past : 0 < k) (bound : k ≤ p.steps) (q : Q h) (frames : FramesAt h)
    (inv : Invariant installed h s w) (active : Control.selected s) (pos : s.RIP = p.pc k) :
    s.regValue .rbx = 0x44e040 := by
  refine (field_of_path_steps_when (b := p) (fun g => Q g ∧ FramesAt g)
    (fun q => ⟨L.trunc q.1, FramesAt.prefix q.2⟩) (fun q prior => incoming q.1 prior)
    0 (fun _ t => t.regValue .rbx = 0x44e040) pcs
    (fun view old => (Receive.register_view view _).trans old) ?_ ⟨q, frames⟩ inv past bound
    ⟨_,Control.activeContext active.1 active.2,pos⟩).2
  intro j _ hist t v i u es localFacts prior sel ip prev run
  obtain ⟨tables,bx⟩ := keep j prior.endpoint.refined.machine sel ip run
  refine ⟨tables,bx.trans ?_⟩
  by_cases first : j.val = 0
  · exact entry localFacts.1 localFacts.2 prior sel (ip.trans (first ▸ rfl))
  · exact prev (by omega)

private abbrev BaseRow := {row : FastEffectSite // ∀ s : KernelState, Component.reg 3 ∉ (row.effect s).components}

private def baseRow (row : FastEffectSite) (keep : ∀ s : KernelState,
    Component.reg 3 ∉ (row.effect s).components := by
      intro t
      first
      | (change Component.reg 3 ∉ [Component.mem _ _,.rip]; simp)
      | (change Component.reg 3 ∉ [Component.reg _,.rip]; decide)
      | (change Component.reg 3 ∉ [Component.reg _,.flags,.rip]; decide)
      | (change Component.reg 3 ∉ [Component.flags,.rip]; decide)) : BaseRow := ⟨row,keep⟩

def decodeGuardPath : InstructionPath :=
  ⟨fun j => ([0x401f00,0x401f02,0x401f05,0x401f0e,0x401f12,0x401f15,0x401f19,0x401f1b,0x401f23,
    0x401f2b,0x401f30] : List (BitVec 64)).getD j 0,10⟩

private noncomputable def guardRows : List BaseRow := [
  baseRow row401f00, baseRow row401f02, baseRow row401f05, baseRow row401f0e,
  baseRow row401f12, baseRow row401f15, baseRow row401f1b, baseRow row401f23,
  baseRow row401f2b]

set_option maxRecDepth 32768 in
private theorem guardChecked : ProtectedInterior decodeGuardPath := by
  unfold ProtectedInterior
  decide +kernel

theorem decodeGuardChecked : ProtectedInterior decodeGuardPath := guardChecked

theorem decodeGuardIncoming (cover : GateTransferCoverage) : NoExceptionalIncoming decodeGuardPath :=
  NoExceptionalIncoming.of_transfers guardChecked (by decide +kernel) cover

theorem decodeGuardStep (j : Fin decodeGuardPath.steps) {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = decodeGuardPath.pc j.val) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx := by
  have listed : ∀ k : Fin decodeGuardPath.steps,
      decodeGuardPath.pc k.val = 0x401f19 ∨ decodeGuardPath.pc k.val ∈ guardRows.map (fun r => r.val.pc) := by decide +kernel
  rcases listed j with br | effect
  · have pc := ip.trans br
    obtain ⟨ext,regs,_⟩ := (JumpForm.jcc8 4 0x1b).step m sel
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,regs]⟩
  · obtain ⟨row,_,loc⟩ := List.mem_map.mp effect
    obtain ⟨hold,_,ext⟩ := row.val.step m sel (ip.trans loc.symm) run
    exact ⟨by unfold KernelTables; rw [ext],hold.agrees.agree (.reg 3) (row.property _) rfl⟩

/-- The optional 65-byte copy path has the same session register on either exit. -/
theorem decodeGuardBase (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (base : Receive.LoadSession) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises) {h s w} (frames : FramesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (atPC : s.RIP = 0x401f19 ∨ s.RIP = 0x401f30) : s.regValue .rbx = 0x44e040 := by
  have inc : NoExceptionalIncoming decodeGuardPath := decodeGuardIncoming cover
  have src {h t w} (fr : FramesAt h) (v : Invariant installed h t w) (act : Control.selected t)
      (pc : t.RIP = decodeGuardPath.pc 0) : t.regValue .rbx = 0x44e040 :=
    sec1ContinuationSession rmi cover base sb handlers fr v _ (Control.activeContext act.1 act.2) pc
  rcases atPC with branch | copy
  · exact forwardBase inc (by decide +kernel) src decodeGuardStep (k := 6) (by decide) (by decide) frames inv sel branch
  · exact forwardBase inc (by decide +kernel) src decodeGuardStep (k := 10) (by decide) (by decide) frames inv sel copy

def peerClearPath : InstructionPath :=
  ⟨fun j => if j ≤ 73 then BitVec.ofNat 64 (0x401f36 + 8*j)
    else if j = 74 then 0x402181 else 0x402187,75⟩

private noncomputable def clearRows : List BaseRow := [
  baseRow row401f36, baseRow row401f3e, baseRow row401f46, baseRow row401f4e,
  baseRow row401f56, baseRow row401f5e, baseRow row401f66, baseRow row401f6e,
  baseRow row401f76, baseRow row401f7e, baseRow row401f86, baseRow row401f8e,
  baseRow row401f96, baseRow row401f9e, baseRow row401fa6, baseRow row401fae,
  baseRow row401fb6, baseRow row401fbe, baseRow row401fc6, baseRow row401fce,
  baseRow row401fd6, baseRow row401fde, baseRow row401fe6, baseRow row401fee,
  baseRow row401ff6, baseRow row401ffe, baseRow row402006, baseRow row40200e,
  baseRow row402016, baseRow row40201e, baseRow row402026, baseRow row40202e,
  baseRow row402036, baseRow row40203e, baseRow row402046, baseRow row40204e,
  baseRow row402056, baseRow row40205e, baseRow row402066, baseRow row40206e,
  baseRow row402076, baseRow row40207e, baseRow row402086, baseRow row40208e,
  baseRow row402096, baseRow row40209e, baseRow row4020a6, baseRow row4020ae,
  baseRow row4020b6, baseRow row4020be, baseRow row4020c6, baseRow row4020ce,
  baseRow row4020d6, baseRow row4020de, baseRow row4020e6, baseRow row4020ee,
  baseRow row4020f6, baseRow row4020fe, baseRow row402106, baseRow row40210e,
  baseRow row402116, baseRow row40211e, baseRow row402126, baseRow row40212e,
  baseRow row402136, baseRow row40213e, baseRow row402146, baseRow row40214e,
  baseRow row402156, baseRow row40215e, baseRow row402166, baseRow row40216e,
  baseRow row402176, baseRow row40217e]

set_option maxRecDepth 32768 in
private theorem clearChecked : ProtectedInterior peerClearPath := by
  unfold ProtectedInterior
  decide +kernel

theorem peerClearChecked : ProtectedInterior peerClearPath := clearChecked

theorem peerClearIncoming (cover : GateTransferCoverage) : NoExceptionalIncoming peerClearPath :=
  NoExceptionalIncoming.of_transfers clearChecked (by decide +kernel) cover

private theorem clearKeep (j : Fin peerClearPath.steps) {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = peerClearPath.pc j.val) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx := by
  have listed : ∀ k : Fin peerClearPath.steps,
      peerClearPath.pc k.val = 0x402181 ∨ peerClearPath.pc k.val ∈ clearRows.map (fun r => r.val.pc) := by decide +kernel
  rcases listed j with br | effect
  · have pc := ip.trans br
    obtain ⟨ext,regs,_⟩ := (JumpForm.jcc32 5 0x7ec).step m sel
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,regs]⟩
  · obtain ⟨row,_,loc⟩ := List.mem_map.mp effect
    obtain ⟨hold,_,ext⟩ := row.val.step m sel (ip.trans loc.symm) run
    exact ⟨by unfold KernelTables; rw [ext],hold.agrees.agree (.reg 3) (row.property _) rfl⟩

theorem agreementBase_of_clearEntry (cover : GateTransferCoverage)
    (entry : ∀ {h s w}, FramesAt h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x401f36 → s.regValue .rbx = 0x44e040)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402187) : s.regValue .rbx = 0x44e040 :=
  forwardBase (peerClearIncoming cover)
    (by decide +kernel) entry clearKeep (k := 75) (by decide) (by decide) frames inv sel pc


theorem decodeGuardBase_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    (handlers : Pid1HandlerPremises) {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (atPC : s.RIP = 0x401f19 ∨ s.RIP = 0x401f30) : s.regValue .rbx = 0x44e040 := by
  have inc : ∀ {g t c}, Q g → Invariant installed g t c → ¬ ExceptionalIncoming g decodeGuardPath :=
    fun q prior => (L.past q).incoming prior guardChecked (by decide +kernel)
  have src {h t w} (qh : Q h) (fr : FramesAt h) (v : Invariant installed h t w) (act : Control.selected t)
      (pc : t.RIP = decodeGuardPath.pc 0) : t.regValue .rbx = 0x44e040 :=
    sec1ContinuationSession_when L base handlers qh fr v _ (Control.activeContext act.1 act.2) pc
  rcases atPC with branch | copy
  · exact forwardBase_when L inc (by decide +kernel) src decodeGuardStep (k := 6) (by decide) (by decide) q frames inv sel branch
  · exact forwardBase_when L inc (by decide +kernel) src decodeGuardStep (k := 10) (by decide) (by decide) q frames inv sel copy

theorem agreementBase_of_clearEntry_when {Q : List Edge → Prop} (L : LateFacts Q)
    (entry : ∀ {h s w}, Q h → FramesAt h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x401f36 → s.regValue .rbx = 0x44e040)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402187) : s.regValue .rbx = 0x44e040 :=
  forwardBase_when L (fun q prior => (L.past q).incoming prior clearChecked (by decide +kernel))
    (by decide +kernel) entry clearKeep (k := 75) (by decide) (by decide) q frames inv sel pc

end ProvableZdr.Gate.Proof.CallSetup
