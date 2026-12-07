import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyGuard
import ProvableZdr.Gate.Contracts.CallSetup.LoadSessionRegisters
import ProvableZdr.Gate.Contracts.Receive.AttestSeed

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Receive Census
open F4011a0P00 F4011a0P01

private def setup : InstructionPath :=
  ⟨fun j => ([0x401458,0x40145c] ++ attestSetupPCs ++ [0x401547]).getD j 0,25⟩

private def guardPath : InstructionPath :=
  ⟨fun j => ([0x40154c,0x40154e,0x401551,0x40155a,0x40155d,0x40155f,0x401561] : List (BitVec 64)).getD j 0,6⟩

private abbrev KeepRow := {row : FastEffectSite // ∀ t, Component.reg 13 ∉ (row.effect t).components}

private def keepRow (row : FastEffectSite) (ok : ∀ t, Component.reg 13 ∉ (row.effect t).components := by
    intro t
    first
    | (change Component.reg 13 ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg 13 ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg 13 ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg 13 ∉ [Component.flags,.rip]; decide)) : KeepRow := ⟨row,ok⟩

private noncomputable def earlyRows : List {r : GateEffectSite // ∀ t, Component.reg 13 ∉ (r.effect t).components} :=
  [⟨row401458,fun _ => of_decide_eq_true rfl⟩,⟨row401462,fun _ => of_decide_eq_true rfl⟩,
   ⟨row40146e,fun _ => of_decide_eq_true rfl⟩,⟨row40147a,fun _ => of_decide_eq_true rfl⟩]

private noncomputable def rows : List KeepRow := [
  keepRow row401486,
  keepRow row401492, keepRow row40149a, keepRow row4014a6, keepRow row4014ae, keepRow row4014ba,
  keepRow row4014c6, keepRow row4014d2, keepRow row4014de, keepRow row4014ea, keepRow row4014f6,
  keepRow row401502, keepRow row40150e, keepRow row40151a, keepRow row401522, keepRow row401527,
  keepRow row40152d, keepRow row401535, keepRow row401538, keepRow row401540,
  keepRow row40154c, keepRow row40154e, keepRow row401551, keepRow row40155a, keepRow row40155d]

private def Covered (p : InstructionPath) : Prop := ∀ j : Fin p.steps, p.pc j.val = 0x40145c ∨
  p.pc j.val = 0x40155f ∨ p.pc j.val ∈ earlyRows.map (fun r => r.val.pc) ∨ p.pc j.val ∈ rows.map (fun r => r.val.pc)

private theorem propagate (p : InstructionPath) (cover : GateTransferCoverage) (placed : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (bounds : ∀ j : Fin p.steps, ¬ ChildWindow (p.pc j.val).toNat ∧ p.pc (j.val+1) ≠ 0x400000)
    (covered : Covered p)
    (base : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = p.pc 0 → s.regValue .r13 = 0x447bb8)
    {h s w} (inv : Invariant installed h s w) (act : Control.selected s)
    (nonempty : 0 < p.steps) (pc : s.RIP = p.pc p.steps) : s.regValue .r13 = 0x447bb8 := by
  have inc : NoExceptionalIncoming p := NoExceptionalIncoming.of_transfers placed single cover
  refine (field_of_path_steps inc 0 (fun _ t => t.regValue .r13 = 0x447bb8) (fun j _ => bounds j)
    (fun view old => (register_view view _).trans old) ?_ inv nonempty (Nat.le_refl _)
    ⟨_,Control.activeContext act.1 act.2,pc⟩).2
  intro j _ hist t c i u es prior active ip prev run
  have old : t.regValue .r13 = 0x447bb8 := by
    by_cases start : j.val = 0
    · rw [start] at ip
      exact base prior active ip
    · exact prev (by omega)
  have m := prior.endpoint.refined.machine
  rcases covered j with cmp | skip | early | row
  · have pos := ip.trans cmp
    obtain ⟨_,ext,regs,_⟩ := jumpForm_step_exact (.jcc32 5 0x437b) m active
      (by rw [pos]; decide) (by rw [pos]; decide) (by rw [pos]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simpa only [State.regValue,regs] using old⟩
  · have pos := ip.trans skip
    obtain ⟨_,ext,regs,_⟩ := jumpForm_step_exact (.jcc8 5 0x30) m active
      (by rw [pos]; decide) (by rw [pos]; decide) (by rw [pos]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simpa only [State.regValue,regs] using old⟩
  · obtain ⟨r,_,site⟩ := List.mem_map.mp early
    obtain ⟨holds,ext⟩ := r.val.step m active (ip.trans site.symm) run
    have same : u.regValue .r13 = t.regValue .r13 := holds.agrees.agree (.reg 13) (r.property _) rfl
    exact ⟨by unfold KernelTables; rw [ext],same.trans old⟩
  · obtain ⟨r,_,site⟩ := List.mem_map.mp row
    obtain ⟨holds,_,ext⟩ := r.val.step m active (ip.trans site.symm) run
    have same : u.regValue .r13 = t.regValue .r13 := holds.agrees.agree (.reg 13) (r.property _) rfl
    exact ⟨by unfold KernelTables; rw [ext],same.trans old⟩

set_option maxRecDepth 32768 in
private theorem noReturnRow : All.allEntries.all (fun row => !(rowTargets row.1 row.2).contains 0x40154c) = true := by
  decide +kernel

/-- R13 from the completed draw is preserved by validator setup, the actual
SysV call and return, and the guard leading to the first word load. -/
theorem scalarCopyR13_of_drawReturn (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    (draw : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401458 → s.regValue .r13 = 0x447bb8)
    (own : ∀ {h s w}, Invariant installed h s w → FramesAt h)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401561) :
    s.regValue .r13 = 0x447bb8 := by
  apply propagate guardPath cover (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold Covered; decide +kernel) _ inv sel (by decide) pc
  intro hist t c prior active pos
  apply atCryptoContinuation (target := 0x40154c) (pc := 0x401547) (dst := 0x1019f0)
    (fun ctx => ctx.get .r13 = 0x447bb8) rmi sb handlers _ (by decide) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) _ (own prior) prior _ (Control.activeContext active.1 active.2) pos
  · intro row mem
    simpa using List.all_eq_true.mp noReturnRow row mem
  · intro z mem
    have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x40154c) = true := by decide +kernel
    simpa using List.all_eq_true.mp checked z mem
  · intro hist t i u es w live act run after ip
    obtain ⟨_,e,_,_,ret,_,_,before,call,atRet,_,saved⟩ := cryptoReturnHistory live act.1 run after
      (by rw [ip]; decide) (by rw [ip]; decide)
    have measured : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x40154c → row.1 = 0x401547 := by decide +kernel
    have site := measured _ call.call (atRet.symm.trans (congrArg BitVec.toNat ip))
    apply (saved .r13 (by decide)).trans
    exact propagate setup cover (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
      (by decide +kernel) (by unfold Covered; decide +kernel) draw before (CallSetup.active call) (by decide)
      (BitVec.toNat_inj.mp site)


private theorem propagate_when (p : InstructionPath) {Q : List Edge → Prop} (L : LateFacts Q) (placed : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (bounds : ∀ j : Fin p.steps, ¬ ChildWindow (p.pc j.val).toNat ∧ p.pc (j.val+1) ≠ 0x400000)
    (covered : Covered p)
    (base : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = p.pc 0 → s.regValue .r13 = 0x447bb8)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (act : Control.selected s)
    (nonempty : 0 < p.steps) (pc : s.RIP = p.pc p.steps) : s.regValue .r13 = 0x447bb8 := by
  have inc : ∀ {g t c}, Q g → Invariant installed g t c → ¬ ExceptionalIncoming g p :=
    fun q prior => (L.past q).incoming prior placed single
  refine (field_of_path_steps_when Q (fun q => L.trunc q) inc 0 (fun _ t => t.regValue .r13 = 0x447bb8) (fun j _ => bounds j)
    (fun view old => (register_view view _).trans old) ?_ q inv nonempty (Nat.le_refl _)
    ⟨_,Control.activeContext act.1 act.2,pc⟩).2
  intro j _ hist t c i u es qt prior active ip prev run
  have old : t.regValue .r13 = 0x447bb8 := by
    by_cases start : j.val = 0
    · rw [start] at ip
      exact base qt prior active ip
    · exact prev (by omega)
  have m := prior.endpoint.refined.machine
  rcases covered j with cmp | skip | early | row
  · have pos := ip.trans cmp
    obtain ⟨_,ext,regs,_⟩ := jumpForm_step_exact (.jcc32 5 0x437b) m active
      (by rw [pos]; decide) (by rw [pos]; decide) (by rw [pos]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simpa only [State.regValue,regs] using old⟩
  · have pos := ip.trans skip
    obtain ⟨_,ext,regs,_⟩ := jumpForm_step_exact (.jcc8 5 0x30) m active
      (by rw [pos]; decide) (by rw [pos]; decide) (by rw [pos]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simpa only [State.regValue,regs] using old⟩
  · obtain ⟨r,_,site⟩ := List.mem_map.mp early
    obtain ⟨holds,ext⟩ := r.val.step m active (ip.trans site.symm) run
    have same : u.regValue .r13 = t.regValue .r13 := holds.agrees.agree (.reg 13) (r.property _) rfl
    exact ⟨by unfold KernelTables; rw [ext],same.trans old⟩
  · obtain ⟨r,_,site⟩ := List.mem_map.mp row
    obtain ⟨holds,_,ext⟩ := r.val.step m active (ip.trans site.symm) run
    have same : u.regValue .r13 = t.regValue .r13 := holds.agrees.agree (.reg 13) (r.property _) rfl
    exact ⟨by unfold KernelTables; rw [ext],same.trans old⟩

theorem scalarCopyR13_of_drawReturn_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (draw : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401458 →
      s.regValue .r13 = 0x447bb8)
    (own : ∀ {h}, Q h → FramesAt h)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401561) :
    s.regValue .r13 = 0x447bb8 := by
  apply propagate_when guardPath L (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold Covered; decide +kernel) _ q inv sel (by decide) pc
  intro hist t c qt prior active pos
  apply atCryptoContinuation_when (target := 0x40154c) (pc := 0x401547) (dst := 0x1019f0)
    (fun ctx => ctx.get .r13 = 0x447bb8) L handlers _ (by decide) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) _ qt (own qt) prior _ (Control.activeContext active.1 active.2) pos
  · intro row mem
    simpa using List.all_eq_true.mp noReturnRow row mem
  · intro z mem
    have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x40154c) = true := by decide +kernel
    simpa using List.all_eq_true.mp checked z mem
  · intro hist t i u es w qs live act run after ip
    obtain ⟨_,e,_,_,ret,_,split,before,call,atRet,_,saved⟩ := cryptoReturnHistory live act.1 run after
      (by rw [ip]; decide) (by rw [ip]; decide)
    have measured : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x40154c → row.1 = 0x401547 := by decide +kernel
    have site := measured _ call.call (atRet.symm.trans (congrArg BitVec.toNat ip))
    apply (saved .r13 (by decide)).trans
    exact propagate_when setup L (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
      (by decide +kernel) (by unfold Covered; decide +kernel) draw (L.cut (L.trunc qs) split) before (CallSetup.active call) (by decide)
      (BitVec.toNat_inj.mp site)

end ProvableZdr.Gate.Proof.CallSetup
