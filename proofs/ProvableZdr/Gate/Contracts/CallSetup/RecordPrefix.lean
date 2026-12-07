import ProvableZdr.Gate.Contracts.CallSetup.RecordHead

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P00

private def prefixPath : InstructionPath :=
  ⟨fun j => ([0x4011dc,0x4011e3,0x4011e6,0x4011ed,0x4011f3,0x4011f5,0x4011f8,
    0x4011fc,0x4011ff,0x401206,0x40120e,0x401212] : List (BitVec 64)).getD j 0,11⟩

set_option maxRecDepth 32768 in
private theorem checked : ∀ j : Fin prefixPath.steps, All.allEntries.all (pathRowCheck prefixPath j) = true := by
  decide +kernel

private theorem keep {h s u i es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es)
    (bx : ∀ t, Component.reg 3 ∉ (row.effect t).components)
    (ax : ∀ t, Component.reg 0 ∉ (row.effect t).components) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rax = s.regValue .rax := by
  obtain ⟨hold,ext⟩ := row.step m sel ip run
  exact ⟨by unfold KernelTables; rw [ext],hold.agrees.agree (.reg 3) (bx _) rfl,
    hold.agrees.agree (.reg 0) (ax _) rfl⟩

private theorem prefixStep {h s u i es} (j : Fin prefixPath.steps) (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j.val) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rax = s.regValue .rax := by
  match j with
  | ⟨0,_⟩ => apply keep row4011dc m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.reg 6,.rip] <;> decide
  | ⟨1,_⟩ => apply keep row4011e3 m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.reg 6,.rip] <;> decide
  | ⟨2,_⟩ => apply keep row4011e6 m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.flags,.rip] <;> decide
  | ⟨3,_⟩ =>
    change s.RIP = 0x4011ed at ip
    obtain ⟨ext,regs,_⟩ := (JumpForm.jcc32 5 0x45ea).step m sel
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,regs],by simp [State.regValue,regs]⟩
  | ⟨4,_⟩ => apply keep row4011f3 m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.reg 7,.flags,.rip] <;> decide
  | ⟨5,_⟩ => apply keep row4011f5 m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.flags,.rip] <;> decide
  | ⟨6,_⟩ => apply keep row4011f8 m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.reg 7,.rip] <;> decide
  | ⟨7,_⟩ => apply keep row4011fc m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.reg 7,.flags,.rip] <;> decide
  | ⟨8,_⟩ => apply keep row4011ff m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.mem _ _,.rip] <;> simp
  | ⟨9,_⟩ => apply keep row401206 m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.mem _ _,.rip] <;> simp
  | ⟨10,_⟩ => apply keep row40120e m sel ip run <;> intro t <;> change Component.reg _ ∉ [Component.reg 15,.rip] <;> decide
  | ⟨n+11,lt⟩ => change n+11 < 11 at lt; omega

/-- The record label and session pointer survive the sequence-number check and nonce stores. -/
theorem recordPrefix_on {h s w} (pm : PastMachine h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401212) :
    s.regValue .rbx = 0x44e040 ∧ RecordLabel s := by
  refine (field_of_path_steps_when (b := prefixPath) PastMachine (fun q => PastMachine.trunc q)
    (fun q iv => PastMachine.not_of_rows (by decide +kernel) checked q iv) 0 (fun _ t => t.regValue .rbx = 0x44e040 ∧ RecordLabel t)
    (by decide +kernel) ?_ ?_ pm inv (k := 11) (by decide) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro _ t u view pair
    exact ⟨(Receive.register_view view .rbx).trans pair.1,
      by simpa only [RecordLabel,Receive.register_view view .rax] using pair.2⟩
  · intro j _ h t w i u es q prior active ip prev run
    obtain ⟨tables,bx,ax⟩ := prefixStep j prior.endpoint.refined.machine active ip run
    have fields : t.regValue .rbx = 0x44e040 ∧ RecordLabel t := by
      by_cases first : j.val = 0
      · exact recordHead_on q prior active (ip.trans (first ▸ (show prefixPath.pc 0 = 0x4011dc by decide)))
      · exact prev (by omega)
    exact ⟨tables,bx.trans fields.1,by simpa only [RecordLabel,ax] using fields.2⟩

end ProvableZdr.Gate.Proof.CallSetup
