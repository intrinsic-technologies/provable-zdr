import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.CallSetup.GcmConsumers
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P00

private def weightsPath : InstructionPath :=
  ⟨fun j => ([0x40133a,0x401341,0x401347,0x40134d,0x401350,0x40135b,
     0x401363,0x401367,0x40136d] : List (BitVec 64)).getD j 0,8⟩

set_option maxRecDepth 32768 in
private theorem checked : ∀ j : Fin weightsPath.steps, All.allEntries.all (pathRowCheck weightsPath j) = true := by
  decide +kernel

/-- At the JAE the comparison is still in CF. At its fallthrough the length bound holds. -/
private def lengthField : Nat → KernelState → Prop
  | 0, _ => True
  | 1, s => (StatusFlags.ofRFLAGS s.RFLAGS).CF = decide ((s.regValue .rcx).toNat < 0x100011)
  | 2, s => s.RIP = 0x401347 → (s.regValue .rcx).toNat ≤ 0x100010
  | _, s => (s.regValue .rcx).toNat ≤ 0x100010

private def field (j : Nat) (s : KernelState) : Prop := s.regValue .rbx = 0x44e040 ∧ lengthField j s

private theorem keepPair {h s u i es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es)
    (bx : ∀ t, Component.reg 3 ∉ (row.effect t).components)
    (cx : ∀ t, Component.reg 1 ∉ (row.effect t).components) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rcx = s.regValue .rcx := by
  obtain ⟨hold,ext⟩ := row.step m sel ip run
  exact ⟨by unfold KernelTables; rw [ext], hold.agrees.agree (.reg 3) (bx _) rfl,
    hold.agrees.agree (.reg 1) (cx _) rfl⟩

private theorem tailRegs {h s u i es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (pcs : s.RIP ∈ [0x401347,0x40134d,0x401350,0x40135b,0x401363,0x401367]) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rcx = s.regValue .rcx := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
  rcases pcs with pc | pc | pc | pc | pc | pc
  · apply keepPair row401347 m sel pc run <;> intro t <;> change Component.reg _ ∉ [Component.reg 0,.rip] <;> decide
  · apply keepPair row40134d m sel pc run <;> intro t <;> change Component.reg _ ∉ [Component.reg 0,.rip] <;> decide
  · apply keepPair row401350 m sel pc run <;> intro t <;> change Component.reg _ ∉ [Component.mem _ _,.rip] <;> simp
  · apply keepPair row40135b m sel pc run <;> intro t <;> change Component.reg _ ∉ [Component.mem _ _,.rip] <;> simp
  · apply keepPair row401363 m sel pc run <;> intro t <;> change Component.reg _ ∉ [Component.flags,.rip] <;> decide
  · obtain ⟨ext,regs,_⟩ := (JumpForm.jcc32 2 0x4470).step m sel
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
    exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,regs],by simp [State.regValue,regs]⟩

private theorem weightsSource_core (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h weightsPath)
    (entry : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x40133a → s.regValue .rbx = 0x44e040) {h s w} (qh : Q h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x40136d) : s.regValue .rbx = 0x44e040 ∧ reg s .rcx ≤ 0x100010 := by
  have got := field_of_path_steps_when Q back (b := weightsPath) incoming 0 field (by decide +kernel) (idle := ?_) (run := ?_) qh inv
    (k := 8) (by decide) (by decide) ⟨_,Control.activeContext active.1 active.2,pc⟩
  · exact got.2
  · intro j t u view old
    have rip : u.RIP = t.RIP := (congrArg (fun v : KernelState => v.RIP) view.cpu).trans rfl
    have flags : u.RFLAGS = t.RFLAGS := (congrArg (fun v : KernelState => v.RFLAGS) view.cpu).trans rfl
    have cx := Receive.register_view view .rcx
    refine ⟨(Receive.register_view view .rbx).trans old.1,?_⟩
    have prior := old.2
    match j with
    | 0 => trivial
    | 1 => simpa only [lengthField,cx,flags] using prior
    | 2 => simpa only [lengthField,cx,rip] using prior
    | _+3 => simpa only [lengthField,cx] using prior
  · intro j _ h t w i u es qpre prior sel ip prev run
    have m := prior.endpoint.refined.machine
    match j with
    | ⟨0,_⟩ =>
      obtain ⟨hold,ext⟩ := row40133a.step m sel ip run
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have cx : u.regValue .rcx = t.regValue .rcx := hold.agrees.agree (.reg 1) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],bx.trans (entry qpre prior sel ip),?_⟩
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rcx).toNat < 0x100011)
      rw [cx]
      exact hold.flags.1
    | ⟨1,_⟩ =>
      obtain ⟨ext,regs,_,_,_,dest⟩ := Launch.jcc32_exact_step (pc := 0x401341) 3 0x43de m sel ip
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
      have bx : u.regValue .rbx = t.regValue .rbx := by simp [State.regValue,regs]
      have cx : u.regValue .rcx = t.regValue .rcx := by simp [State.regValue,regs]
      obtain ⟨session,cf⟩ := prev (by change 0 < 1; decide)
      refine ⟨by unfold KernelTables; rw [ext],bx.trans session,?_⟩
      intro fall
      rcases dest with ⟨_,taken⟩ | ⟨no,_⟩
      · exact ((by decide : (JumpForm.jcc32 3 0x43de).target 0x401341 ≠ 0x401347) (taken.symm.trans fall)).elim
      · change (!(StatusFlags.ofRFLAGS t.RFLAGS).CF) = false at no
        change (StatusFlags.ofRFLAGS t.RFLAGS).CF = decide ((t.regValue .rcx).toNat < 0x100011) at cf
        rw [cf] at no
        have lt : (t.regValue .rcx).toNat < 0x100011 := by simpa using no
        rw [cx]
        exact Nat.le_of_lt_succ lt
    | ⟨n+2,bound⟩ =>
      change n + 2 < 8 at bound
      have pcs : ∀ k : Fin weightsPath.steps, 2 ≤ k.val → weightsPath.pc k.val ∈
          [0x401347,0x40134d,0x401350,0x40135b,0x401363,0x401367] := by decide
      obtain ⟨tables,bx,cx⟩ := tailRegs m sel run (ip ▸ pcs ⟨n+2,bound⟩ (by simp))
      obtain ⟨session,old⟩ := prev (by change 0 < n+2; omega)
      refine ⟨tables,bx.trans session,?_⟩
      change (u.regValue .rcx).toNat ≤ 0x100010
      rw [cx]
      cases n with
      | zero => exact old ip
      | succ => exact old

theorem weightsSource_at (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h) (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (sb : SwitchBounds) (entry : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x40133a → s.regValue .rbx = 0x44e040) {h s w} (qh : Q h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x40136d) : s.regValue .rbx = 0x44e040 ∧ reg s .rcx ≤ 0x100010 :=
  weightsSource_core Q back (fun _ iv => NoExceptionalIncoming.of_rows rmi sb (by decide +kernel) checked iv)
    entry qh inv active pc

/-- The WEIGHTS session and length bound from the history's own past. -/
theorem weightsSource_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (past : ∀ {h}, Q h → PastMachine h)
    (entry : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x40133a → s.regValue .rbx = 0x44e040) {h s w} (qh : Q h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x40136d) : s.regValue .rbx = 0x44e040 ∧ reg s .rcx ≤ 0x100010 :=
  weightsSource_core Q back (fun q iv => PastMachine.not_of_rows (by decide +kernel) checked (past q) iv)
    entry qh inv active pc

end ProvableZdr.Gate.Proof.CallSetup
