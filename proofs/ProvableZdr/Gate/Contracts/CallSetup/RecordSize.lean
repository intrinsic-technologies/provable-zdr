import ProvableZdr.Gate.Contracts.CallSetup.RecordPrefix
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P00

private def sizePath : InstructionPath :=
  ⟨fun j => ([0x401212,0x401219,0x40121f,0x401223,0x401229] : List (BitVec 64)).getD j 0,4⟩

set_option maxRecDepth 32768 in
private theorem checked : ∀ j : Fin sizePath.steps, All.allEntries.all (pathRowCheck sizePath j) = true := by
  decide +kernel

private def lengthField : Nat → KernelState → Prop
  | 0, _ => True
  | 1, s => (StatusFlags.ofRFLAGS s.RFLAGS).CF = decide ((s.regValue .r15).toNat < 0x100009)
  | 2, s => s.RIP = 0x40121f → (s.regValue .r15).toNat ≤ 0x100008
  | _, s => (s.regValue .r15).toNat ≤ 0x100008

private def fields (j : Nat) (s : KernelState) : Prop :=
  s.regValue .rbx = 0x44e040 ∧ RecordLabel s ∧ lengthField j s

/-- Both record length checks preserve the session pointer and AAD label. The
fallthrough of the unsigned upper-bound check bounds the ciphertext length. -/
theorem recordSize_on {h s w} (pm : PastMachine h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401229) :
    s.regValue .rbx = 0x44e040 ∧ RecordLabel s ∧ (s.regValue .r15).toNat ≤ 0x100008 := by
  refine (field_of_path_steps_when (b := sizePath) PastMachine (fun q => PastMachine.trunc q)
    (fun q iv => PastMachine.not_of_rows (by decide +kernel) checked q iv) 0 fields (by decide +kernel) ?_ ?_ pm inv (k := 4) (by decide)
    (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro j t u view old
    obtain ⟨base,label,len⟩ := old
    refine ⟨(Receive.register_view view .rbx).trans base,
      by simpa only [RecordLabel,Receive.register_view view .rax] using label,?_⟩
    have rip : u.RIP = t.RIP := (congrArg (fun v : KernelState => v.RIP) view.cpu).trans rfl
    have flags : u.RFLAGS = t.RFLAGS := (congrArg (fun v : KernelState => v.RFLAGS) view.cpu).trans rfl
    have count := Receive.register_view view .r15
    match j with
    | 0 => trivial
    | 1 => simpa only [lengthField,count,flags] using len
    | 2 => simpa only [lengthField,count,rip] using len
    | _+3 => simpa only [lengthField,count] using len
  · intro j _ h t w i u es q prior active ip prev run
    have m := prior.endpoint.refined.machine
    match j with
    | ⟨0,_⟩ =>
      obtain ⟨base,label⟩ := recordPrefix_on q prior active ip
      obtain ⟨hold,ext⟩ := row401212.step m active ip run
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],bx.trans base,by simpa only [RecordLabel,ax] using label,?_⟩
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .r15).toNat < 0x100009)
      rw [count]
      exact hold.flags.1
    | ⟨1,_⟩ =>
      obtain ⟨base,label,cf⟩ := prev (by change 0 < 1; decide)
      obtain ⟨ext,regs,_,_,_,dest⟩ := Launch.jcc32_exact_step (pc := 0x401219) 3 0x44f4 m active ip
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
      have same (r : Syntax.Reg) : u.regValue r = t.regValue r := by simp [State.regValue,regs]
      refine ⟨by unfold KernelTables; rw [ext],(same _).trans base,by simpa only [RecordLabel,same] using label,?_⟩
      intro fall
      rcases dest with ⟨_,taken⟩ | ⟨no,_⟩
      · exact ((by decide : (JumpForm.jcc32 3 0x44f4).target 0x401219 ≠ 0x40121f) (taken.symm.trans fall)).elim
      · change (!(StatusFlags.ofRFLAGS t.RFLAGS).CF) = false at no
        change (StatusFlags.ofRFLAGS t.RFLAGS).CF = decide ((t.regValue .r15).toNat < 0x100009) at cf
        rw [cf] at no
        have lt : (t.regValue .r15).toNat < 0x100009 := by simpa using no
        rw [same]
        exact Nat.le_of_lt_succ lt
    | ⟨2,_⟩ =>
      obtain ⟨base,label,len⟩ := prev (by change 0 < 2; decide)
      obtain ⟨hold,ext⟩ := row40121f.step m active ip run
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      exact ⟨by unfold KernelTables; rw [ext],bx.trans base,by simpa only [RecordLabel,ax] using label,
        by change (u.regValue .r15).toNat ≤ _; rw [count]; exact len ip⟩
    | ⟨3,_⟩ =>
      obtain ⟨base,label,len⟩ := prev (by change 0 < 3; decide)
      change t.RIP = 0x401223 at ip
      obtain ⟨ext,regs,_⟩ := (JumpForm.jcc32 2 0x45b4).step m active
        (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
      have same (r : Syntax.Reg) : u.regValue r = t.regValue r := by simp [State.regValue,regs]
      exact ⟨by unfold KernelTables; rw [ext],(same _).trans base,by simpa only [RecordLabel,same] using label,
        by simpa only [lengthField,same] using len⟩
    | ⟨n+4,lt⟩ => change n+4 < 4 at lt; omega

end ProvableZdr.Gate.Proof.CallSetup
