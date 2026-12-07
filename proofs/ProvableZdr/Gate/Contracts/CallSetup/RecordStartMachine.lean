import ProvableZdr.Gate.Contracts.CallSetup.RecordSize
import ProvableZdr.Gate.Contracts.CallSetup.OpenAssigned

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P00

private def setupPath : InstructionPath :=
  ⟨fun j => ([0x401229,0x40122c,0x40122f,0x401236,0x40123d,0x401245] : List (BitVec 64)).getD j 0,5⟩

set_option maxRecDepth 32768 in
private theorem checked : ∀ j : Fin setupPath.steps, All.allEntries.all (pathRowCheck setupPath j) = true := by
  decide +kernel

private def pointers : Nat → KernelState → Prop
  | 3, s => s.regValue .rbx = 0x44e040 ∧ s.regValue .r14 = 0x4510c8
  | 4, s => s.regValue .rbx = 0x451060 ∧ s.regValue .r14 = 0x4510c8
  | 5, s => s.regValue .rbx = 0x451060 ∧ s.regValue .r14 = 0x4510c8 ∧ s.regValue .rsi = 0x447bb0
  | _, s => s.regValue .rbx = 0x44e040

private def fields (j : Nat) (s : KernelState) : Prop :=
  RecordLabel s ∧ (s.regValue .r15).toNat ≤ 0x100008 ∧ pointers j s

/-- The common REQ/END path prepares the record key, nonce, AAD and buffer for the
decrypt call. The upper length bound is the fallthrough fact of the earlier JAE. -/
theorem recordStart_on {h s w} (pm : PastMachine h) (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x401245) :
    s.regValue .rbx = 0x451060 ∧ s.regValue .rsi = 0x447bb0 ∧
      (s.regValue .rax = 0x4072c6 ∨ s.regValue .rax = 0x4070e0) ∧
      s.regValue .r14 = 0x4510c8 ∧ reg s .r15 ≤ 0x100008 := by
  have got := field_of_path_steps_when (b := setupPath) PastMachine (fun q => PastMachine.trunc q)
    (fun q iv => PastMachine.not_of_rows (by decide +kernel) checked q iv) 0 fields (by decide +kernel) (idle := ?_) (run := ?_) pm inv
    (k := 5) (by decide) (by decide) ⟨_,Control.activeContext active.1 active.2,pc⟩
  · obtain ⟨_,label,len,base,buf,nonce⟩ := got
    exact ⟨base,nonce,label,buf,len⟩
  · intro j t u view old
    obtain ⟨label,len,ptr⟩ := old
    have same := Receive.register_view view
    refine ⟨by simpa only [RecordLabel,same] using label,by simpa only [same] using len,?_⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simpa only [pointers,same] using ptr
  · intro j _ h t w i u es q prior sel ip prev run
    have m := prior.endpoint.refined.machine
    have source : fields j.val t := by
      by_cases first : j.val = 0
      · have pos : t.RIP = 0x401229 := ip.trans (first ▸ (show setupPath.pc 0 = 0x401229 by decide))
        obtain ⟨base,label,len⟩ := recordSize_on q prior sel pos
        rw [first]
        exact ⟨label,len,base⟩
      · exact prev (by omega)
    obtain ⟨label,len,ptr⟩ := source
    match j with
    | ⟨0,_⟩ =>
      obtain ⟨hold,ext⟩ := row401229.step m sel ip run
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],by simpa only [RecordLabel,ax] using label,by simpa only [count] using len,?_⟩
      exact bx.trans ptr
    | ⟨1,_⟩ =>
      obtain ⟨hold,ext⟩ := row40122c.step m sel ip run
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],by simpa only [RecordLabel,ax] using label,by simpa only [count] using len,?_⟩
      exact bx.trans ptr
    | ⟨2,_⟩ =>
      obtain ⟨hold,ext⟩ := row40122f.step m sel ip run
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],by simpa only [RecordLabel,ax] using label,by simpa only [count] using len,?_⟩
      have out := hold.writes
      change u.regValue .r14 = t.regValue .rbx + 0x3088 at out
      change t.regValue .rbx = 0x44e040 at ptr
      rw [ptr] at out
      exact ⟨bx.trans ptr,out⟩
    | ⟨3,_⟩ =>
      obtain ⟨hold,ext⟩ := row401236.step m sel ip run
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      have buf : u.regValue .r14 = t.regValue .r14 := hold.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 3,.flags,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],by simpa only [RecordLabel,ax] using label,by simpa only [count] using len,?_⟩
      obtain ⟨base,buffer⟩ := ptr
      have key := hold.writes
      change u.regValue .rbx = t.regValue .rbx + 0x3020 at key
      rw [base] at key
      exact ⟨key,buf.trans buffer⟩
    | ⟨4,_⟩ =>
      obtain ⟨hold,ext⟩ := row40123d.step m sel ip run
      have ax : u.regValue .rax = t.regValue .rax := hold.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have count : u.regValue .r15 = t.regValue .r15 := hold.agrees.agree (.reg 15) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      have buf : u.regValue .r14 = t.regValue .r14 := hold.agrees.agree (.reg 14) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      refine ⟨by unfold KernelTables; rw [ext],by simpa only [RecordLabel,ax] using label,by simpa only [count] using len,?_⟩
      obtain ⟨base,buffer⟩ := ptr
      have nonce := hold.writes
      change u.regValue .rsi = t.regValue .rsp + 0x1e0 at nonce
      change t.RIP = 0x40123d at ip
      have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (m.dispatcher.stack _
        (Control.activeContext sel.1 sel.2) (.inl
        (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip]; decide)))
      rw [stack] at nonce
      exact ⟨bx.trans base,buf.trans buffer,nonce⟩
    | ⟨n+5,lt⟩ => change n+5 < 5 at lt; omega

theorem recordStart_of_machine (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (_sb : SwitchBounds) : RecordStart :=
  fun inv active pc => recordStart_on (PastMachine.of_global rmi cover inv) inv active pc

end ProvableZdr.Gate.Proof.CallSetup
