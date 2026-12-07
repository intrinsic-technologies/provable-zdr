import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherReached
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P00

private def recordHeadPath : InstructionPath :=
  ⟨fun j => ([0x4011c0,0x4011c7,0x4011ca,0x4011d1,0x4011d8,0x4011dc] : List (BitVec 64)).getD j 0,5⟩

set_option maxRecDepth 32768 in
private theorem checked : ∀ j : Fin recordHeadPath.steps,
    All.allEntries.all (pathRowCheck recordHeadPath j) = true := by decide +kernel

def RecordLabel (s : KernelState) : Prop := s.regValue .rax = 0x4072c6 ∨ s.regValue .rax = 0x4070e0

private def labelField : Nat → KernelState → Prop
  | 3, s => s.regValue .rsi = 0x4070e0
  | 4, s => s.regValue .rsi = 0x4070e0 ∧ s.regValue .rax = 0x4072c6
  | 5, s => RecordLabel s
  | _, _ => True

private def fields (j : Nat) (s : KernelState) : Prop := s.regValue .rbx = 0x44e040 ∧ labelField j s

theorem recordHead_on {h s w} (pm : PastMachine h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4011dc) :
    s.regValue .rbx = 0x44e040 ∧ RecordLabel s := by
  refine (field_of_path_steps_when (b := recordHeadPath) PastMachine (fun q => PastMachine.trunc q)
    (fun q iv => PastMachine.not_of_rows (by decide +kernel) checked q iv) 0 fields (by decide +kernel) ?_ ?_ pm inv (k := 5)
    (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro j s u view old
    obtain ⟨bx,prior⟩ := old
    refine ⟨(Receive.register_view view .rbx).trans bx,?_⟩
    have ax := Receive.register_view view .rax
    have si := Receive.register_view view .rsi
    match j with
    | 3 | 4 | 5 => simpa only [labelField,RecordLabel,ax,si] using prior
    | 0 | 1 | 2 | _+6 => trivial
  · intro j _ h t w i u es q prior active ip prev run
    have m := prior.endpoint.refined.machine
    match j with
    | ⟨0,_⟩ =>
      obtain ⟨_,mov,_,_,split,src,record,_,_,_,bx,_⟩ := reached_dispatcher_arguments_on q.1 prior active ip
      obtain ⟨_,_,selected,movPC⟩ := parentInstruction_source record
      have qm := (PastMachine.cut q split).1
      have session := Receive.gate_phase_session_on qm.1 qm.2 src selected movPC
      obtain ⟨tables,regs⟩ := dispatcher_jump_frame m active ip run
      exact ⟨tables,(regs .rbx).trans (bx.trans session),True.intro⟩
    | ⟨1,_⟩ =>
      obtain ⟨hold,ext⟩ := row4011c7.step m active ip run
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.flags,.rip]; decide) rfl
      exact ⟨by unfold KernelTables; rw [ext],bx.trans (prev (by change 0 < 1; decide)).1,True.intro⟩
    | ⟨2,_⟩ =>
      obtain ⟨hold,ext⟩ := row4011ca.step m active ip run
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
      exact ⟨by unfold KernelTables; rw [ext],bx.trans (prev (by change 0 < 2; decide)).1,hold.writes⟩
    | ⟨3,_⟩ =>
      obtain ⟨hold,ext⟩ := row4011d1.step m active ip run
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have si : u.regValue .rsi = t.regValue .rsi := hold.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      obtain ⟨session,label⟩ := prev (by change 0 < 3; decide)
      exact ⟨by unfold KernelTables; rw [ext],bx.trans session,si.trans label,hold.writes⟩
    | ⟨4,_⟩ =>
      obtain ⟨hold,ext⟩ := row4011d8.step m active ip run
      obtain ⟨session,si,ax⟩ := prev (by change 0 < 4; decide)
      have bx : u.regValue .rbx = t.regValue .rbx := hold.agrees.agree (.reg 3) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
      have result := hold.writes
      change u.regValue .rax = (if _ then t.regValue .rsi else t.regValue .rax) at result
      refine ⟨by unfold KernelTables; rw [ext],bx.trans session,?_⟩
      change u.regValue .rax = 0x4072c6 ∨ u.regValue .rax = 0x4070e0
      split at result
      · exact .inr (result.trans si)
      · exact .inl (result.trans ax)
    | ⟨n+5,lt⟩ => change n+5 < 5 at lt; omega

theorem recordHead_of_machine (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (_sb : SwitchBounds) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4011dc) :
    s.regValue .rbx = 0x44e040 ∧ RecordLabel s :=
  recordHead_on (PastMachine.of_global rmi cover inv) inv sel pc

end ProvableZdr.Gate.Proof.CallSetup
