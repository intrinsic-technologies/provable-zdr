import ProvableZdr.Gate.Contracts.CallSetup.DispatcherBackward
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.CallSetup.LastProtected

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge X86 X86Proofs

private theorem previous (j : Fin 4) {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = dispatcherGuardPath.pc (j.val+1)) :
    ∃ pre e tail c i, h = pre ++ e :: tail ∧ Invariant installed pre e.before c ∧ e.decision = .run i ∧
      Control.selected e.before ∧ e.before.RIP = dispatcherGuardPath.pc j.val ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧ tail.filterMap parentInstruction = [] ∧ (KernelTables e.before e.after → SameProcessView e.after s) := by
  have safe := dispatcher_guard_incoming_on transfers inv
  have away : ∀ k : Fin 4, dispatcherGuardPath.pc (k.val+1) ≠ 0x400000 ∧ ¬ChildWindow (dispatcherGuardPath.pc k).toNat := by decide +kernel
  obtain ⟨pre,e,tail,c,i,split,src,run,selected,pc,step,idles,frame⟩ := ExceptionalIncoming.last_step safe inv
    (show Fin dispatcherGuardPath.steps from j) ⟨_,Control.activeContext sel.1 sel.2,ip⟩ (away j).1 (away j).2
  exact ⟨pre,e,tail,c,i,split,src,run,selected,pc,step,List.filterMap_eq_nil_iff.mpr (fun x mem => (idles x mem).1),frame⟩

private theorem transfers_cut {h pre post : List Edge} {e : Edge} (t : PriorTransfers h)
    (split : h = pre ++ e :: post) : PriorTransfers pre := by
  subst split
  exact PriorTransfers.prefix t

private theorem reg_frame {s u} (v : SameProcessView s u) (r : Syntax.Reg) : u.regValue r = s.regValue r :=
  (congrArg (fun t : KernelState => t.regValue r) v.cpu).trans rfl

/-- Trace the table index and both pointer registers backwards through the
actual guarded dispatcher. The witness identifies the MOV that owned the
incoming op, SESSION and CONFIG, even across interleaved kernel decisions. -/
theorem reached_dispatcher_registers_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x4011c0) :
    ∃ pre mov tail c, h = pre ++ mov :: tail ∧ Invariant installed pre mov.before c ∧
      parentInstruction mov = some 0x4011b1 ∧
      tail.filterMap parentInstruction = [0x4011b4,0x4011b7,0x4011ba] ∧
      (let op := (mov.before.regValue .rdx).setWidth 32
       s.regValue .rax = (op - 1).zeroExtend 64 ∧ (op - 1).toNat ≤ 5 ∧
       s.regValue .rbx = mov.before.regValue .rdi ∧ s.regValue .rsi = mov.before.regValue .rsi ∧
       s.regValue .rdx = mov.before.regValue .rdx) := by
  obtain ⟨h3,ja,t3,c3,i3,p3,v3,r3,a3,k3,step3,empty3,frame3⟩ := previous 3 transfers inv sel ip
  have q3 : PriorTransfers h3 := transfers_cut transfers p3
  obtain ⟨h2,cmp,t2,c2,i2,p2,v2,r2,a2,k2,step2,empty2,frame2⟩ := previous 2 q3 v3 a3 k3
  have q2 : PriorTransfers h2 := transfers_cut q3 p2
  obtain ⟨h1,lea,t1,c1,i1,p1,v1,r1,a1,k1,step1,empty1,frame1⟩ := previous 1 q2 v2 a2 k2
  obtain ⟨pre,mov,t0,c0,i0,p0,v0,r0,a0,k0,step0,empty0,frame0⟩ := previous 0 (transfers_cut q2 p1) v1 a1 k1
  obtain ⟨tables0,bx0,si0,dx0⟩ := dispatcher_mov_effect v0.endpoint.refined.machine a0 k0 step0
  obtain ⟨tables1,ax1,bx1,si1,dx1⟩ := dispatcher_lea_registers v1.endpoint.refined.machine a1 k1 step1
  obtain ⟨tables2,regs2,small⟩ := dispatcher_cmp_effect v2.endpoint.refined.machine a2 k2 step2
  obtain ⟨tables3,regs3,fall⟩ := dispatcher_ja_effect v3.endpoint.refined.machine a3 k3 step3
  have f0 := frame0 tables0
  have f1 := frame1 tables1
  have f2 := frame2 tables2
  have f3 := frame3 tables3
  have cmpFlags : ja.before.RFLAGS = cmp.after.RFLAGS := (congrArg (fun t : KernelState => t.RFLAGS) f2.cpu).trans rfl
  have endIP : ja.after.RIP = 0x4011c0 := ((congrArg (fun t : KernelState => t.RIP) f3.cpu).trans rfl).symm.trans ip
  have cc := fall endIP
  rw [cmpFlags] at cc
  have copied (r : Syntax.Reg) : s.regValue r = lea.after.regValue r := by
    rw [reg_frame f3,regs3,reg_frame f2,regs2,reg_frame f1]
  have op : lea.before.regValue .rdx = mov.before.regValue .rdx := (reg_frame f0 _).trans dx0
  have raw := (reg_frame f1 .rax).trans ax1
  rw [op] at raw ax1
  have recorded {e : Edge} {i pc} (choice : e.decision = .run i) (active : Control.selected e.before) (atPC : e.before.RIP = pc) :
      parentInstruction e = some pc := by simp [parentInstruction,choice,active.1,active.2,atPC]
  have leaPC : parentInstruction lea = some 0x4011b4 := recorded r1 a1 k1
  have cmpPC : parentInstruction cmp = some 0x4011b7 := recorded r2 a2 k2
  have jaPC : parentInstruction ja = some 0x4011ba := recorded r3 a3 k3
  refine ⟨pre,mov,t0 ++ lea :: t1 ++ cmp :: t2 ++ ja :: t3,c0,?_,v0,?_,?_,(copied .rax).trans ax1,?_,?_,?_,(copied .rdx).trans (dx1.trans op)⟩
  · simp [p3,p2,p1,p0,List.append_assoc]
  · have atMov : mov.before.RIP = 0x4011b1 := k0
    simp [parentInstruction,r0,a0.1,a0.2,atMov]
  · simp [List.filterMap_append,empty0,empty1,empty2,empty3,leaPC,cmpPC,jaPC]
  · have b := small cc
    rw [raw] at b
    simpa using b
  · exact (copied .rbx).trans (bx1.trans ((reg_frame f0 _).trans bx0))
  · exact (copied .rsi).trans (si1.trans ((reg_frame f0 _).trans si0))

theorem reached_dispatcher_arguments_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x4011c0) :
    ∃ pre mov tail c, h = pre ++ mov :: tail ∧ Invariant installed pre mov.before c ∧
      parentInstruction mov = some 0x4011b1 ∧
      tail.filterMap parentInstruction = [0x4011b4,0x4011b7,0x4011ba] ∧
      (let op := (mov.before.regValue .rdx).setWidth 32
       s.regValue .rax = (op - 1).zeroExtend 64 ∧ (op - 1).toNat ≤ 5 ∧
       s.regValue .rbx = mov.before.regValue .rdi ∧ s.regValue .rsi = mov.before.regValue .rsi) := by
  obtain ⟨pre,mov,tail,c,split,src,ipMov,trace,ax,bound,bx,si,_⟩ :=
    reached_dispatcher_registers_on transfers inv sel ip
  exact ⟨pre,mov,tail,c,split,src,ipMov,trace,ax,bound,bx,si⟩

end ProvableZdr.Gate.Proof.CallSetup
