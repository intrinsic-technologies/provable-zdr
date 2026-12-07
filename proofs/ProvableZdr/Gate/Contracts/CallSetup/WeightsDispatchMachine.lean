import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherReached
import ProvableZdr.Gate.Contracts.CallSetup.PanicReturn
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Census.NonPid1Frame

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs CryptoBridge Census

private def weightsJump : InstructionPath := ⟨fun j => if j = 0 then 0x4011c0 else 0x40133a,1⟩

set_option maxRecDepth 32768 in
private theorem checked : All.allEntries.all (pathRowCheck weightsJump ⟨0,by decide⟩) = true := by decide +kernel

private theorem weightsJumpIncoming (handlers : Pid1HandlerPremises) {h s w} (pm : PastMachine h)
    (frames : FramesAt h) (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h weightsJump := by
  rintro ⟨pre,e,tail,v,split,src,j,atPC,bad⟩
  obtain ⟨qp,mi⟩ := PastMachine.cut pm split
  have zero : j = ⟨0,by decide⟩ := Fin.ext (by change j.val = 0; have n := j.isLt; change j.val < 1 at n; omega)
  subst j
  change parentAt e.after 0x40133a at atPC
  have step : Engine.step P e.before e.decision = .next e.after e.events := by
    rw [split] at inv; exact (last_segment inv.reached).1
  apply bad
  cases record : parentInstruction e with
  | none =>
    left
    refine ⟨record,?_⟩
    obtain ⟨ctx,seen,pc⟩ := atPC
    have frame := (nonPid1Frame_step handlers src mi step (fun i run active => by
      simp [parentInstruction, run, active.1, active.2] at record)).1
    rcases frame.visible _ seen with same | ⟨task,entry,val,found,held,rfl⟩
    · exact ⟨ctx,same,pc⟩
    · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) held
      have excluded : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x40133a) = true := by decide +kernel
      have no := List.all_eq_true.mp excluded _ regs.site
      change entry.returnPoint.rip = 0x40133a at pc
      rw [← ret,pc] at no
      exact Bool.noConfusion no
  | some pc =>
    obtain ⟨i,decision,active,ip⟩ := parentInstruction_source record
    rcases e with ⟨t,d,u,es⟩
    change d = .run i at decision
    subst d
    rcases rowSource_or_return_at (PastMachine.bound qp src active) src active step atPC (by decide) (src := 0x4011c0) (fun row mem hit => by
      have yes := List.all_eq_true.mp checked row mem
      change (row.1 == 0x4011c0 || !(rowTargets row.1 row.2).contains 0x40133a) = true at yes
      change (0x40133a : BitVec 64) ∈ rowTargets row.1 row.2 at hit
      exact (Bool.or_eq_true_iff.mp yes).elim (fun eq => beq_iff_eq.mp eq)
        (fun no => False.elim (by simp at no; exact no hit))) with atJump | ⟨op,word⟩ | ⟨call,im,ret,issued,mem,cont⟩
    · right
      exact ⟨record.trans (congrArg some (ip.symm.trans atJump)),_,Control.activeContext active.1 active.2,atJump⟩
    · obtain ⟨f,older,stack,top,saved⟩ := frames split active op
      have member : f ∈ callStack pre := stack ▸ List.mem_cons_self
      exact (panicFrame_not_at_ret src member op.2.2 ((saved.stackTop_eq active top).symm.trans word)).elim
    · have caller := frame_caller_pc mem
      rw [cont,show previousStart (0x40133a : BitVec 64).toNat = some 0x401335 by decide +kernel] at caller
      have no := List.all_eq_true.mp (by decide +kernel :
        ReleasePC.cryptoCalls.all (fun row => row.1 != 0x401335) = true) _ issued.call
      have prePC : call.before.RIP.toNat = 0x401335 := Option.some.inj caller.symm
      simp [prePC] at no

/-- RBX at WEIGHTS comes from the guarded indirect jump in this history.
The panic CALL ending at the same address retires its frames before any RET. -/
theorem weightsSession_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (past : ∀ {h}, Q h → PastMachine h) (frames : ∀ {h}, Q h → FramesAt h) (handlers : Pid1HandlerPremises)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x40133a) : s.regValue .rbx = 0x44e040 := by
  refine (field_of_path_steps_when (b := weightsJump) Q back
    (fun q iv => weightsJumpIncoming handlers (past q) (frames q) iv) 0 (fun _ t => t.regValue .rbx = 0x44e040)
    (by decide +kernel) (fun view v => (Receive.register_view view _).trans v) ?_ qh inv
    (k := 1) (by decide) (by decide) ⟨_,Control.activeContext active.1 active.2,pc⟩).2
  intro j _ pre t v i u es q prior sel ip _ run
  have zero : j.val = 0 := by have n := j.isLt; change j.val < 1 at n; omega
  have start : t.RIP = 0x4011c0 := ip.trans (by simp [weightsJump,zero])
  obtain ⟨_,mov,_,_,split,src,record,_,_,_,bx,_⟩ := reached_dispatcher_arguments_on (past q).1 prior sel start
  obtain ⟨_,_,selected,movPC⟩ := parentInstruction_source record
  have qm := (PastMachine.cut (past q) split).1
  have session := Receive.gate_phase_session_on qm.1 qm.2 src selected movPC
  obtain ⟨tables,regs⟩ := dispatcher_jump_frame prior.endpoint.refined.machine sel start run
  exact ⟨tables,(regs .rbx).trans (bx.trans session)⟩

theorem weightsSession_at (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (_sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x40133a) : s.regValue .rbx = 0x44e040 :=
  weightsSession_when (fun h => PastMachine h ∧ FramesAt h)
    (fun q => ⟨PastMachine.trunc q.1, FramesAt.prefix q.2⟩) (fun q => q.1) (fun q => q.2) handlers
    ⟨PastMachine.of_global rmi cover inv, frames⟩ inv active pc

end ProvableZdr.Gate.Proof.CallSetup
