import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupIndex
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackReply

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup

/-- The first dup2 reply following the measured child fork and issue. -/
def FirstDupReturn (tid : Tid) (h : List Edge) (s : KernelState) : Prop :=
  ∃ history before answers es, h = history ++ [⟨before,.reply answers,s,es⟩] ∧ FirstDupIssue tid history before

private theorem FirstDupReturn.state_status {h s w tid} (span : FirstDupReturn tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    ForkMemory s tid ∧ ReadyToStepAt 0 true s ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479c8 ∧
      s.RIP.toNat = 0x400192 ∧ s.regValue .rbx = 0x44e040 ∧ ForkStatusWord h s tid ∧ ChildSignalClear s tid ∧ ∃ p n, Holds rules tid p (.setup n) s ∧ DupReturned s tid 0 n := by
  obtain ⟨history,b,a,es,rfl,issued⟩ := span
  let e : Edge := ⟨b,.reply a,s,es⟩
  obtain ⟨v,old⟩ := inv.prefix history.length e (by simp [e])
  have before : Invariant installed history b v := by simpa [e] using old
  have archived : ForkSources history :=
    fun {front f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])
  obtain ⟨mi,_,_,track,_⟩ := prior (pre := history) (e := e) (tail := []) rfl
  obtain ⟨pending,word⟩ := issued.status other before archived
  obtain ⟨call,lookup,nr,_⟩ := pending.2.2
  have gate : childExecutable b tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at allowed
    exact (by decide : 33 ∉ Llama2c.allowedNumbers) allowed
  obtain ⟨front,f,tail,p,ph,cut,birth,_,walk⟩ := incarnation track before.endpoint.refined.lifetime.domain
    other (Option.get_mem call.present)
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 33) nr (by decide) (by decide) gate
  have zero : j = 0 := Fin.ext (issued.stage other before archived cut walk)
  subst j
  obtain ⟨v,previous⟩ := before.prefix front.length f (by simp [cut])
  have atBirth : Invariant installed front f.before v := by simpa [cut] using previous
  have bound := birth.statusFd_bounds atBirth (archived cut).1 (last_segment (cut ▸ before.reached)).1
  obtain ⟨n,held,_,result,memory,ready,setup,stack,pc,quiet,base,reads⟩ :=
    pending.reply mi walk.last bound.1 (last_segment inv.reached).1
  exact ⟨memory,ready,setup,stack,pc,base,word.step reads,quiet,p,n,held,result⟩

theorem FirstDupReturn.state {h s w tid} (span : FirstDupReturn tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    ForkMemory s tid ∧ ReadyToStepAt 0 true s ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479c8 ∧
      s.RIP.toNat = 0x400192 ∧ ∃ p n, Holds rules tid p (.setup n) s ∧ DupReturned s tid 0 n := by
  obtain ⟨mem,ready,setup,sp,pc,_,_,_,out⟩ := span.state_status other inv prior
  exact ⟨mem,ready,setup,sp,pc,out⟩

/-- The first instruction after either dup2 return is RET. Its operand comes
from the original CALL and is still readable in this child's address space. -/
theorem FirstDupReturn.ordinary {h s w tid} (span : FirstDupReturn tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (i : StepInputs) :
    VM.CodeInSpace Img.image s.external ref.task.space ∧ ReadyToStepAt i.tsc i.pageFaultPresent s ∧ ordinaryArm s := by
  obtain ⟨image,ready,_,_,pc,_⟩ := span.state other inv prior
  refine ⟨(image ref.task (TaskAt.lookup ref.toTaskAt)).1,ReadyToStepAt.of_inputs ready,?_⟩
  have atRow : ∃ row ∈ armRows, row.1 = 0x400192 := by decide +kernel
  refine ⟨pc ▸ atRow,pc ▸ (by decide),pc ▸ (by decide),?_⟩
  intro k
  rw [pc]
  cases k <;> exact ⟨by decide, nofun⟩

/-- The first dup2 RET loads 0x40446c from the slot written by the input
descriptor CALL. Failure and success both return to this same TEST. -/
private theorem FirstDupReturn.ret_state {h s w tid i u es} (span : FirstDupReturn tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) :
    ForkMemory u tid ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ VM.SyscallSetup u ∧
      stackPtr u = 0x4479d0 ∧ u.RIP = 0x40446c ∧ u.regValue .rbx = 0x44e040 ∧
      ForkStatusWord (h ++ [⟨s,.run i,u,es⟩]) u tid ∧ ChildSignalClear u tid ∧
      ∃ p n, Holds rules tid p (.setup n) u ∧ ((u.regValue .rax).msb = true ∧ n = 0 ∨ u.regValue .rax = 0 ∧ n.val = 1) := by
  obtain ⟨mem,rdy,setup,sp,ip,base,word,quiet,p,n,held,out⟩ := span.state_status other inv prior
  have image := (mem ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have pc : s.RIP = 0x400192 := BitVec.toNat_inj.mp ip
  have text : ∀ x ∈ X86.UserProcess.codeRange 0x400192 [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x192 1
    all_goals decide +kernel
  obtain ⟨read,value⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) (0x40446c : BitVec 64)
    (by decide) ref.selected out.returnWord
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs rdy
  obtain ⟨v,run,rip,same,next,stack,keep⟩ := gate_ret_frame ref i (user_execution_lookup ref)
    ready pc (fun x hx => code x (text x hx)) (by decide) read value (by decide)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  obtain ⟨k,small,a,row,_,_,_,post⟩ := dup_wrapper_ret held ref (user_execution_lookup ref) image i ready pc
  have equal := (Step.Result.next.inj (run.symm.trans row)).1
  have rax : u.regValue .rax = s.regValue .rax := keep 0 (by decide)
  exact ⟨by simpa only [ForkMemory,same] using mem,next,
    (setup_ret ref code ready setup run pc text read value (by decide)).1,
    by rw [stack,sp]; decide,rip,(keep 3 (by decide)).trans base,word.step (StatusReads.same same),quiet.of_tasks (congrArg KernelData.tasks same),p,n,equal ▸ post,by rw [rax]; exact out.result⟩

theorem FirstDupReturn.ret_status {h s w tid i u es} (span : FirstDupReturn tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) :
    ForkMemory u tid ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ VM.SyscallSetup u ∧
      stackPtr u = 0x4479d0 ∧ u.RIP = 0x40446c ∧ u.regValue .rbx = 0x44e040 ∧
      ForkStatusWord (h ++ [⟨s,.run i,u,es⟩]) u tid ∧
      ∃ p n, Holds rules tid p (.setup n) u ∧ ((u.regValue .rax).msb = true ∧ n = 0 ∨ u.regValue .rax = 0 ∧ n.val = 1) := by
  obtain ⟨mem,ready,setup,sp,pc,base,word,_,out⟩ := span.ret_state other inv prior ref step
  exact ⟨mem,ready,setup,sp,pc,base,word,out⟩

theorem FirstDupReturn.clear_after_ret {h s w tid i u es} (span : FirstDupReturn tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : ChildSignalClear u tid :=
  (span.ret_state other inv prior ref step).2.2.2.2.2.2.2.1

end ProvableZdr.Gate.Proof.Extra.ChildTrack
