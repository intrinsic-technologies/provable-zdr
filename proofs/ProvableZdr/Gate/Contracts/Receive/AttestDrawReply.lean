import ProvableZdr.Gate.Contracts.Receive.AttestDrawCallPrefix
import ProvableZdr.Gate.Contracts.Receive.AttestDrawEntry
import ProvableZdr.Gate.Contracts.Receive.AttestDrawLifetime
import ProvableZdr.Gate.Contracts.Receive.AttestDrawIssueArgument
import ProvableZdr.Gate.Contracts.Receive.AttestDrawWindow
import ProvableZdr.Gate.Contracts.Receive.AttestDrawResume
import LinuxUserProofs.Instructions.Syscall

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup CryptoBridge

/-- The first pending getrandom reply after the dispatcher's CALL records the
actual buffer argument held in RDI at the SYSCALL instruction. -/
theorem attest_getrandom_pending {h w t j v events delay r}
    (src : Invariant installed h t w) (issueStep : Engine.step P t (.run j) = .next v events)
    (origin : WrapperIssuePrefix getrandomPrelude h ⟨t,.run j,v,events⟩)
    (installedEntry : InstallsDrawEntry ⟨t,.run j,v,events⟩)
    (live : Control.selected t) (ip : t.RIP = 0x400155) (path : DispatcherPath v delay r)
    (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ c : KernelData.PendingSyscall r.external pid1, r.external.pendingSyscall? pid1 = some c ∧
      Engine.syscallNumber c.entry.context = 318 ∧
      (Engine.syscallArguments c.entry.context).arg1 = t.regValue .rdi ∧
      c.entry.context.get .rbp = t.regValue .rbp ∧
      outstandingChild (h ++ ⟨t,.run j,v,events⟩ :: delay) = none := by
  obtain ⟨entry,nr,_,_,saved,lookup,phaseAt⟩ := installedEntry
  obtain ⟨task,cur,found,phase,_⟩ := origin.pending src issueStep ⟨saved,lookup,.inl phaseAt⟩
  obtain ⟨selected,lookup',_⟩ := pending_before_reply path cur found phase wait
  obtain ⟨c,pending,_,entryEq⟩ := pendingSyscall?_of selected lookup' phase
  have clear : outstandingChild (h ++ ⟨t,.run j,v,events⟩ :: delay) = none := by
    unfold outstandingChild
    rw [List.foldl_append,List.foldl_cons,attest_pending_child path cur found phase wait]
    simpa [outstandingChild,childAfter,Edge.call] using attest_draw_issue_child_free origin
  suffices regs : (Engine.syscallArguments c.entry.context).arg1 = t.regValue .rdi ∧
      c.entry.context.get .rbp = t.regValue .rbp from ⟨c,pending,entryEq ▸ nr,regs.1,regs.2,clear⟩
  have m := src.endpoint.refined.machine
  obtain ⟨ref,_,_⟩ := m.user live
  have text : ∀ x ∈ codeRange t.RIP [0x0f,0x05], x ∈ Img.code := by
    rw [ip]
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x155 2 <;> decide +kernel
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn (m.fetch live text) (by decide) (by decide)
  have user : ref.task.phase = .user := by
    have yes := ref.user
    change ref.task.phase.isUser = true at yes
    cases ph : ref.task.phase <;> simp_all [Task.Phase.isUser]
  have ready := (m.gateAt live (by rw [ip]; decide) (by rw [ip]; decide)).ready (by rw [ip]; decide) j
  have model := Syscall.engineStep_syscall t pid1 ref.task j live.1 (TaskAt.lookup ref.toTaskAt) user
    ref.spacePresent ready (m.syscall live).lstar (m.syscall live).sce bytes low
  have actual : v = Syscall.pending t pid1 ref.task j.bits := (Step.Result.next.inj (issueStep.symm.trans model)).1
  have sameTask : task = {ref.task with phase := .syscall (Syscall.entryOf (attemptState t j.bits))} := by
    change v.external.task? pid1 = some task at found
    rw [actual] at found
    simpa [Syscall.pending,Syscall.entryOf,task?_setTask] using found.symm
  have entryAt : entry = Syscall.entryOf (attemptState t j.bits) := by
    rw [sameTask] at phase
    exact (Task.Phase.syscall.inj phase).symm
  rw [entryEq,entryAt]
  constructor <;>
    change (Syscall.afterSyscall (attemptState t j.bits)).GPR[_] = t.GPR[_] <;>
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)] <;> rfl

/-- Invert a continuation at the return-count check to the actual PID 1
getrandom reply, its argument register, and the first wrapper RET. -/
theorem attest_draw_reply_from_call (coverage : GateTransferCoverage)
    (joined : GetrandomContinuation) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401458) :
    ∃ pre draw suffix c, h = pre ++ draw :: suffix ∧ draw.call = some c ∧ c.tid = pid1 ∧ c.nr = 318 ∧
      c.args.arg1 = s.regValue .rbp ∧ c.result = some (s.regValue .rax).toInt ∧
      ∀ e ∈ suffix, ∀ a, Control.gateByte e.after a = Control.gateByte e.before a := by

  obtain ⟨pre,cs,ci,cu,body,t,j,v,es,delay,r,answers,z,log,rest,ret,idle,split,caller,ordinary,first,live,ip,wait,after,rip,endIdle⟩ :=
    joined inv active pc
  let before := pre ++ (⟨cs,.run ci,cu,[]⟩ : Edge) :: body
  let issue : Edge := ⟨t,.run j,v,es⟩
  let draw : Edge := ⟨r,.reply answers,z,log⟩
  let prior := before ++ issue :: delay
  have cut : h = (prior ++ draw :: rest) ++ ret :: idle := split
  obtain ⟨w',archive⟩ := inv.prefix prior.length draw (by simp [cut,List.append_assoc])
  have start : Invariant installed prior r w' := by simpa [cut,List.append_assoc] using archive
  obtain ⟨wi,ai⟩ := start.prefix before.length issue (by simp [prior])
  have src : Invariant installed before issue.before wi := by simpa [prior] using ai
  obtain ⟨step,path⟩ := last_segment (e := issue) start.reached
  have record : parentInstruction issue = some getrandomPrelude.issue := by
    simp [issue,parentInstruction,live.1,live.2,ip]
  have origin := attest_draw_issue_from_call src caller ordinary first record
  have installedEntry := attest_issue_installs_draw src origin step
  obtain ⟨p,pending,nr,arg,savedBP,clear⟩ := attest_getrandom_pending src step origin installedEntry live ip path wait
  obtain ⟨vx,postDraw⟩ := attest_after_edge (pre := prior) (e := draw) (tail := rest ++ ret :: idle)
    (show Invariant installed (prior ++ draw :: (rest ++ ret :: idle)) s w by simpa [cut,List.append_assoc] using inv)
  have executed := (last_segment (pre := prior) (e := draw) (post := rest ++ ret :: idle)
    (show Reached installed (prior ++ draw :: (rest ++ ret :: idle)) s by simpa [cut,List.append_assoc] using inv.reached)).1
  obtain ⟨selected,_,returnBP⟩ := attest_draw_resume start p pending nr executed
  obtain ⟨result,called⟩ : ∃ x, draw.call = some
      ⟨pid1,(Engine.syscallNumber p.entry.context).toNat,Engine.syscallArguments p.entry.context,x⟩ := by
    simp [draw,Edge.call,p.selected,pending]
  have noChild : outstandingChild (prior ++ [draw]) = none := by
    rw [outstandingChild_snoc,clear]
    simp [childAfter,called,nr]
  have domain : ProcessDomain z.external none := noChild ▸ postDraw.endpoint.refined.lifetime.domain
  obtain ⟨task,found,user⟩ := (Option.any_eq_true _ _).mp selected.2
  have solo : Solo pid1 z := ⟨selected.1,⟨task,found,by cases st : task.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask,domain.noExternalZombie postDraw.endpoint.pid1Process⟩
  obtain ⟨ax,bp,framed⟩ := attest_draw_ret_window (cut ▸ inv) (draw := draw) solo
    after rip endIdle
  have value := attest_draw_reply_value (answers := answers) (es := log) p pending solo
  have sameBP := attest_draw_issue_argument src origin coverage
  have ptr : (Engine.syscallArguments p.entry.context).arg1 = s.regValue .rbp := by
    exact arg.trans (sameBP.trans (savedBP.symm.trans (returnBP.symm.trans bp.symm)))
  exact ⟨prior,draw,rest ++ ret :: idle,_,by simp [cut,List.append_assoc],value,rfl,by rw [nr]; rfl,
    ptr,by rw [ax],framed⟩

end ProvableZdr.Gate.Proof.Receive
