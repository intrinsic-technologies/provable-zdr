import ProvableZdr.Gate.Contracts.CallSetup.GetrandomContinuation
import ProvableZdr.Gate.Contracts.CallSetup.KernelArrival
import ProvableZdr.Gate.Contracts.Receive.AttestDrawReturn
import ProvableZdr.Gate.Contracts.Receive.AttestDrawLifetime
import ProvableZdr.Gate.Contracts.Receive.AttestDrawResume

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup CryptoBridge

/-- Isolate the remaining transition classification at the caller's
continuation. It refers only to the actual arriving edge and its RET frame. -/
def AttestReturnOrigin : Prop :=
  ∀ {h w} {e : Edge}, Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events → parentAt e.after 0x401458 →
    (parentInstruction e = some e.before.RIP ∨
      (Control.scrubContext e.before = none ∧ installsContext e.decision)) →
    parentInstruction e = some 0x400157 ∧
      ∃ f older, callStack h = f :: older ∧ SlotSaved e.before f ∧ stackPtr e.before = f.slot

/-- The task still pending at the first reply is the task installed by the
matched SYSCALL. Its saved RIP identifies the exact getrandom RET. -/
theorem attest_matched_draw_entry {h issue delay r w task entry}
    (inv : Invariant installed (h ++ issue :: delay) r w) (atIssue : parentInstruction issue = some getrandomPrelude.issue)
    (first : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a)
    (found : r.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (nr : Engine.syscallNumber entry.context = 318) (ret : entry.returnPoint.rip = 0x400157) :
    InstallsDrawEntry issue := by
  obtain ⟨_,arch⟩ := inv.prefix h.length issue (by simp)
  obtain ⟨step,path⟩ := last_segment (e := issue) inv.reached
  obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source atIssue
  obtain ⟨t,k,cur,lookup,pending,_,_,_,_,_⟩ := syscall_issues_context arch.endpoint.refined.machine
    sel (ip ▸ getrandomPrelude.measured) (choice ▸ step)
  obtain ⟨_,atReply,_⟩ := pending_before_reply path cur lookup pending first
  have equalTask := Option.some.inj (atReply.symm.trans found)
  have old : task.phase = .syscall k := equalTask ▸ pending
  have sameEntry := Task.Phase.syscall.inj (old.symm.trans phase)
  refine ⟨k,by rw [sameEntry]; exact nr,by rw [sameEntry]; exact ret,?_,t,lookup,pending⟩
  rintro ⟨other,early,old⟩
  have user := sel.2
  simp [early,old,Task.Phase.isUser] at user

/-- Starting at the comparison, recover the actual original issue, first
getrandom reply, and intervening idle decisions from the matched RET. -/
theorem attest_getrandom_from_origin (originAt : AttestReturnOrigin) : GetrandomContinuation := by
  intro h s w inv select pc
  have cmp : s.RIP = 0x401458 := pc
  obtain ⟨before,ret,idle,v,split,prior,step,landed,quiet,source⟩ := last_parent_or_kernel inv select
    (by rw [cmp]; decide) (by rw [cmp]; decide)
  rw [cmp] at landed
  obtain ⟨atRet,f,older,head,saved,top⟩ := originAt prior step landed source
  obtain ⟨i,choice,active,ip⟩ := parentInstruction_source atRet
  obtain ⟨pre,cs,ci,cu,body,issue,delay,reply,rest,answers,t,k,middle,caller,ordinary,unique,
    atIssue,wait,decision,_,found,ph,number,retPC,suffix⟩ :=
    getrandom_matched_continuation prior active ip (choice ▸ step) landed head saved top
  change Engine.syscallNumber k.context = 318 at number
  let preIssue := pre ++ (⟨cs,.run ci,cu,[]⟩ : Edge) :: body
  let preReply := preIssue ++ issue :: delay
  have hist : h = preReply ++ reply :: (rest ++ ret :: idle) := by simp [split,middle,preReply,preIssue,List.append_assoc]
  obtain ⟨v',snap⟩ := inv.prefix preReply.length reply (by simp [hist])
  have start : Invariant installed preReply reply.before v' := by simpa [hist] using snap
  have early := attest_matched_draw_entry start atIssue wait found ph number retPC
  obtain ⟨v₀,arch⟩ := start.prefix preIssue.length issue (by simp [preReply])
  have beforeIssue : Invariant installed preIssue issue.before v₀ := by simpa [preReply] using arch
  obtain ⟨j,ran,live,ipc⟩ := parentInstruction_source atIssue
  have origin := attest_draw_issue_from_call beforeIssue caller ordinary unique atIssue
  obtain ⟨issued,path⟩ := last_segment (e := issue) start.reached
  obtain ⟨_,_,_,_,who,lookup,phAt⟩ := early
  obtain ⟨target,cur,found',pending,_⟩ := origin.pending beforeIssue issued ⟨who,lookup,.inl phAt⟩
  have clear : outstandingChild preReply = none := by
    unfold preReply outstandingChild
    rw [List.foldl_append,List.foldl_cons,attest_pending_child path cur found' pending wait]
    have silent : issue.call = none := by cases issue; simp_all [Edge.call]
    change childAfter (outstandingChild preIssue) issue = none
    rw [show outstandingChild preIssue = none from attest_draw_issue_child_free origin]
    simp [childAfter,silent]
  obtain ⟨_,atReply⟩ := attest_after_edge (e := reply) (hist ▸ inv)
  obtain ⟨p,pending',_,same⟩ := pendingSyscall?_of (pending_before_reply path cur found' pending wait).1 found ph
  have replyStep := (last_segment (e := reply) (hist ▸ inv.reached)).1
  obtain ⟨user,back,_⟩ := attest_draw_resume start p pending' (same ▸ number) (decision ▸ replyStep)
  have quietChild : outstandingChild (preReply ++ [reply]) = none := by
    rw [outstandingChild_snoc,clear]
    cases reply with
    | mk s d u es =>
      change d = .reply answers at decision
      subst d
      have current : s.external.current = some pid1 := p.selected
      change s.external.pendingSyscall? pid1 = some p at pending'
      simp [childAfter,Edge.call,current,pending',same,number]
  have domain : ProcessDomain reply.after.external none := quietChild ▸ atReply.endpoint.refined.lifetime.domain
  obtain ⟨t',atUser,st⟩ := (Option.any_eq_true _ _).mp user.2
  have solo : Solo pid1 reply.after := ⟨user.1,⟨t',atUser,by cases q : t'.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask,domain.noExternalZombie atReply.endpoint.pid1Process⟩
  have after := suffix solo (back.trans ((congrArg (fun a : SyscallEntry => a.returnPoint.rip) same).trans retPC))
  cases issue with
  | mk z d z' es =>
    change d = .run j at ran
    subst d
    cases reply with
    | mk a d u out =>
      change d = .reply answers at decision
      subst d
      exact ⟨pre,cs,ci,cu,body,z,j,z',es,delay,a,answers,u,out,rest,ret,idle,
        by rw [split,middle],caller,ordinary,unique,live,ipc,wait,after,atRet,fun e mem => (quiet e mem).1⟩

/-- The matched return supplies all wrapper evidence for the successful draw. -/
theorem attest_draw_from_matched_ret (coverage : GateTransferCoverage)
    (origin : AttestReturnOrigin) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401462) (slot : s.regValue .rbp = 0x4479f0) :
    ∃ pre draw mid c seed, h = pre ++ draw :: mid ∧ draw.call = some c ∧ c.tid = pid1 ∧
      c.nr = 318 ∧ c.args.arg1.toNat = 0x4479f0 ∧ seed.size = 32 ∧
      returnedBytes draw c c.args.arg1 = some seed ∧
      ∀ e ∈ mid, ∀ j < 32, Control.gateByte e.after (0x4479f0+j) = Control.gateByte e.before (0x4479f0+j) :=
  attest_draw_at_matched_slot coverage (attest_getrandom_from_origin origin)
    inv sel pc slot

end ProvableZdr.Gate.Proof.Receive
