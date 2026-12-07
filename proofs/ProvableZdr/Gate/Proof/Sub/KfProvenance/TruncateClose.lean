import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TruncateCloseBound
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InodeActivation
import ProvableZdr.Gate.Contracts.Cleanup.OpenDispatch
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue

/-! # The actual open preceding the truncate-return close -/

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files CallSetup Census Census.Prov Sub.Kept
open Sub.Pid1OpenSites Sub.Pid1FdSources

set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

/-- The truncate wrapper returns the result of its own measured open. -/
theorem truncate_return_open {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4003e8) :
    ∃ pre st a u es tail c, h = pre ++ ⟨st,.reply a,u,es⟩ :: tail ∧
      (Edge.mk st (.reply a) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
      c.args.arg1 = 0x4070ef ∧ c.args.arg2 = 0x80201 ∧ c.args.arg3 = 0 ∧
      c.result = some (s.regValue .rax).toInt := by
  obtain ⟨g,e,tail,t,entry,v,cut,_,was,carries,cap,set,idle⟩ :=
    setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  obtain ⟨row,back⟩ := complete_row old.machine was carries v
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003e6 := by
    have add : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by rw [← back, ← cap]; rfl
    rw [pc] at add
    change _ + 2 = 0x4003e8 at add
    omega
  rw [ip] at row
  have num := row_number row (m := 2) (by decide +kernel)
  have member : (Engine.syscallNumber entry.context).toNat ∈ [2,3,41,293] := by rw [num]; decide
  have step := step_at inv cut
  obtain ⟨tag,reply⟩ := fdReply_of_complete old.machine (fdCallsAt prior old) step was carries member set
  obtain ⟨a,dec,ref,pend⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.reply_at) reply
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
  cases Option.some.inj (found.symm.trans was)
  have same : ref.entry = entry := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩ <;> rw [phase] at ph
    · exact Task.Phase.syscall.inj ph
    · cases ph
    · cases ph
  subst entry
  have facts := Pid1Prov.savedTable_of_parent prior old.extra.transfers old.prefixMachine
    ⟨ref.task,found,.inl phase⟩ (by rw [ip]; decide +kernel)
  obtain ⟨_,fl⟩ := openArgs_at (p := 0x4070ef) (f := 0x80201) facts ip (by decide +kernel)
  obtain ⟨k,hit,vals,_⟩ := cases_of_table facts
  rw [ip] at hit
  have registers : ∀ k ∈ casesAt 0x4003e6, exactValue .rdi 0x4070ef ∈ k.values ∧
      exactValue .rdx 0 ∈ k.values := by decide +kernel
  obtain ⟨path,mode⟩ := registers _ hit
  have ptr := exactValue_iff.mp (vals _ path)
  have md := exactValue_iff.mp (vals _ mode)
  obtain ⟨b,d,u,events⟩ := e
  dsimp only at dec
  subst d
  have cur : b.external.current = some pid1 := ref.selected
  change b.external.pendingSyscall? pid1 = some ref at pend
  obtain ⟨c,seen,pid,nr,args⟩ : ∃ c, (Edge.mk b (.reply a) u events).call = some c ∧
      c.tid = pid1 ∧ c.nr = 2 ∧ c.args = Engine.syscallArguments ref.entry.context := by
    simp [Edge.call,cur,pend,num]
  obtain ⟨_,_,_,_,value⟩ := Contracts.Attempt.call_reply rfl seen
  rw [pid,Sub.MTruncate.scrub_callValue set] at value
  exact ⟨g,b,a,u,events,tail,c,cut,seen,pid,nr,args ▸ BitVec.eq_of_toNat_eq ptr,
    args ▸ BitVec.eq_of_toNat_eq fl,args ▸ BitVec.eq_of_toNat_eq md,value⟩

private theorem negative_before_activation {h s w u es a c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply a) = .next u es)
    (seen : (Edge.mk s (.reply a) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (ptr : c.args.arg1 = 0x4070ef) (fl : c.args.arg2 = 0x80201) (md : c.args.arg3 = 0)
    (early : ¬ Activated h) : ∃ err : Errno, c.result = some err.result.toInt := by
  have req : (Open.Arguments.decode c.args).toRequest = Cleanup.truncateRequest := by
    simp only [Open.Arguments.decode,ptr,fl,md]; rfl
  obtain ⟨res,v,last,dispatch,out,body⟩ := Cleanup.truncate_dispatch_first_attempt inv step seen pid nr req
  have ret := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  obtain ⟨r,ran,done_⟩ := ret
  rw [nr] at ran
  cases Except.ok.inj (ran.symm.trans dispatch)
  have current : s.external.current = some pid1 := (Files.actor_of_call seen).trans (congrArg some pid)
  obtain ⟨rs,ch,⟨mid,rsAt⟩,_,result⟩ := Files.open_run_effect body
  obtain ⟨_,t,active,_,_,space,_,_⟩ := Files.open_resources_of_ok rsAt
  have found : s.external.task? pid1 = some t := by simpa [KernelData.currentTask?,current] using active
  have sid := inv.endpoint.refined.machine.images.taskSpace t found
  have vm : s.external.space? ⟨0⟩ = some rs.space := by
    simpa [KernelData.currentSpace?,active,sid] using space
  have hist : h ≠ [] := by
    cases inv.reached with
    | boot ok loaded =>
      obtain ⟨cur,missing,_⟩ := (privconst% ProvableZdr.Gate.Proof.Files.Caller ProvableZdr.Gate.Proof.Files.boot_user) loaded
      have none_ := Option.isNone_iff_eq_none.mp missing
      simp [Edge.call,cur,none_] at seen
    | snoc => simp
  obtain ⟨ph,rax,_,_⟩ := Cleanup.completed_reply_value out (fun _ found =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,(Files.open_dispatch_tables dispatch).1] using found)) done_
  have value := Cleanup.observed_completed_result seen (pid ▸ ph) rax
  cases ch with
  | created _ _ _ _ _ _ lookup _ _ => exact (Cleanup.truncate_not_creatable lookup).elim
  | openedExisting fd path copied file m lookup checked opened after opening =>
    have metadata := (Cleanup.truncate_lookup_model inv hist vm copied lookup).2.1
    exact (early (ModelOpen.activated_of_inode inv src (Option.isSome_of_eq_some metadata))).elim
  | failed err why =>
    refine ⟨err,?_⟩
    rw [value,result]
    rfl

private theorem at_register_anchor {r : Row} {p : Nat} (closed : r.closed = true)
    (anchor : r.anchors = [Span.at p]) (plain : r.byHand = [] ∧ r.bytes = [] ∧ r.dead = [] ∧ r.returns = [])
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (site : ∃ q ∈ r.live, onSpan h ctx q) :
    ∃ pre e rest v i, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP.toNat = p ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      ∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg := by
  obtain ⟨pre,e,v,rest,i,cut,prior,ran,sel,anch,regs,_⟩ := Row.holds_of_regs r closed
    (by simp [plain.1]) plain.2.1 (by simp [plain.2.2.1]) inv (Pid1FdSources.parts_of_src src)
    (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ here site
  rcases anch with ⟨_,q,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · rw [anchor,List.mem_singleton] at mem
    obtain rfl := mem
    exact ⟨pre,e,rest,v,i,cut,prior,sel,Nat.le_antisymm hi lo,ran ▸ step_at inv cut,regs⟩
  · rw [plain.2.2.2] at bad
    cases bad

/-- The exact open and return value used as the argument of the close at 0x4008d6. -/
theorem truncate_close_open {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232) (chain : [0x4008d6] <+: callSites h) :
    ∃ pre st a u es tail c, h = pre ++ ⟨st,.reply a,u,es⟩ :: tail ∧
      (Edge.mk st (.reply a) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
      c.args.arg1 = 0x4070ef ∧ c.args.arg2 = 0x80201 ∧ c.args.arg3 = 0 ∧
      c.result = some (ctx.get .rdi).toInt := by
  obtain ⟨pre,e,rest,_,_,cut,prior,on,move,step,regs⟩ := at_register_anchor
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TruncateCloseBound
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.move_closed) rfl ⟨rfl,rfl,rfl,rfl⟩ inv src here
      ⟨⟨0x400220,0x400232,[0x4008d6]⟩,by decide,by change 0x400220 ≤ ctx.RIP.toNat; omega,Nat.le_of_eq pc,chain⟩
  have hand : e.after.regValue .rdi = e.before.regValue .rax :=
    (F4005f0.row4008d3.step prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq move) step).1.writes
  obtain ⟨g,x,tail,_,_,sp,prev,sel,ret,run,rax⟩ := at_register_anchor
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TruncateCloseBound
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.return_closed) rfl ⟨rfl,rfl,rfl,rfl⟩ prior (src_at src cut) (here_capture on)
      ⟨⟨0x4008ce,0x4008d3,[]⟩,by decide,by change 0x4008ce ≤ e.before.RIP.toNat; omega,
        Nat.le_of_eq move,List.nil_prefix⟩
  have same : e.before.regValue .rax = x.after.regValue .rax := rax .rax (by decide)
  obtain ⟨g0,t,a,u,es,tail0,c,sc,seen,pid,nr,ptr,flags,md,value⟩ :=
    truncate_return_open prev (src_at (src_at src cut) sp) sel (BitVec.eq_of_toNat_eq ret)
  refine ⟨g0,t,a,u,es,tail0 ++ x :: (tail ++ e :: rest),c,by simp [cut,sp,sc],seen,pid,nr,ptr,flags,md,?_⟩
  rw [regs .rdi (by decide),hand,same,reg_kept (pc := 0x4003e8) (reg := .rax) (by decide +kernel) prev sel ret run]
  exact value

/-- Before activation, the truncate open has no inode to open. Its errno cannot name socket fd 1. -/
theorem truncate_close_ne_one {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232) (chain : [0x4008d6] <+: callSites h)
    (early : ¬ Activated h) : ((ctx.get .rdi).setWidth 32).toNat ≠ 1 := by
  obtain ⟨pre,t,a,u,es,tail,c,cut,seen,pid,nr,ptr,flags,md,value⟩ :=
    truncate_close_open inv src here pc chain
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨err,out⟩ := negative_before_activation prior (src_at src cut) (step_at inv cut)
    seen pid nr ptr flags md (fun ⟨x,mem,act⟩ => early ⟨x,cut ▸ List.mem_append_left _ mem,act⟩)
  have eq := BitVec.eq_of_toInt_eq (Option.some.inj (value.symm.trans out))
  rw [eq]
  intro one
  have sign := ForkHistory.errno_result_low32_msb err
  have small : err.result.setWidth 32 = 1 := BitVec.eq_of_toNat_eq one
  rw [small] at sign
  contradiction

end ProvableZdr.Gate.Proof.Sub.KfProvenance
