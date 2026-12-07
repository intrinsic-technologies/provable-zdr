import ProvableZdr.Gate.Proof.Pid1Prov.PrepReturnFrame
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseReturn
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag
import ProvableZdr.Gate.Census.Rows.F4011a0P08

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Launch

private theorem CloseOrigin.along {h endH tail f} (old : CloseOrigin h f) (cut : endH = h ++ tail)
    (valid : (monAt installed endH).valid = true)
    (quiet : ∀ x ∈ tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests) :
    CloseOrigin endH f := by
  subst endH
  obtain ⟨pre,r,body,a,k,i,q,q',input,fd,split,head,reply,rip,pend,phase,atQ,size,first,last,atLast,pipes,flag,closed,earlier⟩ := old
  obtain ⟨ss,aa,_⟩ := quietMonitor valid quiet
  refine ⟨pre,r,body ++ tail,a,k,i,q,q',input,fd,by simp [split],head,reply,rip,pend,phase,atQ,size,first,
    ss ▸ last,aa ▸ atLast,pipes,flag,closed,?_⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (earlier x) (quiet x)

private theorem quietAfter {h s w pre e tail} (inv : Invariant installed h s w) (cut : h = pre ++ e :: tail)
    (solo : Solo pid1 e.after) (call : e.call = none) (ns : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (passive : ∀ x ∈ tail, parentInstruction x = none) :
    ∀ x ∈ e :: tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests := by
  have rest := ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.ClockReplyTail ProvableZdr.Gate.Proof.Pid1Prov.quietRetPath)
    (last_segment (e := e) (cut ▸ inv.reached)).2 solo passive).2.2.2.2
  intro x mem
  exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨call,ns⟩) (rest x)

theorem closedInput_at_continuation_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (here : parentAt s 0x40340e) :
    ∃ f, f.continuation = 0x40340e ∧ CloseOrigin h f := by
  obtain ⟨pre,r,tail,v,i,f,_,cut,before,run,on,step,_,op,stack,_,cont,passive⟩ :=
    lastPrepReturn_of_table inv src (by decide) here
  have top : (callStack pre).head? = some f := by rw [stack]; rfl
  obtain ⟨_,older,chain⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs)
    inv src stages cut
  cases closeFrameStage_of_table (stages cut) top cont with
  | before fd solo state =>
    have members := List.mem_map_of_mem (f := BitVec.toNat) state.pc
    exact ((by decide +kernel : ∀ n ∈ _, Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ members op.2.2).elim
  | pending _ _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have user := on.2
    rw [show r.before.external.task? pid1 = some c.task from Option.get_mem c.present] at user
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user
  | returned solo ip rsp slot =>
    have old := closedInput_at_ret_of_table before older chain top cont on ip
    obtain ⟨next,_,_,_,ext,_,_⟩ := wrapper_ret_step before solo (by decide) ip rsp slot step
    exact ⟨f,cont,old.along cut inv.endpoint.monitor (quietAfter inv cut next
      (by unfold Edge.call; rw [run]; rfl) (congrArg (·.drivers.nsmRequests) ext) (fun x mem => (passive x mem).1))⟩

private def closeTail : InstructionPath := ⟨fun j => BitVec.ofNat 64 ([0x40340e,0x403411,0x403415].getD j 0),2⟩

private theorem closeSpan {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (here : parentAt s 0x403415) : QuietSpan 0x40340e h := by
  apply (quietSpan_of_path (b := closeTail) (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) (by decide +kernel) _ past inv (k := 2) (by decide) (by decide) here).2
  intro j pre t v i u es before on pc step
  have cases_ : closeTail.pc j.val = 0x40340e ∨ closeTail.pc j.val = 0x403411 := (by decide : ∀ n : Fin closeTail.steps, closeTail.pc n.val = 0x40340e ∨ closeTail.pc n.val = 0x403411) j
  rcases cases_ with ip | ip
  · exact kernelTables_of_effect (F4011a0P08.row40340e.step before.endpoint.refined.machine on (pc.trans ip) step).1
  · exact kernelTables_of_effect (F4011a0P08.row403411.step before.endpoint.refined.machine on (pc.trans ip) step).1

/-- The clear-flag arrival at the CONFIG read carries the monitor update for the
same close that returned to the post-close tail. No setup-success assumption is needed. -/
theorem closedInput_at_config_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (here : parentAt s 0x4036ab) (clear : (s.regValue .r13).extractLsb' 0 8 = 0) :
    ∃ f, f.continuation = 0x40340e ∧ CloseOrigin h f := by
  obtain ⟨pre,jump,idle,i,cut,run,on,ip,passive,_⟩ := closeJump_before_config_of_table inv src stages here clear
  obtain ⟨⟨_,before⟩,older,chain⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs)
    inv src stages cut
  obtain ⟨front,first,mid,split,sel,start,quiet⟩ :=
    closeSpan before older.extra.transfers ⟨_,Control.activeContext on.1 on.2,ip⟩
  obtain ⟨⟨_,prior⟩,facts,archive⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs)
    before older chain split
  obtain ⟨f,cont,old⟩ := closedInput_at_continuation_of_table prior facts archive ⟨_,Control.activeContext sel.1 sel.2,start⟩
  have ran := (last_segment (e := jump) (cut ▸ inv.reached)).1
  have tabs := ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.ConfigArrival ProvableZdr.Gate.Proof.Pid1Prov.atJump)
    before on (by rw [ip]; decide) (run ▸ ran)).1
  have solo := (dispatcher_solo before.endpoint on (by rw [ip]; decide)).of_tables tabs
  have last := quietAfter inv cut solo (by unfold Edge.call; rw [run]; rfl)
    (tabs.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl)) (fun x mem => (passive x mem).1)
  exact ⟨f,cont,(old.along split before.endpoint.monitor quiet).along cut inv.endpoint.monitor last⟩

end ProvableZdr.Gate.Proof.Pid1Prov
