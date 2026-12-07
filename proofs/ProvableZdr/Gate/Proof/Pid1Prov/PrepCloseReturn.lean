import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census.Prov CryptoBridge Launch

/-- The input close whose reply completed in this request, with the three pipes
and the preparation-error flag carried from that exact pending call. -/
def CloseOrigin (h : List Edge) (frame : CallFrame) : Prop :=
  ∃ pre e tail answers keys i q q' input fd, h = pre ++ e :: tail ∧
    (callStack pre).head? = some frame ∧ e.decision = .reply answers ∧ e.after.RIP = 0x400234 ∧ PendingPipeClose input fd e.before ∧
    (monAt installed pre).session.phase = .starting keys i ∧ (monAt installed pre).attempts[i]? = some q ∧
    q.pipes.size = 3 ∧ q.pipes[0]? = some input ∧
    (monAt installed h).session.phase = .starting keys i ∧ (monAt installed h).attempts[i]? = some q' ∧
    q'.pipes = q.pipes ∧ q'.setupFailed = q.setupFailed ∧ q'.inputClosed = true ∧
    ∀ x ∈ tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests

theorem CloseOrigin.silent {h e s w f} (old : CloseOrigin h f) (inv : Invariant installed (h ++ [e]) s w)
    (nc : e.call = none) (ns : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    CloseOrigin (h ++ [e]) f := by
  obtain ⟨pre,r,tail,a,k,i,q,q',input,fd,cut,head,reply,rip,pend,phase,atQ,size,first,last,atLast,pipes,flag,close,quiet⟩ := old
  have mon := monAt_snoc_silent nc (nsm_silent ns) inv.endpoint.monitor
  refine ⟨pre,r,tail ++ [e],a,k,i,q,q',input,fd,by simp [cut],head,reply,rip,pend,phase,atQ,size,first,
    mon ▸ last,mon ▸ atLast,pipes,flag,close,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with earlier | head
  · exact quiet x earlier
  · exact List.mem_singleton.mp head ▸ ⟨nc,ns⟩

inductive CloseFrameStage (h : List Edge) (s : KernelState) : Prop where
  | before (fd : Nat) (solo : Solo pid1 s) (state : ClosePreState fd s)
  | pending (input : PipeId) (fd : Nat) (pipes : PipesState h 3 input) (call : PendingPipeClose input fd s)
  | returned (solo : Solo pid1 s) (ret : s.RIP = 0x400234) (sp : s.regValue .rsp = 0x4479c8)
      (slot : SlotWord s 0x40340e)

theorem closeFrameStage_of_table {h s f} (prep : PrepInv h s) (head : (callStack h).head? = some f)
    (cont : f.continuation = 0x40340e) : CloseFrameStage h s := by
  have live : ¬ NoPrepFrames h := fun nf => nf f (List.mem_of_head? head) (cont ▸ (by decide))
  have same {ret} (fr : HasPrepFrame h ret) : ret = 0x40340e := by
    obtain ⟨g,_,stack,ip,_⟩ := fr
    rw [stack,List.head?_cons,Option.some.injEq] at head
    exact ip.symm.trans (head ▸ cont)
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ => exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact (live nf).elim
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ =>
        have eq := same fr; contradiction
      | inPipe2Pre w _ fr _ _ _ | inPipe2Ret w _ fr _ _ _ _ _ _ | inPipe2Pending w fr _ _ =>
        have eq := same fr; cases w <;> contradiction
    | format st => cases st with | f1 st | f2 st => exact (live st.nf).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (live st.nf).elim
    | inWritePre _ fr _ | inWritePending fr _ | inWriteRet _ _ fr _ _ _ _ _ _ _ => have eq := same fr; contradiction
    | inClosePre solo _ ex =>
      obtain ⟨_,fd,_,_,_,state,_⟩ := ex
      exact .before fd solo state
    | inClosePending _ ex =>
      obtain ⟨input,fd,pipes,pend⟩ := ex
      exact .pending input fd pipes pend
    | inCloseRet solo _ ret rsp slot _ => exact .returned solo ret rsp slot

/-- At the close wrapper RET for this request the monitor records all three
pipes and a closed input, including when passive decisions followed the reply. -/
theorem closedInput_at_ret_of_table {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (top : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (on : Control.selected s) (atRet : s.RIP = 0x400234) : CloseOrigin h f := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := h) (x := e) (tail := []) rfl
    have earlier : SourceFacts h s := ⟨mi,extra,fun {p x tail} cut =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [cut,e])⟩
    have chain : PreparationHistory h := fun {p x tail} cut => stages (pre := p) (tail := tail ++ [e]) (by simp [e,cut])
    have idle : parentInstruction e = none := by
      cases log : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨j,decision,selected,_⟩ := parentInstruction_source log
        change d = .run j at decision
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior extra selected (decision ▸ step) on (by rw [atRet]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) := nonrun_solo_silent_prep mi solo (d := d) (by
      intro j eq
      have sel := selected_of_solo_prep solo
      simp [e,parentInstruction,eq,sel.1,sel.2] at idle) step
    cases closeFrameStage_of_table (stages (pre := h) (e := e) (tail := []) rfl) head cont with
    | before fd solo st =>
      have pc := (congrArg (·.RIP) (silent solo).1.view.cpu).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
      rw [pc] at mem
      exact ((by decide : (0x400234 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      obtain ⟨view,nc,_⟩ := silent solo
      exact (ih prior earlier chain head (selected_of_solo_prep solo) pc).silent inv nc view.nsm
    | pending input fd pipes pend =>
      obtain ⟨call,_,_,_,_⟩ := pend.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ a, d = .reply a
      · obtain ⟨a,rfl⟩ := reply
        obtain ⟨keys,i,q,ph,atQ,_,_,full⟩ := pipes
        obtain ⟨size,first⟩ := full rfl
        obtain ⟨_,rip,_,_,_,_,_,after_,q',atLast,ident,flag,closed⟩ :=
          pipe_close_reply_step prior mi inv ph atQ first pend step
        exact ⟨h,_,[],a,keys,i,q,q',input,fd,rfl,head,rfl,rip,pend,ph,atQ,size,first,after_,atLast,ident,flag,closed,by simp⟩
      · obtain ⟨view,_,_⟩ := pending_nonreply_silent_prep mi call.selected found phase pend.zombies (fun a eq => reply ⟨a,eq⟩) step
        have user := on.2
        have found' : u.external.task? pid1 = some call.task := by simpa only [KernelData.task?,view.view.tasks] using found
        simp [found',phase,Task.Phase.isUser] at user

end ProvableZdr.Gate.Proof.Pid1Prov
