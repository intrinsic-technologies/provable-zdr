import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkStatusPipe
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsWindow

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Pid1Prov
open Pid1FdSources Pid1FdSources.PipeSlots Pid1OpenSites Sub.Kept

theorem ledger_from_row {r : Row} {h s w g e rest i ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = g ++ e :: rest)
    (ran : e.decision = .run i)
    (stays : ∀ pre x post, rest = pre ++ x :: post → ∀ c, Here x.before c →
      ReleasePC.reached c.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (g ++ e :: pre) c p)
    (here : Here s ctx) (live : ∃ p ∈ r.live, onSpan h ctx p) (safe : fdSafe (r.live ++ r.anchors) = true) :
    pid1FdLedger h = pid1FdLedger g := by
  have stay {pre post : List Edge} {x : Edge} (sp : rest = pre ++ x :: post) :
      StaysOn (r.live ++ r.anchors) ((g ++ [e]) ++ pre) x.before :=
    fun c hc hr => by simpa using stays pre x post sp c hc hr
  have last : StaysOn (r.live ++ r.anchors) h s := by
    intro c hc _
    obtain rfl := Here.unique hc here
    obtain ⟨p, mem, on⟩ := live
    exact ⟨p, List.mem_append_left _ mem, on⟩
  have history : h = (g ++ [e]) ++ rest := by simpa using cut
  have ledger := ledger_stays safe (g ++ [e]) h.length (Nat.le_refl _) inv
    (fun sp => (src.past sp).1.1) rest history (fun _ _ _ sp => stay sp) last ⟨_,here⟩
  rw [pid1FdLedger_snoc_other (by simp [fdReply,ran])] at ledger
  exact ledger

/-- The concrete pipe2 reply at the head of this RET's passive suffix. Both
the result register and the preparation observations are retained. -/
private theorem replyAtRet {h s w f} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (top : (callStack h).head? = some f) (cont : f.continuation = which.retPC)
    (sel : Control.selected s) (atRet : s.RIP = 0x400117) :
    ∃ pre e tail a, h = pre ++ e :: tail ∧ (callStack pre).head? = some f ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 which.fildes which.retPC e.before ∧
      s.regValue .rax = e.after.regValue .rax ∧ PrepKeeps (pre ++ [e]) h e.after s ∧
      pid1FdLedger h = pid1FdLedger (pre ++ [e]) := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,prior⟩ := inv_at inv (pre := h) (x := e) (tail := []) rfl
    have earlier := src_prefix src (pre := h) (e := e) (tail := []) rfl
    have idle : parentInstruction e = none := by
      cases rec : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨j,decision,on,_⟩ := parentInstruction_source rec
        change d = .run j at decision
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior earlier.extra on (decision ▸ step) sel (by rw [atRet]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) : SameProcessView s u := by
      have on := Launch.selected_of_solo_prep solo
      apply (Launch.nonrun_solo_silent_prep earlier.machine solo ?_ step).1.view
      intro j eq
      simp [e,parentInstruction,eq,on.1,on.2] at idle
    have member : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44] := by
      rw [cont]; cases which <;> decide
    cases pipeFrameStage_of_table (prepInv_of_source prior earlier) head member with
    | before _ _ solo st _ _ =>
      have pc := (congrArg (·.RIP) (silent solo).cpu).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
      rw [pc] at mem
      exact ((by decide : (0x400117 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      obtain ⟨pre,r,tail,a,cut,atHead,decision,pending,rax,kept,ledger⟩ :=
        ih prior earlier head (Launch.selected_of_solo_prep solo) pc
      exact ⟨pre,r,tail ++ [e],a,by simp [e,cut],atHead,decision,pending,
        (Receive.register_view (silent solo) .rax).trans rax,
        kept.trans (PrepKeeps.solo prior earlier.machine inv solo step),
        (pid1FdLedger_snoc_other (Sub.ChildReadEnds.fdReply_none_of_selected (e := e)
          (Launch.selected_of_solo_prep solo))).trans ledger⟩
    | pending other ret pending =>
      have same : which = other := by
        have eq := cont.symm.trans ret
        cases which <;> cases other <;> first | rfl | contradiction
      subst other
      obtain ⟨call,_⟩ := pending.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ a, d = .reply a
      · obtain ⟨a,rfl⟩ := reply
        exact ⟨h,_,[],a,rfl,head,rfl,pending,rfl,PrepKeeps.refl _ _,rfl⟩
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep earlier.machine call.selected found phase
          pending.zombies (fun a eq => reply ⟨a,eq⟩) step
        have user := sel.2
        have uTask : u.external.task? pid1 = some call.task := by
          simpa only [KernelData.task?,view.view.tasks] using found
        simp [uTask,phase,Task.Phase.isUser] at user


private def resultRow (which : Launch.Pipe2Which) : Row where
  anchors := [Span.at 0x400117 [pipeCaller which]]
  live := [⟨which.retPC.toNat,pipeFall which,[]⟩]
  regs := [.rax]

/-- The actual successful allocation before a fall-through from the signed result test.
Until the fall-through the exact pipe descriptions, queues and attempt are retained. -/
theorem replyAtFall {h s w} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = pipeFall which) :
    ∃ pre e tail a f, h = pre ++ e :: tail ∧ (callStack pre).head? = some f ∧
      f.continuation = which.retPC ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 which.fildes which.retPC e.before ∧ e.after.regValue .rax = 0 ∧
      PrepKeeps (pre ++ [e]) h e.after s ∧
      pid1FdLedger h = pid1FdLedger (pre ++ [e]) := by
  have live : ∃ p ∈ (resultRow which).live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨_,List.mem_singleton_self _,?_,?_,List.nil_prefix⟩
    · change which.retPC.toNat ≤ s.RIP.toNat
      rw [pc]; cases which <;> decide
    · exact Nat.le_of_eq pc
  have closed : (resultRow which).closed = true := by cases which <;> decide +kernel
  obtain ⟨g,anchor,v,rest,j,split,prior,dec,sel,pos,regs,_,stay,_⟩ :=
    (resultRow which).holds_regs_src closed (fun _ no => by cases no) rfl (fun _ no => by cases no)
      inv src _ (here_capture on) live
  rcases pos with ⟨_,p,mem,lo,hi,chain⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : anchor.before.RIP = 0x400117 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨f,head,cont⟩ := pipeHead_of_chain which prior chain
    have earlier := src_prefix src split
    have stage := stage_afterPrepSpill (prepInv_of_source prior earlier)
      (.inl ⟨f,List.mem_of_head? head,by rw [cont]; cases which <;> decide⟩)
    have keep := prepKeeps_from_anchor (r := resultRow which) inv src split sel
      ⟨_,List.mem_singleton_self _,lo,hi,chain⟩ stay (here_capture on) live stage
      (.inl (by cases which <;> decide +kernel)) (by cases which <;> decide +kernel)
    obtain ⟨pre,e,tail,a,cut,top,reply,pend,rax,retains,ledger⟩ :=
      replyAtRet which prior earlier head cont sel ip
    have raxEq : s.regValue .rax = e.after.regValue .rax :=
      ((regs .rax (List.mem_singleton_self _)).trans (reg_kept (pc := 0x400117) (reg := .rax)
        (by decide +kernel) prior sel (congrArg BitVec.toNat ip) (PhaseSrc.anchor_step inv split dec))).trans rax
    obtain ⟨_,before⟩ := inv_at prior cut
    obtain ⟨_,after,next⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) prior earlier cut
    have ran := step_at prior cut
    have nonneg := pipeFall_nonnegative which inv src on pc
    rcases e with ⟨t,d,u,es⟩
    change d = .reply a at reply
    subst d
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,outcome⟩ :=
      Launch.pipe2_reply_step before (src_at earlier cut).machine after next.machine which.fildes_cases pend ran
    have ok := outcome.resolve_left (fun bad => Bool.noConfusion ((raxEq ▸ nonneg).symm.trans bad.1))
    exact ⟨pre,_,tail ++ anchor :: rest,a,f,by simp [split,cut],top,cont,rfl,pend,ok.1,retains.trans keep,
      (ledger_from_row (r := resultRow which) inv src split dec stay (here_capture on) live
        (by cases which <;> decide +kernel)).trans ledger⟩
  · cases bad


end ProvableZdr.Gate.Proof.Sub.ChildSetup
