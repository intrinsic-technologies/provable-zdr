import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepQuiet
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Pid1Prov
open Pid1FdSources Pid1FdSources.PipeSlots Sub.Kept

/-- Identify the caller of a live pipe wrapper from its measured CALL site. -/
theorem pipeHead_of_chain {h s w} (which : Launch.Pipe2Which) (inv : Invariant installed h s w)
    (chain : [pipeCaller which] <+: callSites h) :
    ∃ f, (callStack h).head? = some f ∧ f.continuation = which.retPC := by
  obtain ⟨more,eq⟩ := chain
  cases stack : callStack h with
  | nil => simp [callSites,stack] at eq
  | cons f tail =>
    have pc : f.edge.before.RIP.toNat = pipeCaller which := by
      simpa [callSites,stack,List.cons.injEq,Sub.Pid1Stack.callPC] using congrArg List.head? eq.symm
    have member : f ∈ callStack h := stack ▸ List.mem_cons_self
    obtain ⟨_,_,_,ret⟩ := Sub.Kept.frame_fn inv member
    change f.continuation.toNat = f.edge.before.RIP.toNat + f.length at ret
    have length := (callStack_origin member).2.choose_spec.2.2.2
    rw [pc] at length ret
    have size : gateCallLength (pipeCaller which) = some 5 := by cases which <;> decide +kernel
    have five := Option.some.inj (length.symm.trans size)
    refine ⟨f,rfl,BitVec.eq_of_toNat_eq ?_⟩
    rw [ret,five]
    cases which <;> rfl

/-- The concrete pipe2 reply at the head of this RET's passive suffix. Both
the result register and the preparation observations are retained. -/
theorem pipeReply_at_ret {h s w f} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (top : (callStack h).head? = some f) (cont : f.continuation = which.retPC)
    (sel : Control.selected s) (atRet : s.RIP = 0x400117) :
    ∃ pre e tail a, h = pre ++ e :: tail ∧ (callStack pre).head? = some f ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 which.fildes which.retPC e.before ∧
      s.regValue .rax = e.after.regValue .rax ∧ PrepKeeps (pre ++ [e]) h e.after s := by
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
      obtain ⟨pre,r,tail,a,cut,atHead,decision,pending,rax,kept⟩ :=
        ih prior earlier head (Launch.selected_of_solo_prep solo) pc
      exact ⟨pre,r,tail ++ [e],a,by simp [e,cut],atHead,decision,pending,
        (Receive.register_view (silent solo) .rax).trans rax,
        kept.trans (PrepKeeps.solo prior earlier.machine inv solo step)⟩
    | pending other ret pending =>
      have same : which = other := by
        have eq := cont.symm.trans ret
        cases which <;> cases other <;> first | rfl | contradiction
      subst other
      obtain ⟨call,_⟩ := pending.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ a, d = .reply a
      · obtain ⟨a,rfl⟩ := reply
        exact ⟨h,_,[],a,rfl,head,rfl,pending,rfl,PrepKeeps.refl _ _⟩
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep earlier.machine call.selected found phase
          pending.zombies (fun a eq => reply ⟨a,eq⟩) step
        have user := sel.2
        have uTask : u.external.task? pid1 = some call.task := by
          simpa only [KernelData.task?,view.view.tasks] using found
        simp [uTask,phase,Task.Phase.isUser] at user

end ProvableZdr.Gate.Proof.Sub.ChildSetup
