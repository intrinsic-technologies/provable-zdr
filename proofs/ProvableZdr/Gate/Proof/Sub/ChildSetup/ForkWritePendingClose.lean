import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteCloseCall

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Census.Prov Pid1Prov CryptoBridge
open Launch

/-- Preparation frames occur only at the top of PID 1's measured call stack. -/
private theorem prepTail {h s} (prep : PrepInv h s) :
    ∀ f ∈ (callStack h).tail, f.continuation.toNat ∉ Launch.prepContPCs := by
  have ofEmpty (nf : NoPrepFrames h) := fun f (mem : f ∈ (callStack h).tail) => nf f (List.mem_of_mem_tail mem)
  have ofHead {ret} (hf : HasPrepFrame h ret) : ∀ f ∈ (callStack h).tail, f.continuation.toNat ∉ Launch.prepContPCs := by
    obtain ⟨_,tail,stack,_,clean⟩ := hf
    simpa only [stack,List.tail_cons] using clean
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ =>
    exact ofEmpty nf
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact ofEmpty nf
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ => exact ofHead fr
      | inPipe2Pre _ _ fr _ _ _ | inPipe2Ret _ _ fr _ _ _ _ _ _ | inPipe2Pending _ fr _ _ => exact ofHead fr
    | format st => cases st with | f1 st | f2 st => exact ofEmpty st.nf
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact ofEmpty st.nf
    | inWritePre _ fr _ | inWritePending fr _ | inWriteRet _ _ fr _ _ _ _ _ _ _ => exact ofHead fr
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => exact ofHead fr

private theorem closePush {e : Edge} {f : CallFrame} (sc : stackChange e = .push f)
    (cont : f.continuation = 0x40340e) : Control.selected e.before ∧ e.before.RIP = 0x403409 := by
  obtain ⟨edge,_,_,sel,_,length⟩ := (privconst% ProvableZdr.Gate.Contracts.CallSetup.CallStack
    ProvableZdr.Gate.Proof.CallSetup.pushed_edge) sc
  obtain ⟨row,mem,ip,len⟩ := gateCallSite_of_length length
  have check := (by decide +kernel : ∀ r ∈ gateCallSites,
    r.pc + BitVec.ofNat 64 r.form.length = 0x40340e → r.pc = 0x403409) row mem
  apply And.intro sel
  have same : e.before.RIP = row.pc := ip
  apply same.trans
  apply check
  change BitVec.add f.edge.before.RIP (BitVec.ofNat 64 f.length) = 0x40340e at cont
  rwa [edge,same,← len] at cont

/-- Through entry and the pending close, the measured close frame has retained
the earlier successful write and its entire pipe table. -/
theorem inputWrite_in_closeFrame {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (notRet : Solo pid1 s → s.RIP ≠ 0x400234) : InputWriteOrigin h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at head
  | @snoc h t d u es _ step ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h t v := by simpa [e] using archive
    have earlier : SourceFacts h t := Kept.src_prefix src (pre := h) (e := e) (tail := []) rfl
    have prep := prepInv_of_source prior earlier
    change (callStack (h ++ [e])).head? = some f at head
    rw [callStack_snoc] at head
    cases sc : stackChange e with
    | push g =>
      rw [sc] at head
      obtain rfl : g = f := by simpa [adjustStack] using head
      obtain ⟨on,pc⟩ := closePush sc cont
      have solo := dispatcher_solo prior.endpoint on (by rw [pc]; decide)
      exact (inputWrite_at_closeCall prior earlier on pc).quiet (PrepKeeps.solo prior earlier.machine inv solo step)
    | pop =>
      rw [sc] at head
      exact (prepTail prep f (List.mem_of_head? head) (cont ▸ (by decide))).elim
    | retire => rw [sc] at head; simp [adjustStack] at head
    | keep =>
      rw [sc] at head
      change (callStack h).head? = some f at head
      cases closeFrameStage_of_table prep head cont with
      | before fd solo st =>
        have away : t.RIP ≠ 0x400234 := by
          intro eq
          have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
          rw [eq] at mem
          exact (by decide : (0x400234 : Nat) ∉ _) mem
        exact (ih prior earlier head (fun _ => away)).quiet (PrepKeeps.solo prior earlier.machine inv solo step)
      | returned solo ret sp slot =>
        by_cases run : ∃ i, d = .run i
        · obtain ⟨i,rfl⟩ := run
          obtain ⟨_,_,_,_,_,pop,_⟩ := wrapper_ret_step prior solo (.inr (.inr rfl)) ret sp slot step
          exact StackChange.noConfusion (sc.symm.trans pop)
        · obtain ⟨view,_,_⟩ := nonrun_solo_silent_prep earlier.machine solo (fun i eq => run ⟨i,eq⟩) step
          exact (notRet (view.view.solo solo) ((congrArg (·.RIP) view.view.cpu).trans ret)).elim
      | pending input fd pipes pend =>
        obtain ⟨call,_⟩ := pend.call
        obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
        by_cases reply : ∃ a, d = .reply a
        · obtain ⟨a,rfl⟩ := reply
          obtain ⟨keys,i,q,ph,row,_,_,full⟩ := pipes
          obtain ⟨_,first⟩ := full rfl
          obtain ⟨su,rip,_⟩ := pipe_close_reply_step prior earlier.machine inv ph row first pend step
          exact (notRet su rip).elim
        · obtain ⟨view,nc,_⟩ := pending_nonreply_silent_prep earlier.machine call.selected found phase
            pend.zombies (fun a eq => reply ⟨a,eq⟩) step
          have old := ih prior earlier head (fun solo =>
            (Pid1OpenSites.NoChild.pwNotSelected (selected_of_solo_prep solo) call).elim)
          exact old.quiet (PrepKeeps.of_view inv view nc)

theorem inputWrite_at_pendingClose {h s w f input fd} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (pending : PendingPipeClose input fd s) : InputWriteOrigin h s := by
  obtain ⟨call,_⟩ := pending.call
  exact inputWrite_in_closeFrame inv src head cont fun solo =>
    (Pid1OpenSites.NoChild.pwNotSelected (selected_of_solo_prep solo) call).elim

end ProvableZdr.Gate.Proof.Sub.ChildSetup
