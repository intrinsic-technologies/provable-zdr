import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepQuiet
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteBytes
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkRequest
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Close
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailRet

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census.Prov Pid1Prov CryptoBridge

/-- The write and the current state belong to the same starting attempt. The
reply returned the full count, and its pipe table is still present. -/
def InputWriteOrigin (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre e tail answers f input fd count keys i q,
    h = pre ++ e :: tail ∧ (callStack pre).head? = some f ∧ f.continuation = 0x40337e ∧
    e.decision = .reply answers ∧ Launch.PendingPipeWrite input fd count e.before ∧
    (monAt installed pre).session.phase = .starting keys i ∧ (monAt installed pre).attempts[i]? = some q ∧
    q.pipes[0]? = some input ∧ e.after.regValue .rax = count ∧
    (monAt installed h).session.phase = .starting keys i ∧ (monAt installed h).attempts[i]? = some q ∧
    PrepKeeps (pre ++ [e]) h e.after s

theorem InputWriteOrigin.quiet {h s d u es} (origin : InputWriteOrigin h s)
    (keep : PrepKeeps h (h ++ [⟨s,d,u,es⟩]) s u) :
    InputWriteOrigin (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨pre,e,tail,answers,f,input,fd,count,keys,i,q,cut,head,pc,d_,pend,ph,rec,first,full,now,row,kept⟩ := origin
  exact ⟨pre,e,tail ++ [⟨s,d,u,es⟩],answers,f,input,fd,count,keys,i,q,by simp [cut],head,pc,d_,pend,
    ph,rec,first,full,keep.session ▸ now,keep.attempts ▸ row,kept.trans keep⟩

/-- A nonnegative return at the scalar-write wrapper comes from a completed
write by this frame, even if idle decisions followed its reply. -/
theorem inputWrite_at_ret {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (top : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (on : Control.selected s) (ret : s.RIP = 0x400170) (ok : (s.regValue .rax).msb = false) :
    InputWriteOrigin h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa [e] using archive
    have earlier : SourceFacts h s := Kept.src_prefix src (pre := h) (e := e) (tail := []) rfl
    have idle : parentInstruction e = none := by
      cases record : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨j,run,sel,_⟩ := parentInstruction_source record
        change d = .run j at run
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior earlier.extra sel (run ▸ step) on (by rw [ret]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) : Launch.PrepQuietView s u ∧ e.call = none := by
      have no : ∀ j, d ≠ .run j := by
        intro j eq
        have sel := Launch.selected_of_solo_prep solo
        simp [e,parentInstruction,eq,sel.1,sel.2] at idle
      obtain ⟨view,noCall,_⟩ := Launch.nonrun_solo_silent_prep earlier.machine solo no step
      exact ⟨view,noCall⟩
    cases Pid1OpenSites.NoChild.writeFrameStage_of_table (prepInv_of_source prior earlier) head cont with
    | before solo pcs =>
      have pc := (congrArg (·.RIP) (silent solo).1.view.cpu).symm.trans ret
      have mem := List.mem_map_of_mem (f := BitVec.toNat) pcs
      rw [pc] at mem
      exact ((by decide : (0x400170 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      obtain ⟨view,noCall⟩ := silent solo
      rw [Receive.register_view view.view] at ok
      exact (ih prior earlier head (Launch.selected_of_solo_prep solo) pc ok).quiet (PrepKeeps.of_view inv view noCall)
    | pending input fd count pipes pend =>
      obtain ⟨call,_⟩ := pend.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ answers, d = .reply answers
      · obtain ⟨answers,rfl⟩ := reply
        obtain ⟨keys,i,q,ph,row,_,_,full⟩ := pipes
        obtain ⟨_,first⟩ := full rfl
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,now,result⟩ :=
          Launch.pipe_write_reply_step prior earlier.machine inv ph row first pend step
        rcases result with ⟨negative,_⟩ | ⟨countEq,rowEq⟩
        · exact Bool.noConfusion (negative.symm.trans ok)
        · exact ⟨h,_,[],answers,f,input,fd,count,keys,i,q,rfl,head,cont,rfl,pend,ph,row,first,countEq,now,rowEq,PrepKeeps.refl _ _⟩
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep earlier.machine call.selected found phase pend.zombies
          (fun a eq => reply ⟨a,eq⟩) step
        have row : u.external.task? pid1 = some call.task := by simpa only [KernelData.task?,view.view.tasks] using found
        have user := on.2
        simp [row,phase,Task.Phase.isUser] at user

/-- The native renderer's memory observation at the archived write. -/
abbrev RenderedWrite :=
  ∀ {h s w f input fd count i req weights}, Invariant installed h s w → SourceFacts h s →
    (callStack h).head? = some f → f.continuation = 0x40337e → Launch.PendingPipeWrite input fd count s →
    (monAt installed h).active = some i → ChildFds.ForkRequest h i req weights →
    s.external.currentSpace?.bind (fun sp => sp.readBytes s.external.backing 0x447bb0 count.toNat) =
      some (lines req).toList

/-- Identify the recorded first pipe and its single queued buffer using the request
authenticated by the time of the successful write. -/
theorem InputWriteOrigin.row {h s w i q input} (origin : InputWriteOrigin h s)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (render : RenderedWrite)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (first : q.pipes[0]? = some input) :
    ∃ req weights, ChildFds.ForkRequest h i req weights ∧
      s.external.pipe? input = some (({} : LinuxUser.Pipe).push (lines req).toList) := by
  obtain ⟨pre,e,tail,a,f,id,fd,count,keys,j,old,cut,head,pc,decision,pend,phase,rec,slot,full,now,afterQ,kept⟩ := origin
  cases Option.some.inj (active.symm.trans (Launch.monAt_starting_invariants inv.endpoint.monitor now).2.1)
  cases Option.some.inj (row.symm.trans afterQ)
  cases Option.some.inj (first.symm.trans slot)
  obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [cut])
  have prior : Invariant installed pre e.before v := by simpa [cut] using archive
  have earlier := Kept.src_prefix src cut
  obtain ⟨req,weights,request⟩ := forkRequest_of_record rec
  have ran := (last_segment (e := e) (cut ▸ inv.reached)).1
  have queued := inputWrite_reply_row prior earlier.machine pend (decision ▸ ran) full <|
    render prior earlier head pc pend (Launch.monAt_starting_invariants prior.endpoint.monitor phase).2.1 request
  have same (x : PipeId) : s.external.pipe? x = e.after.external.pipe? x := by
    simp only [KernelData.pipe?,kept.pipes]
  exact ⟨req,weights,cut ▸ forkRequest_append request (e :: tail),(same _).trans queued⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
