import ProvableZdr.Gate.Contracts.Wire.ReadyCall
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- A visible parent stays inside the register-only write prologue until its
first SYSCALL. A live child can run, including replies and resumes, between
these instructions without changing the parent's saved CALL slot. -/
private theorem concurrent_write_prologue {archive : List Edge} {s mid t w} (path : DispatcherPath s mid t)
    {pre : List Edge} (inv : Invariant installed (pre ++ mid) t w)
    (child : outstandingChild pre ≠ none) {tail : List Edge} (split : archive = (pre ++ mid) ++ tail)
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame) {tail},
      archive = h ++ e :: tail → Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
      outstandingChild h ≠ none → Control.scrubContext e.before = some ctx → WrapperPeer f e)
    (start : ∃ ctx, Control.scrubContext s = some ctx ∧
      (ctx.RIP ∈ writePrelude.sites ∨ ctx.RIP = writePrelude.issue))
    (first : ∀ e ∈ mid, parentInstruction e ≠ some writePrelude.issue) :
    (∃ ctx, Control.scrubContext t = some ctx ∧
      (ctx.RIP ∈ writePrelude.sites ∨ ctx.RIP = writePrelude.issue)) ∧
      ∀ e ∈ mid, ∀ f, WrapperPeer f e := by
  induction path generalizing pre with
  | nil => exact ⟨start,by simp⟩
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨ctx,seen,here⟩ := start
    obtain ⟨cursor,arch⟩ := inv.prefix pre.length e (by simp [e])
    have src : Invariant installed pre s cursor := by simpa using arch
    have nextInv : Invariant installed ((pre ++ [e]) ++ rest) t w := by simpa [e] using inv
    have still : outstandingChild (pre ++ [e]) ≠ none := by
      rw [outstanding_visible_suffix (fun x member => by
        obtain rfl := List.mem_singleton.mp member
        exact ⟨ctx.RIP,ctx,seen,rfl⟩)]
      exact child
    have one : (∃ next, Control.scrubContext u = some next ∧
        (next.RIP ∈ writePrelude.sites ∨ next.RIP = writePrelude.issue)) ∧ ∀ f, WrapperPeer f e := by
      cases record : parentInstruction e with
      | none =>
        have peer := fun f => frame (e := e) (tail := rest ++ tail) f (by simpa [e,List.append_assoc] using split) src step child seen
        exact ⟨⟨ctx,((peer ⟨e,0⟩ record).1).trans seen,here⟩,peer⟩
      | some pc =>
        obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source record
        cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans seen)
        have inside : s.RIP ∈ writePrelude.sites := here.resolve_right (fun last =>
          first e List.mem_cons_self (record.trans (congrArg some (ip.symm.trans last))))
        obtain ⟨next,within,cert⟩ := writePrelude.frame _ inside
        have run : Engine.step P s (.run i) = .next u es := by
          change d = .run i at choice
          simpa [choice] using step
        obtain ⟨landed,_,ext⟩ := cert.frame src.endpoint.refined.machine sel rfl run
        have after : Control.selected u := by simpa only [Control.selected,ext] using sel
        refine ⟨⟨_,Control.activeContext after.1 after.2,?_⟩,fun _ absent => by rw [record] at absent; contradiction⟩
        change u.RIP ∈ writePrelude.sites ∨ u.RIP = writePrelude.issue
        exact landed ▸ within
    obtain ⟨last,restPeers⟩ := ih nextInv still (by simpa [e,List.append_assoc] using split) one.1 (fun x mem => first x (List.mem_cons_of_mem _ mem))
    refine ⟨last,fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact one.2
    · exact restPeers _ tail

/-- The reservation's own direct CALL supplies every wrapper peer frame,
including histories where a child is still outstanding at the CALL. -/
theorem write_call_wrapper_peers_at {archive tail : List Edge} {h s i u body t w}
    (inv : Invariant installed (h ++ ⟨s,.run i,u,[]⟩ :: body) t w)
    (history : archive = (h ++ ⟨s,.run i,u,[]⟩ :: body) ++ tail)
    (active : Control.selected s) (call : Ordinary pid1 s i u)
    (direct : gateCallLength s.RIP.toNat = some 5) (target : relativeBranchAt s.RIP.toNat = some writePrelude.entry)
    (first : ∀ e ∈ body, parentInstruction e ≠ some writePrelude.issue)
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame) {tail},
      archive = h ++ e :: tail → Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
      outstandingChild h ≠ none → Control.scrubContext e.before = some ctx → WrapperPeer f e) :
    ∀ e ∈ body, ∀ f, WrapperPeer f e := by
  let edge : Edge := ⟨s,.run i,u,[]⟩
  obtain ⟨initial,arch⟩ := inv.prefix h.length edge (by simp [edge])
  have source : Invariant installed h s initial := by simpa [edge] using arch
  by_cases child : outstandingChild h = none
  · exact (call_wrapper_peers_of_solo writePrelude inv (solo_without_child source active child)
      call direct target first).2
  have m := source.endpoint.refined.machine
  obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length direct
  obtain ⟨_,_,tables,_⟩ := row.push m active ip call.step
  have sel : Control.selected u := ⟨(tables.project KernelData.current (fun _ _ => rfl)).trans active.1,
    (tables.project (fun k => k.task? pid1) (fun _ _ => rfl)) ▸ active.2⟩
  have ctx := Control.activeContext sel.1 sel.2
  have branch := (direct_call_target m active direct call.step (target := u.RIP) ⟨_,ctx,rfl⟩).2.2
  have entered := Option.some.inj (branch.symm.trans target)
  have still : outstandingChild (h ++ [edge]) ≠ none := by
    rw [outstanding_visible_suffix (fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,_,Control.activeContext active.1 active.2,rfl⟩)]
    exact child
  exact (concurrent_write_prologue (pre := h ++ [edge]) (last_segment (e := edge) inv.reached).2
    (by simpa [edge] using inv) still (tail := tail) (by simpa [edge] using history) @frame ⟨_,ctx,.inl (show u.RIP ∈ writePrelude.sites from entered ▸ writePrelude.begins)⟩ first).2

end ProvableZdr.Gate.Contracts.Wire
