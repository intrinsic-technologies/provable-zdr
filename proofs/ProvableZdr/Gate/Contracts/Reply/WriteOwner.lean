import ProvableZdr.Gate.Contracts.Reply.WrapperIssue

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs.Bridge X86 X86Proofs Proof.CallSetup

private abbrev WrapperPC (pc : BitVec 64) : Prop :=
  pc ∈ writePrelude.sites ∨ pc = writePrelude.issue

private def WrapperContext (s : KernelState) : Prop :=
  ∃ ctx, Control.scrubContext s = some ctx ∧ WrapperPC ctx.RIP

private theorem outside_site {s} (context : WrapperContext s) : enterSite s = none := by
  by_cases selected : Control.selected s
  · obtain ⟨ctx,found,ip⟩ := context
    cases Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans found)
    change s.RIP ∈ [0x400160,0x400163,0x400166,0x400169] ∨ s.RIP = 0x40016e at ip
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ip
    rcases ip with (p | p | p | p) | p <;> simp [enterSite,selected.1,selected.2,p,ReleasePC.failHeaders]
  · unfold Control.selected at selected
    unfold enterSite
    split
    · rfl
    · rename_i active
      simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Classical.not_not] at active
      exact (selected ⟨active.1, by simpa using active.2⟩).elim

/-- At a peer edge, follow the unchanged saved context to the next
recorded instruction or the issue at the end of the prologue. -/
private theorem prelude_sites {s body t frame} (path : DispatcherPath s body t)
    («ends» : WrapperContext t)
    (listed : ∀ e ∈ body, ∀ pc, parentInstruction e = some pc → WrapperPC pc)
    (peer : ∀ e ∈ body, WrapperPeer frame e) :
    WrapperContext s ∧ ∀ e ∈ body, enterSite e.before = none := by
  induction path with
  | nil => exact ⟨«ends»,by simp⟩
  | @cons s d u es body t step rest ihPath ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨ctx,quiet⟩ := ih «ends» (fun x mem => listed x (List.mem_cons_of_mem _ mem))
      (fun x mem => peer x (List.mem_cons_of_mem _ mem))
    have start : WrapperContext s := by
      cases seen : parentInstruction e with
      | none =>
        obtain ⟨c,found,pc⟩ := ctx
        exact ⟨c,(peer e List.mem_cons_self seen).1.symm.trans found,pc⟩
      | some pc =>
        obtain ⟨_,_,sel,ip⟩ := parentInstruction_source seen
        exact ⟨_,Control.activeContext sel.1 sel.2,by rw [show (Machine.ThreadContext.capture s).RIP = pc from ip]; exact listed e List.mem_cons_self pc seen⟩
    refine ⟨start,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact outside_site start
    · exact quiet x later

private theorem fold_sites {xs : List Edge} (old : Site) (quiet : ∀ e ∈ xs, enterSite e.before = none) :
    xs.foldl (fun site e => (enterSite e.before).getD site) old = old := by
  induction xs generalizing old with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldl_cons,quiet e List.mem_cons_self]
    exact ih old fun x mem => quiet x (List.mem_cons_of_mem _ mem)

/-- Every cut from the recorded CALL through its register-only prologue
retains the same release site as the issuing SYSCALL. -/
theorem write_prelude_sites {pre : List Edge} {push issue : Edge} {body w}
    (inv : Invariant installed (pre ++ push :: body) issue.before w)
    (visible : body.filterMap parentInstruction = writePrelude.sites)
    (peers : ∀ e ∈ body, WrapperPeer ⟨push,5⟩ e)
    (record : parentInstruction issue = some writePrelude.issue) :
    ∀ a e b, push :: body = a ++ e :: b →
      siteAt (pre ++ a) e.before = siteAt (pre ++ push :: body) issue.before := by
  obtain ⟨_,_,sel,ip⟩ := parentInstruction_source record
  have finish : WrapperContext issue.before := ⟨_,Control.activeContext sel.1 sel.2,Or.inr ip⟩
  have silent := (prelude_sites (last_segment (e := push) inv.reached).2 finish
    (fun e mem pc ran => Or.inl (visible ▸ List.mem_filterMap.mpr ⟨e,mem,ran⟩)) peers).2
  have last : siteAt (pre ++ push :: body) issue.before = siteAt pre push.before := by
    simp only [siteAt,outside_site finish,Option.getD_none,List.foldl_append,List.foldl_cons]
    exact fold_sites _ silent
  rw [last]
  intro a e b split
  cases a with
  | nil => cases (List.cons.inj split).1; simp
  | cons first a =>
    obtain ⟨rfl,part⟩ := List.cons.inj split
    have idle := silent e (by simp [part])
    simp only [siteAt,idle,Option.getD_none,List.foldl_append,List.foldl_cons]
    exact fold_sites _ fun x mem => silent x (part ▸ List.mem_append_left _ mem)

private theorem caller_writes {h s w} (source : Invariant installed h s w)
    (selected : Control.selected s) (caller : s.RIP.toNat ∈ ReleasePC.frameWrites) :
    (siteAt h s).writes := by
  have initial {h s} (reach : Reached installed h s) (empty : h = []) : s.RIP = 0x400000 := by
    cases reach with
    | boot _ loaded => exact (boot_machine (img := Img.image) rfl loaded).entry
    | snoc => simp at empty
  have prior : h ≠ [] := by
    intro empty
    rw [initial source.reached empty] at caller
    exact (by decide : (0x400000 : Nat) ∉ ReleasePC.frameWrites) caller
  obtain ⟨_,_,_,_,_,send⟩ := (source.endpoint.refined.wire prior).prepared selected caller
  have owner := send.owner
  have permission (site : Site) {kind : UInt8} (evidence : site.output = some kind) : site.writes := by
    cases site <;> simp_all [Site.writes,Site.output]
  exact permission _ owner

/-- The saved entry at the SYSCALL has the release site of the measured
caller. Interleaved child and network decisions may precede that SYSCALL. -/
theorem site_of_write_caller {h issue w} (origin : WrapperIssuePrefix writePrelude h issue)
    (inv : Invariant installed h issue.before w) (peers : ConcurrentWrapperPeers writePrelude h) :
    ∃ pre s i u body c, h = pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body ∧ Invariant installed pre s c ∧
      Control.selected s ∧ Ordinary pid1 s i u ∧ s.RIP.toNat ∈ gateDirectSources 0x400160 ∧
      body.filterMap parentInstruction = writePrelude.sites ∧
      (∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e) ∧ siteAt h issue.before = siteAt pre s := by
  cases origin with
  | @push pre s i u body c j split src sel call direct target trace visible first solo choice active pc =>
    let e : Edge := ⟨s,.run i,u,[]⟩
    have peer : ∀ x ∈ body, WrapperPeer ⟨e,5⟩ x := by
      by_cases free : outstandingChild pre = none
      · exact solo free
      · exact peers split sel call direct target trace visible free
    have «ends» : WrapperContext issue.before := ⟨_,Control.activeContext active.1 active.2,Or.inr pc⟩
    obtain ⟨_,silent⟩ := prelude_sites (last_segment (e := e) (split ▸ inv.reached)).2 «ends»
      (fun x mem next ran => Or.inl (by rw [← trace]; exact List.mem_filterMap.mpr ⟨x,mem,ran⟩)) peer
    obtain ⟨row,_,addr,_⟩ := gateCallSite_of_length direct
    have listed := relative_source_listed (addr ▸ row.control.1) (addr ▸ row.control.2.1)
      (by decide : 0x400000 ≤ writePrelude.entry.toNat) (by decide) target
    refine ⟨pre,s,i,u,body,c,split,src,sel,call,listed,trace,peer,?_⟩
    have fold (xs : List Edge) (v : Site) (quiet : ∀ x ∈ xs, enterSite x.before = none) :
        xs.foldl (fun a x => (enterSite x.before).getD a) v = v := by
      induction xs generalizing v with
      | nil => rfl
      | cons x xs ih =>
        rw [List.foldl_cons,quiet x List.mem_cons_self]
        exact ih _ (fun z mem => quiet z (List.mem_cons_of_mem _ mem))
    simp only [siteAt,split,outside_site «ends»,Option.getD_none,List.foldl_append,List.foldl_cons]
    exact fold body _ silent
/-- A non-session CALL followed by the exact write prologue up to the
issuing syscall. An older, already returned call cannot supply this suffix. -/
def OtherWriteCaller (h : List Edge) : Prop :=
  ∃ pre s i u body c, h = pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body ∧
    Invariant installed pre s c ∧ Control.selected s ∧ Ordinary pid1 s i u ∧
    s.RIP.toNat ∈ [0x40057f,0x4031e9,0x403379,0x405dcd] ∧
    body.filterMap parentInstruction = writePrelude.sites ∧
    ∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e

/-- The only alternatives to a release writer at the issuing SYSCALL are
the four non-session callers of the same wrapper. -/
theorem write_owner_or_other {h issue w} (origin : WrapperIssuePrefix writePrelude h issue)
    (inv : Invariant installed h issue.before w) (peers : ConcurrentWrapperPeers writePrelude h) :
    (siteAt h issue.before).writes ∨ OtherWriteCaller h := by
  obtain ⟨pre,s,i,u,body,c,hist,source,active,ordinary,listed,trace,frame,site⟩ :=
    site_of_write_caller origin inv peers
  have callers (pc : Nat) (row : pc ∈ gateDirectSources 0x400160) :
      pc ∈ ReleasePC.frameWrites ∨ pc ∈ [0x40057f,0x4031e9,0x403379,0x405dcd] := by
    rw [wrapper_issue_callers.1] at row
    simpa only [ReleasePC.frameWrites,List.mem_cons,List.not_mem_nil,or_false,false_or,
      or_assoc,or_comm,or_left_comm] using row
  rcases callers _ listed with writes | other
  · exact .inl (by rw [site]; exact caller_writes source active writes)
  · exact .inr ⟨pre,s,i,u,body,c,hist,source,active,ordinary,other,trace,frame⟩

theorem write_owner_at_issue {h issue w} (inv : Invariant installed h issue.before w)
    (step : Engine.step P issue.before issue.decision = .next issue.after issue.events)
    (record : parentInstruction issue = some writePrelude.issue) :
    (siteAt h issue.before).writes ∨ OtherWriteCaller h :=
  write_owner_or_other (measured_wrapper_issue_prefix writePrelude (by simp [measuredPreludes])
    GateContract.gateTransferCoverage
    (WrapperEntryPush.of_recorded (fun src ran arrived changed =>
      GateContract.write_wrapper_entry_recorded src ran arrived changed)) inv record)
    inv (GateContract.write_wrapper_peers inv step record)

end ProvableZdr.Gate.Contracts.Reply
