import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.PeerWireFrames
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.CompletedWire
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReadReturn
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedWriteReturn
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique
import ProvableZdr.Gate.Proof.Machine.Cut.Start
import ProvableZdr.Gate.Contracts.Boot.EntryEffect

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem site_fold {p : List Edge} (off : ∀ e ∈ p, enterSite e.before = none) (site : Site) :
    p.foldl (fun site e => (enterSite e.before).getD site) site = site := by
  induction p generalizing site with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, off e List.mem_cons_self, Option.getD_none]
    exact ih (fun x mem => off x (.tail e mem)) site

private theorem parked_no_site {s ctx} (held : ParkedWith s ctx) : enterSite s = none := by
  obtain ⟨t,found,parked⟩ := held
  simp [enterSite,found,parked,Task.Phase.isUser]

private theorem parked_visible {s ctx} (held : ParkedWith s ctx) : Control.scrubContext s = some ctx := by
  obtain ⟨t,found,parked⟩ := held
  exact Pid1Stack.scrub_of_parked found parked

private theorem same_entry {a u : KernelState} (old : gateUser a) (now : gateUser u)
    (ctx : Machine.ThreadContext.capture u = Machine.ThreadContext.capture a) : enterSite u = enterSite a := by
  have ip : u.RIP = a.RIP := congrArg Machine.ThreadContext.RIP ctx
  have reg (r : X86.Syntax.Reg) : u.regValue r = a.regValue r := by
    have same := congrArg (·.get r) ctx
    cases r <;> exact same
  simp only [enterSite, old.1, old.2, now.1, now.2, ip, reg]

private theorem wire_at_archive {h s w} (inv : Invariant installed h s w) (on : gateUser s) :
    WireRefinement installed h s w := by
  by_cases nonempty : h ≠ []
  · exact inv.endpoint.refined.wire nonempty
  · obtain rfl := Classical.not_not.mp nonempty
    obtain ⟨_, _, loaded⟩ := Cut.reached_nil inv.reached
    have ip := (boot_machine (img := Img.image) rfl loaded).entry
    exact Boot.entry_wire (.inl ip) (by simp [siteAt,enterSite,on.1,on.2,ip,ReleasePC.failHeaders])

private theorem suffixCursor {pre tail : List Edge} {s a w v pick}
    (old : Invariant installed pre a v) (inv : Invariant installed (pre ++ tail) s w)
    (stream : vsockOut installed.vsock (history ((pre ++ tail) ++ [pick])) = vsockOut installed.vsock (history pre))
    (empty : pick.events = []) : w = v := by
  have same : vsockOut installed.vsock (history (pre ++ tail)) = vsockOut installed.vsock (history pre) := by
    simpa [vsockOut,empty] using stream
  exact Cut.cursor_of_suffix old inv (by simp only [framesAt,sessionFrames,same])
    (by simp only [rawAt,same])

private theorem peerRow_at {h s w u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.schedule pid1) = .next u es) (rows : ParkedWireStepAt)
    {p e rest ctx} (split : h ++ [⟨s,.schedule pid1,u,es⟩] = p ++ e :: rest)
    (shown : Control.scrubContext e.before = some ctx) (other : CryptoBridge.Other pid1 e.before e.decision)
    (held : ParkedWith e.after ctx ∨ e.decision = .schedule pid1) : PeerWireStep e := by
  rcases List.eq_nil_or_concat rest with rfl | ⟨middle,last,rfl⟩
  · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
    have resources := wireResources_schedule src.machine step
    exact ⟨resources.bytes,resources.live,by rw [Extra.EngineReplay.scheduleEvents src.machine step]; rfl⟩
  · have eq : h ++ [⟨s,.schedule pid1,u,es⟩] = (p ++ e :: middle) ++ [last] := by
      simpa [List.append_assoc] using split
    have old := (List.append_singleton_inj.mp eq).1
    obtain ⟨v, archive⟩ := inv.prefix p.length e (by simp [old])
    have real := reached_edge_step (e := e) inv.reached (by simp [old])
    have past := src.earlier old
    have resources := rows (by simpa [old] using archive) past real shown other held
    exact ⟨resources.bytes,resources.live,parked_archived_output inv (by simp [old]) past.machine real shown other⟩

private theorem tail_path {a s first tail} (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) a (first :: tail) s) :
    CryptoBridge.Edges pid1 (fun _ _ _ => True) first.after tail s := by cases path; assumption

private theorem path_archive {h s w pre before tail} (inv : Invariant installed h s w)
    (eq : h = pre ++ tail) (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) before tail s) :
    ∃ v, Invariant installed pre before v := by
  cases path with
  | nil => exact ⟨w, by simpa [eq] using inv⟩
  | @cons k d u es rest last step other path =>
    obtain ⟨v, old⟩ := inv.prefix pre.length ⟨before,d,u,es⟩ (by simp [eq])
    exact ⟨v, by simpa [eq] using old⟩

/-- Wire refinement at the actual switch back. The archive supplies the cursor before parking;
the unchanged output stream identifies it with the current one. At a completed syscall the
archive instead starts after the finishing edge, so an output on that edge is retained. -/
theorem switchIn_wire {h s w u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (step : Engine.step P s (.schedule pid1) = .next u es)
    (quiet : NoEmission h s (.schedule pid1) u es) (off : s.external.current ≠ some pid1)
    (rows : ParkedWireStepAt) :
    WireRefinement installed (h ++ [⟨s,.schedule pid1,u,es⟩]) u w := by
  let pick : Edge := ⟨s,.schedule pid1,u,es⟩
  obtain ⟨t,ctx,found,parked,restored,empty,current,user⟩ := switchIn_restoresUser src.machine off step
  have on : gateUser u := ⟨current,by simp [user,Task.Phase.isUser]⟩
  have installedCtx : Machine.ThreadContext.capture u = ctx := congrArg Machine.ThreadContext.capture restored
  have parkedS : ParkedWith s ctx := ⟨t,found,parked⟩
  obtain ⟨pre,first,tail,v,split,archive,origin,path,peers,before⟩ :=
    parkedInterval_of_source inv src ctx parkedS
  have pickOther : CryptoBridge.Other pid1 pick.before pick.decision := by intro i bad; cases bad
  have keptBefore : ∀ e ∈ tail ++ [pick], ParkedWith e.before ctx := by
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact before e earlier
    · obtain rfl := List.mem_singleton.mp last
      exact parkedS
  have keptAll : ∀ e ∈ (first :: tail) ++ [pick],
      CryptoBridge.Other pid1 e.before e.decision ∧ (ParkedWith e.after ctx ∨ e.decision = .schedule pid1) := by
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ⟨(peers e earlier).1, .inl (peers e earlier).2⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨pickOther,.inr rfl⟩
  rcases origin with ⟨old,capture⟩ | ⟨oldTask,entry,value,was,carries,measured,complete⟩
  · have both := installedCtx.trans capture
    have owner : siteAt (pre ++ ((first :: tail) ++ [pick])) u = siteAt pre first.before := by
      have hide := site_fold (fun e mem => parked_no_site (keptBefore e mem))
      unfold siteAt
      rw [List.foldl_append, List.cons_append, List.foldl_cons, hide, same_entry old on both]
      cases enterSite first.before <;> rfl
    have visible : ∀ e ∈ (first :: tail) ++ [pick], Control.scrubContext e.before = some ctx := by
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact capture ▸ Control.activeContext old.1 old.2
      · exact parked_visible (keptBefore e later)
    have frame := wireInterval_of_steps (acceptedEdges_snoc path step) rfl both owner
      (fun e mem => (keptAll e mem).1) (fun e mem => ⟨ctx,visible e mem⟩) (by
        intro p e rest eq
        have mem : e ∈ (first :: tail) ++ [pick] := eq ▸ List.mem_append_right p List.mem_cons_self
        exact peerRow_at inv src step rows (p := pre ++ p)
          (by simp only [split,List.append_assoc]; simpa only [List.append_assoc] using congrArg (pre ++ ·) eq)
          (visible e mem) (keptAll e mem).1 (keptAll e mem).2)
    have hold : Invariant installed (pre ++ first :: tail) s w := split ▸ inv
    have cursor : w = v := suffixCursor archive hold (by simpa [List.append_assoc] using frame.stream) empty
    simpa only [split,List.append_assoc,cursor] using frame.wire (wire_at_archive archive old) old on
  · let start := pre ++ [first]
    let state := ctx.installUser first.after
    have past : h = start ++ tail := by simpa [start,List.append_assoc] using split
    have route := tail_path path
    obtain ⟨atReturn, done⟩ := path_archive inv past route
    have firstRun := reached_edge_step (e := first) inv.reached (by simp [split])
    have atPC : u.RIP = entry.returnPoint.rip :=
      (congrArg Machine.ThreadContext.RIP installedCtx).trans
        (complete ▸ Census.syscallComplete_rip entry value)
    obtain ⟨pc,ip,regs,_,_⟩ := (show Coverage.MeasuredEntry entry from measured)
    have targetPC := atPC.trans ip
    have noSite := completed_no_site regs.site targetPC
    have endOwner : siteAt (h ++ [pick]) u = siteAt h s := by simp [siteAt,List.foldl_append,noSite,pick]
    have parkedA := (peers first List.mem_cons_self).2
    have none : enterSite state = none := by
      obtain ⟨task, hit, ph⟩ := parkedA
      have stored : state.external.task? pid1 = some task := hit
      simp [enterSite,stored,ph,Task.Phase.isUser]
    have owner : siteAt (start ++ (tail ++ [pick])) u = siteAt start state := by
      simp only [siteAt,noSite,none,Option.getD_none,List.foldl_append]
      rw [← List.foldl_append,site_fold (fun e mem => parked_no_site (keptBefore e mem))]
    have ctxEq : Machine.ThreadContext.capture u = Machine.ThreadContext.capture state := installedCtx
    have frame := wireInterval_of_steps (acceptedEdges_snoc route step) (show state.external = first.after.external from rfl)
      ctxEq owner (fun e mem => (keptAll e (.tail first mem)).1)
      (fun e mem => ⟨ctx,parked_visible (keptBefore e mem)⟩) (by
        intro p e rest eq
        have mem : e ∈ tail ++ [pick] := eq ▸ List.mem_append_right p List.mem_cons_self
        exact peerRow_at inv src step rows (p := start ++ p)
          (by simp only [past,List.append_assoc]; simpa only [List.append_assoc] using congrArg (start ++ ·) eq)
          (parked_visible (keptBefore e mem)) (keptAll e (.tail first mem)).1 (keptAll e (.tail first mem)).2)
    have cursor : w = atReturn := suffixCursor done (past ▸ inv) (by simpa [List.append_assoc] using frame.stream) empty
    have parkedReturn : ParkedWith first.after (entry.complete value) := complete ▸ parkedA
    have siteBefore : siteAt start state = siteAt pre first.before := by simp [siteAt,start,List.foldl_append,none]
    have who : siteAt h s = siteAt start state := endOwner.symm.trans (by simpa [past,List.append_assoc] using owner)
    apply completed_wire inv src.machine hist step quiet on regs.site targetPC
    · intro site cut
      have returned := parked_returnedRead archive (src.earlier split) was carries measured firstRun parkedReturn
        (siteBefore ▸ who ▸ site) ((congrArg BitVec.toNat atPC) ▸ cut)
      have witness : ReturnedRead installed start state := by simpa only [state,start,complete] using returned
      simpa only [past,List.append_assoc] using frame.returnedRead witness
    · intro site cut
      obtain ⟨finish,ret,f,next,returned⟩ := parked_returnedSend archive (src.earlier split) was carries
        measured firstRun parkedReturn done (siteBefore ▸ who ▸ site) ((congrArg BitVec.toNat atPC) ▸ cut)
      have wit : ReturnedSend installed start state atReturn finish ret f next := by
        simpa only [state,start,complete] using returned
      exact ⟨finish,ret,f,next,by simpa only [past,List.append_assoc,cursor] using frame.returnedSend wit⟩

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
