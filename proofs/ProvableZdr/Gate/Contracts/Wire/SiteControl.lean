import ProvableZdr.Gate.Contracts.Wire.SiteCallOrigin
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Contracts.CallSetup.CallStack
import LinuxUserProofs.Process.NetworkFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.CallSetup

/-- Check the instruction address in every context PID 1 can next resume,
including the saved continuation of a pending or blocked syscall. -/
def SiteControl (allowed : List CallFrame → BitVec 64 → Prop) (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Coverage.Source s ctx → allowed (callStack h) ctx.RIP

theorem site_control_selected {allowed h s} (selected : Control.selected s)
    (atPC : allowed (callStack h) s.RIP) : SiteControl allowed h s := by
  obtain ⟨t,found,user⟩ := (Option.any_eq_true _ _).mp selected.2
  have phase : t.phase = .user := by cases p : t.phase <;> simp_all [Task.Phase.isUser]
  rintro ctx (⟨_,rfl⟩ | ⟨old,lookup,parked⟩ | ⟨old,en,v,lookup,held,rfl⟩)
  · exact atPC
  · cases Option.some.inj (found.symm.trans lookup)
    rw [phase] at parked
    contradiction
  · cases Option.some.inj (found.symm.trans lookup)
    rcases held with p | ⟨_,p⟩ | ⟨_,p⟩ <;> rw [phase] at p <;> contradiction

private theorem frameControl {s u : KernelState} {allowed : BitVec 64 → Prop}
    (old : ∀ ctx, Coverage.Source s ctx → allowed ctx.RIP) (frame : Coverage.CtxFrame s u) :
    ∀ ctx, Coverage.Source u ctx → allowed ctx.RIP := by
  rintro ctx (⟨selected,rfl⟩ | ⟨t,found,parked⟩ | ⟨t,en,v,found,carries,rfl⟩)
  · obtain ⟨prior,held,pc,_⟩ := frame.live selected
    change allowed u.RIP
    rw [pc]
    exact old prior held
  · obtain ⟨prev,lookup,kept | ⟨sel,live⟩⟩ := frame.task t found
    · rw [parked] at kept
      rcases kept with prior | ⟨en,v,held,rfl⟩
      · exact old _ (.inr (.inl ⟨prev,lookup,prior⟩))
      · exact old _ (.inr (.inr ⟨prev,en,v,lookup,held,rfl⟩))
    · cases Task.Phase.parked.inj (parked.symm.trans live)
      exact old _ (.inl ⟨sel,rfl⟩)
  · obtain ⟨prev,lookup,kept | ⟨_,parked⟩⟩ := frame.task t found
    · exact old _ (.inr (.inr ⟨prev,en,v,lookup,Coverage.Carries.of_kept kept carries,rfl⟩))
    · rcases carries with p | ⟨_,p⟩ | ⟨_,p⟩ <;> rw [parked] at p <;> contradiction

/-- Frames for passive decisions apply to any chosen gate region. A selected
instruction supplies its region-specific control proof. -/
theorem site_control_next {allowed : List CallFrame → BitVec 64 → Prop}
    {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SiteControl allowed h s) (step : Engine.step P s d = .next u es)
    (runStep : ∀ i, d = .run i → Control.selected s → SiteControl allowed (h ++ [⟨s,d,u,es⟩]) u) :
    SiteControl allowed (h ++ [⟨s,d,u,es⟩]) u := by
  let e := Edge.mk s d u es
  have carry (kept : stackChange e = .keep) (frame : Coverage.CtxFrame s u) :
      SiteControl allowed (h ++ [e]) u := by
    unfold SiteControl
    rw [callStack_snoc,kept]
    exact frameControl old frame
  cases d with
  | run i =>
    by_cases selected : Control.selected s
    · exact runStep _ rfl selected
    · exact carry (by simp [e,stackChange,selected]) (Pid1Phase.run_other inv mi selected step)
  | reply a => exact carry (by simp [e,stackChange]) (Pid1Phase.reply inv mi step)
  | resume id a => exact carry (by simp [e,stackChange]) (Pid1Phase.resume inv mi step)
  | schedule id => exact carry (by simp [e,stackChange]) (Pid1Phase.schedule inv mi step)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal id => exact (Pid1Phase.reapExternal inv mi step).elim
  | trigger file a => exact (Pid1Phase.trigger inv mi step).elim
  | network id event =>
    apply carry (by simp [e,stackChange])
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
    have task := congrArg (fun x : KernelState => x.external.task? pid1) view
    have cpu := congrArg (fun x : KernelState => x.external.current) view
    have context := congrArg Machine.ThreadContext.capture view
    exact Coverage.CtxFrame.of_same task cpu context

/-- Carry a known site along this specific reached suffix, until its next
marker. Each instruction uses the invariant archived at that very source. -/
theorem site_control_along {allowed : List CallFrame → BitVec 64 → Prop}
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (runStep : ∀ {h s w i u es}, Invariant installed h s w → SiteControl allowed h s →
      Control.selected s → Engine.step P s (.run i) = .next u es → enterSite u = none →
      SiteControl allowed (h ++ [⟨s,.run i,u,es⟩]) u)
    {pre a edges last w} (inv : Invariant installed (pre ++ edges) last w)
    (path : DispatcherPath a edges last) (start : SiteControl allowed pre a)
    (clear : ∀ e ∈ edges, enterSite e.after = none) : SiteControl allowed (pre ++ edges) last := by
  induction path generalizing pre with
  | nil => simpa using start
  | @cons s d u es tail last step _ rest ih =>
    let e := Edge.mk s d u es
    obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [e])
    have source : Invariant installed pre s v := by simpa [e] using archive
    have next : SiteControl allowed (pre ++ [e]) u := site_control_next source (machine source) start step
      (fun i eq live => by cases eq; exact runStep source start live step (clear _ List.mem_cons_self))
    simpa [e] using ih (pre := pre ++ [e]) (by simpa [e] using inv) next
      (fun x mem => clear _ (List.mem_cons_of_mem _ mem))

/-- Reconstruct a site's control region from its entry markers and its
selected instruction rows. Kernel decisions carry the same return stack
and resume only contexts held before the decision. -/
theorem site_control_of_rows {site : Site} (off : site ≠ .boot)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    {allowed : List CallFrame → BitVec 64 → Prop}
    (mark : ∀ {h s w}, Invariant installed h s w → enterSite s = some site → SiteControl allowed h s)
    (row : ∀ {h s w i u es}, Invariant installed h s w → siteAt h s = site → SiteControl allowed h s →
      Control.selected s → Engine.step P s (.run i) = .next u es → enterSite u = none →
      SiteControl allowed (h ++ [⟨s,.run i,u,es⟩]) u)
    {h s w} (inv : Invariant installed h s w) (owner : siteAt h s = site) : SiteControl allowed h s := by
  induction inv.reached generalizing w with
  | @boot b s ok loaded =>
    cases entered : enterSite s with
    | none => exact (off (by simpa [siteAt,entered] using owner.symm)).elim
    | some name =>
      cases (by simpa [siteAt,entered] using owner : name = site)
      exact mark inv entered
  | @snoc h s d u es reached step ih =>
    let e := Edge.mk s d u es
    cases entered : enterSite u with
    | some name =>
      cases (by simpa [siteAt,entered] using owner : name = site)
      exact mark inv entered
    | none =>
      have before : siteAt h s = site := by simpa [siteAt,entered,List.foldl_append] using owner
      obtain ⟨v,arch⟩ := inv.prefix h.length e (by simp [e])
      have source : Invariant installed h s v := by simpa [e] using arch
      have old := ih source before
      have mi := machine source
      exact site_control_next source mi old step (fun i eq selected => by
        cases eq
        exact row source before old selected step entered)


end ProvableZdr.Gate.Contracts.Wire
