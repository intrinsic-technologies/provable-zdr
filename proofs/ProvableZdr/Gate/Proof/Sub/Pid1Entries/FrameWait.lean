import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Contracts.Wire

/-- A blocked session read retains the scalar iterator created by its first reply. -/
def Waits (h : List Edge) (s : KernelState) : Prop := ∀ {t entry wait}, siteAt h s = .readFrame →
  s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
  CheckedReadWait (Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)) wait

theorem waits_boot {b s} (loaded : sBoot installed gateElf b = some s) : Waits [] s := by
  intro t entry wait _ found phase _
  obtain ⟨_, lookup, user⟩ := (boot_pid1_process loaded).2
  cases Option.some.inj (lookup.symm.trans found)
  rw [phase] at user
  contradiction

private theorem passive {h s w d u es t entry wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (site : siteAt h s = .readFrame) (walk : Walk h s) (sk : Skel h s)
    (step : Engine.step P s d = .next u es) (found : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (zero : Engine.syscallNumber entry.context = 0)
    (missed : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 0) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  have other (actor : (∃ a, d = .reply a ∧ s.external.current ≠ some pid1) ∨
      (∃ id a, d = .resume id a ∧ id ≠ pid1)) (frame : Coverage.CtxFrame s u) :
      ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
    obtain ⟨prior, atPrior, holds⟩ := carried_before_block frame found phase
    have callers := sk.siteSaved site prior entry atPrior holds
    obtain ⟨hdr, bdy⟩ := walk.carried prior entry atPrior holds
    have empty : outstandingChild h = none := by
      rcases callers with hd | bd
      · obtain ⟨_, _, _, trail, _⟩ := hdr hd
        exact trail.noChild
      · obtain ⟨_, _, _, trail, _⟩ := bdy bd
        exact trail.noChild
    exact read_wait_child_call inv mi actor step found phase (fun child => (child empty).elim)
  cases d with
  | run i => exact Coverage.WaitsKept.run mi step _ _ _ ⟨_,found,phase⟩
  | schedule tid => exact (ScheduleRows.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).waits _ _ _ ⟨_,found,phase⟩
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
    have same := congrArg (fun k : KernelState => k.external.task? pid1) view
    exact ⟨t,same ▸ found,phase⟩
  | trigger file ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | reply a =>
    by_cases current : s.external.current = some pid1
    · obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_reply mi current (Pid1Phase.reply inv mi step)
        found phase zero
      exact (missed c call parent nr).elim
    · exact other (.inl ⟨a,rfl,current⟩) (Pid1Phase.reply inv mi step)
  | resume id a =>
    by_cases who : id = pid1
    · subst id
      obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_resume (Pid1Phase.resume inv mi step) step
        found phase zero
      exact (missed c call parent nr).elim
    · exact other (.inr ⟨id,a,rfl,who⟩) (Pid1Phase.resume inv mi step)


theorem waits_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (walk : Walk h s) (sk : Skel h s) (old : Waits h s) (step : Engine.step P s d = .next u es) :
    Waits (h ++ [⟨s,d,u,es⟩]) u := by
  let e := Edge.mk s d u es
  intro t entry wait site found phase zero
  have clear : enterSite u = none := by simp [enterSite,found,phase,Task.Phase.isUser]
  have before : siteAt h s = .readFrame := by
    simpa [siteAt,clear,List.foldl_append] using site
  by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
  · obtain ⟨c,call,pid,nr⟩ := observed
    cases d with
    | reply a => exact read_reply_block_iterator inv before step call pid nr found phase
    | resume tid a =>
      obtain ⟨who,prior,en,oldWait,lookup,blocked,num,_,_⟩ := Contracts.Attempt.call_resume rfl call
      cases who.symm.trans pid
      have read : Engine.syscallNumber en.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
      have first := old before lookup blocked read
      obtain ⟨rfl,rfl⟩ := read_reblock_iterator inv mi before step call pid nr lookup blocked
        read first readWaitDescriptorRetained_of_fds found phase
      exact first
    | _ => cases call
  · obtain ⟨_,lookup,blocked⟩ := passive inv mi before walk sk step found phase zero
      (fun c got who nr => observed ⟨c,got,who,nr⟩)
    exact old before lookup blocked zero

end ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
