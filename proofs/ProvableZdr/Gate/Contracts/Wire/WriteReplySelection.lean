import ProvableZdr.Gate.Contracts.Wire.WriteFirstReply
import ProvableZdr.Gate.Proof.Machine.ChildHandlers

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

private theorem pending_before_replied {k u tid entry} (keep : ChildReplied k u)
    (pending : SelectedPending u tid entry) : SelectedPending k tid entry := by
  obtain ⟨cpu,t,found,phase⟩ := pending
  obtain ⟨old,lookup,_,_,calls,_⟩ := keep.tasks tid t found
  obtain ⟨prev,selected⟩ := calls _ phase
  exact ⟨selected cpu,old,lookup,prev⟩

/-- No reply ends with a selected pending call. The handler premises are the
existing child-field effects, which provide default delivery and the permitted
return forms. The starting-thread case follows the clone handler directly. -/
theorem reply_clears_selected_pending {s u : KernelState} {answers es}
    (quiet : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (noNotify : s.external.notifyingChild = none) (ready : Files.DeliveryReady s.external)
    (handler : ∀ {t r} (c : KernelData.PendingSyscall s.external t),
      s.external.pendingSyscall? t = some c → Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
        (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r → ReplyEffect s r)
    (exitStep : ∀ {t task work r}, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exiting work → Syscalls.runOutcome s.external answers (Syscalls.advanceExit work)
        (Engine.cpuInfo P) = .ok r → ReplyEffect s r)
    (execStep : ∀ {t task r}, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exec → Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r →
      ReplyEffect s r)
    (step : Engine.step P s (.reply answers) = .next u es) {tid entry} :
    ¬ SelectedPending u.external tid entry := by
  intro pending
  rcases reply_cases quiet step with ⟨_,_,got,_⟩ | ⟨t,cur,handled | exiting | executing | starting⟩
  · simp [KernelData.notifyParent,noNotify] at got
  · obtain ⟨c,r,found,run,done_⟩ := handled
    have facts := handler c found run
    exact complete_clears_selected_pending facts.ready facts.kept done_ pending
  · obtain ⟨task,work,r,found,phase,run,done_⟩ := exiting
    have facts := exitStep cur found phase run
    exact complete_clears_selected_pending facts.ready facts.kept done_ pending
  · obtain ⟨task,r,found,phase,run,done_⟩ := executing
    have facts := execStep cur found phase run
    exact complete_clears_selected_pending facts.ready facts.kept done_ pending
  · obtain ⟨task,ctx,addr,r,found,phase,run,delivered⟩ := starting
    obtain ⟨rows,live⟩ := (Walk.run_action (Walk.cloneStart addr) run).started t
    have back := pending_before_replied (ChildKept.default_delivery (live ready) delivered).replied pending
    obtain ⟨prev,previous,lookup,old⟩ := pending_before_replied rows back
    cases Option.some.inj (prev.symm.trans cur)
    cases Option.some.inj (lookup.symm.trans found)
    rw [phase] at old
    cases old

end ProvableZdr.Gate.Contracts.Wire
