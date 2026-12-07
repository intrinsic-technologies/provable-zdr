import ProvableZdr.Gate.Proof.EngineProjection.ReplyDrains
import ProvableZdr.Gate.Proof.EngineProjection.ReplyLayout
import ProvableZdr.Gate.Proof.EngineProjection.ReplyMappingCalls

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser Extra.EngineReplay

/-- On a device-silent child edge, the observer checks the call and can only change
validity. A valid successor therefore has exactly the previous monitor at the next position. -/
private theorem monitorOfValid {h : List Edge} {s d u es} (frame : ChildFrame ⟨s,d,u,es⟩)
    (turn : engineTurn s d = true) (valid : (monAt installed h).valid = true)
    (next : (monAt installed (h ++ [⟨s,d,u,es⟩])).valid = true) :
    monAt installed (h ++ [⟨s,d,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1} := by
  let e := Edge.mk s d u es
  have out : e.events.filterMap installed.vsock.output = [] := frame.isolated.1
  have ns : installed.nsm.observe e = ([],[]) := nsm_silent frame.isolated.2
  have fold : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (monAt installed (h ++ [e])).valid = true at next
  change monAt installed (h ++ [e]) = _
  rw [fold] at next ⊢
  change (observe installed (monAt installed h) e).valid = true at next
  suffices same : observe installed (monAt installed h) e = monAt installed h by rw [same]
  cases seen : e.call with
  | none => simp [observe,seen,ns,out,Id.run,bind,pure,forIn]
  | some c =>
    have peer := childCaller turn seen
    generalize monAt installed h = a at valid next ⊢
    cases a
    simp only [observe,seen,ns,out,Id.run,bind,pure,List.forIn_nil] at next ⊢
    simp [peer] at next ⊢
    split at next <;> simp_all
    all_goals repeat' first | split at * | simp_all

/-- Every accepted engine reply preserves the measured parent's virtual mappings. -/
theorem replyParentMappings {h s w answers u es} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es) :
    ParentImageMappings s u := by
  let src := inv.sourceFacts
  have pk := src.extra.prefixData src.machine
  apply ParentVmSteps.images inv
  cases KernelFrame.reply src.machine step with
  | syscall call r pending ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored =>
    have chain := syscallMappingSteps src.machine pk call (by simpa [EngineAt,engineTurn,actor,call.selected] using turn) ran
    exact chain.space (by simp only [KernelData.space?,stored.spaces])
  | exit r selected found phase ran done_ _ _ _ stored =>
    obtain ⟨tid,_,_,cur,peer,_⟩ := activeOfTurn inv turn
    cases Option.some.inj (cur.symm.trans selected)
    exact (exitStageMappingSteps src.machine pk peer selected found ran).space (by simp only [KernelData.space?,stored.spaces])
  | start cur found started => exact (src.extra.prefixRest.noStarting _ _ _ _ found started).elim

/-- Arrival at the source cursor once the reply's virtual mappings have been identified. -/
theorem replyArrival_of_mappings {h s w answers u es} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (frame : ChildFrame ⟨s,.reply answers,u,es⟩)
    (valid : (monAt installed (h ++ [⟨s,.reply answers,u,es⟩])).valid = true)
    (edge : EdgeFacts installed ⟨s,.reply answers,u,es⟩) (target : MachineInv u)
    (maps : ParentImageMappings s u) : Cleanup.ArrivalFacts h w ⟨s,.reply answers,u,es⟩ := by
  have src := inv.sourceFacts
  have mon := monitorOfValid frame turn inv.endpoint.monitor valid
  have off := replyParentOff inv src turn step
  have same : QuietRest.SameAttempts (monAt installed h) (monAt installed (h ++ [⟨s,.reply answers,u,es⟩])) := by
    rw [mon]
    exact ⟨rfl,rfl,rfl⟩
  exact {
    record := fun rec => (off rec.1).elim
    serving := fun cur => (off cur).elim
    send := fun cur => (off cur).elim
    paused := fun cur => (off cur).elim
    terminalPause := replyTerminalPause inv src turn step edge mon
    createOpen := fun sel => (off sel.1).elim
    sendPending := by unfold SendPendingCut; rw [mon]; exact inv.endpoint.memory.sendPending
    lowPagesClear := Cut.lowPagesClear_arrival inv src.machine step
    wire := fun _ => replyWire inv src turn step
    attempts := Sub.PhaseWindows.arrival_attempts inv.endpoint.refined.attempts
      (fun _ seen => childCaller turn seen) mon (replyDrains inv src turn step same.2.2)
    machine := replyMachine inv src turn step edge target mon maps
    kill := replyKill inv src turn step target same
    lifetime := replyLifetime inv src turn step }

end ProvableZdr.Gate.Proof.EngineProjectionCases
