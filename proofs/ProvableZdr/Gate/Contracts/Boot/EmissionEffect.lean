import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A boot edge on the heartbeat channel retains the frame plan even when
its event log contains a stream, a close, or a connect. The pre-attestation
monitor has no active deadline overflow. -/
theorem emission_effect {h s w d u es} (inv : Invariant installed h s w)
    (edge : EdgeFacts installed ⟨s,d,u,es⟩)
    (cuts : MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w)
    (refined : Refinement installed (h ++ [⟨s,d,u,es⟩]) u w)
    (quiet : Cleanup.Pid1SignalsQuiet u.external) (process : Pid1ProcessFacts u.external)
    (noKvm : VM.NoKvm u.external)
    (channels : ChannelFacts installed (h ++ [⟨s,d,u,es⟩]))
    (raw : rawAt installed (h ++ [⟨s,d,u,es⟩]) = rawAt installed h)
    (inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [⟨s,d,u,es⟩])))
    (ns : (installed.nsm.observe ⟨s,d,u,es⟩).1 = [])
    (monitor : observe installed (monAt installed h) ⟨s,d,u,es⟩ = monAt installed h)
    (idle : (monAt installed h).active = none)
    (noClock : ∀ c, (Edge.mk s d u es).call = some c → c.nr ≠ 228) :
    let e := Edge.mk s d u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w := by
  intro e
  have noOld : ¬ OverflowSeen h := by
    intro overflow
    obtain ⟨_,⟨i,q,t,active,_⟩,_⟩ := inv.endpoint.overflow overflow
    rw [idle] at active
    contradiction
  have noNew : ¬ OverflowSeen (h ++ [e]) := by
    rintro ⟨edge,mem,late⟩
    rcases List.mem_append.mp mem with old | last
    · exact noOld ⟨_,old,late⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨c,_,call,_,nr,_⟩ := late
      exact noClock c call nr
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by
    unfold planned; rw [frames]
  have nextMon : monAt installed (h ++ [e]) =
      {monAt installed h with pos := (monAt installed h).pos + 1} := by
    simp only [monAt,Spec.Gate.monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact congrArg (fun a : Monitor => {a with pos := (monAt installed h).pos + 1}) monitor
  refine ⟨⟨edge,⟨cuts,tailSource_quiet inv.endpoint.tail frames raw,channels,?_,?_,
    same_nsm inputs ns inv.endpoint.nsm,edge.after,fun seen => (noNew seen).elim,refined,
    quiet,process,noKvm⟩,inputs.extend,fun seen => (noOld seen).elim,?_,
    inv.index_of_keep plan (.silent plan (by rw [nextMon]))⟩,plan⟩
  · rw [nextMon]; exact inv.endpoint.monitor
  · rw [raw,plan]; exact inv.endpoint.bytes
  · rw [plan]; exact .keep rfl rfl

end ProvableZdr.Gate.Proof.Boot
