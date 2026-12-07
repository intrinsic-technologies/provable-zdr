import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio

theorem mapEnd {l ds point mid dest p x} (seg : ChatSlice l ds point mid p x)
    (f : ∀ {q y}, mid q y → dest q y) : ChatSlice l ds point dest p x := by
  obtain ⟨live, atStart, step⟩ := seg
  exact ⟨live, atStart, fun h => ⟨(step h).1, fun stop go eff => ((step h).2 stop go eff).imp_right f⟩⟩

theorem guideCycle {l ds H t p x} (pureLocal : ChatPureLocal) (print : GuidePrint l ds)
    (read : Fgets l ds) (trim : Trim l ds) (start : Start l ds t p x) :
    Leg l ds H (Trimmed l ds t) p x := by
  have cap := Nat.le_trans start.1.visits (Nat.le_of_lt start.1.pos)
  apply bind (covered (print start) cap pureLocal)
  rintro q y ⟨g, gate⟩
  exact bind (covered (read gate) cap pureLocal) (fun result => covered (trim result) cap pureLocal)

theorem promptStage {l ds H} (again : Bool) (pureLocal : ChatPureLocal)
    (admits : Admission l ds H) (system : NextUser l ds) (print : GuidePrint l ds)
    (read : Fgets l ds) (trim : Trim l ds) (render : Render l ds H) :
    StageSlice l ds H (if again then .again else .first) := by
  intro p x src
  obtain ⟨t, kind, origin⟩ := originOfStage (again := again) src
  have start := admits origin
  apply stageEnd (s := .encode)
  have userCycle {u : Turn} {q y} (user : u.site ≠ Guide.Site.system) (s : Start l ds u q y) :
      Leg l ds H (StageAt l ds H .encode) q y := by
    exact bind (guideCycle pureLocal print read trim s) (fun done_ =>
      mapEnd (covered (render user done_) (Nat.le_trans s.1.visits (Nat.le_of_lt s.1.pos)) pureLocal)
        Encoded.stage)
  cases again with
  | true => exact userCycle (by rw [kind]; decide) start
  | false =>
    refine bind (guideCycle pureLocal print read trim start) (fun done_ =>
      bind (covered (system kind done_) (Nat.le_trans start.1.visits (Nat.le_of_lt start.1.pos)) pureLocal) ?_)
    rintro q y ⟨u, first, _, _, _, _, s⟩
    exact userCycle (by rw [first]; decide) s

theorem assistantStage {l ds H} (pureLocal : ChatPureLocal) (say : AssistantPrint l ds H)
    (select_ : SelectCount l ds H) : StageSlice l ds H .assistant := by
  rintro p x ⟨tokens, pos, again, v, m, J, phase, epoch, user, short, zero, entry, mem, spent, run, cut⟩
  obtain ⟨visits, le, paid, slot⟩ := cut.paid
  let t : Visit := ⟨tokens, pos, J, visits⟩
  have cap : visits ≤ 512 := by omega
  exact stageEnd (bind
    (covered (say (t := t) short le zero entry mem spent run ⟨cut.toChatCheckpoint, paid, slot⟩) cap pureLocal)
    (fun count => covered (select_ count) cap pureLocal))

theorem positionStage {l ds H} (pureLocal : ChatPureLocal) (model : Model l ds H)
    (output : PositionOutput l ds H) : StageSlice l ds H .position := by
  rintro p x ⟨tokens, site, pos, fresh, v, m, J, phase, epoch, user, short, entry, mem, spent, run, cut⟩
  obtain ⟨visits, le, paid, slot⟩ := cut.paid
  let t : Selection := ⟨⟨tokens, pos, J, visits⟩, site, fresh, v, m⟩
  have src : SelectedAt l ds H t p x := ⟨phase, epoch, user, short, le, entry, mem, spent, run,
    ⟨cut.toChatCheckpoint, paid, slot⟩⟩
  have cap : visits ≤ 512 := by omega
  exact stageEnd (bind (covered (model src) cap pureLocal) (fun sampled => covered (output sampled) cap pureLocal))

theorem finishStage {l ds H} (pureLocal : ChatPureLocal) (newline : FinalPrint l ds H)
    (tail : TailDispatch l ds H) : StageSlice l ds H .finish := by
  rintro p x ⟨tokens, v, m, J, phase, epoch, user, state, mem, run, cut⟩
  obtain ⟨visits, le, paid, slot⟩ := cut.paid
  let t : Visit := ⟨tokens, 512, J, visits⟩
  exact bind (covered (newline (t := t) rfl le state mem run ⟨cut.toChatCheckpoint, paid, slot⟩) le pureLocal)
    (fun last => tail last)

end ProvableZdr.Llama2c.Parts.Chat.NativePrompt
