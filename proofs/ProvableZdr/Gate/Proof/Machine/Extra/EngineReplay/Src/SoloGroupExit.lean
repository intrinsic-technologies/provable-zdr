import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupIO

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem soloPendingGroupLive {loaded tid ports past s u es nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloFacts tid s.external) (groupLive : SoloGroupLive tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es)
    (live : Ladder.exitStatus? es = none) : SoloGroupLive tid u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRawG tid s.external := ⟨⟨h,files.nonSocket⟩,groupLive⟩
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
      ProvableZdr.Gate.Proof.Extra.EngineReplay.soloNumbers) ok with read | write | rfl | number
  · obtain ⟨after,shape⟩ := SoloIO.readReply base.1 files call.selected read ran
    exact soloCompleteTransferG after (SoloIOGroup.readReplyG groupLive files call.selected read ran) shape ordinary
      (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,shape⟩ := SoloIO.writeReply safe hist before base.1 ordinary call.selected write ran
    exact soloCompleteTransferG after (SoloIOGroup.writeReplyG safe hist before base ordinary call.selected write ran)
      shape ordinary (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,exits⟩ := soloExitGroupG base ordinary ran
    rw [(completeSyscall_exits exits done_).1]
    exact after.2
  · have rawFacts : SoloRawG tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
      rcases number with rfl | rfl | rfl | ⟨rfl,option⟩ | basic
      · exact soloOpenG base ran
      · exact soloCloseG base ran
      · exact soloIoctlG base files call.selected ran
      · exact soloArchG base call option ran
      · exact soloBasicReplyG base basic ran
    obtain ⟨after,v,returns⟩ := rawFacts
    exact soloCompleteReturnG ordinary after.1.1 after.2
      (fun c => SoloNonSocket.terminal after.1.2 (TaskAt.lookup c.toTaskAt)) returns live done_

/-- The reply obligation of `soloGroupLiveOfReplies` holds. -/
theorem soloGroupReplies : SoloGroupReplies := by
  intro loaded tid ports pre s ans u es call r safe ordinary hist prior facts groupLive ok _ ran done_ step live
  exact soloPendingGroupLive safe hist prior facts groupLive ordinary call ok ran done_ step live

theorem soloGroupExitNone_atPrefix {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (history : AdmittedEdges loaded past s)
    (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    {t : Task} (found : s.external.task? run.tid = some t) (user : t.phase = .user) :
    ∀ p, s.external.process? run.tid.toProcessId = some p → p.groupExit = none :=
  soloGroupLiveOfReplies soloGroupReplies launch safe history prior t found
    (by simp [Task.exitWork,user])

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
