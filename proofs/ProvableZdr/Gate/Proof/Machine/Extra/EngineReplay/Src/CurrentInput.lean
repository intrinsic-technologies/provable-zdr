import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TransferWait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineInput

/-! # The recorded engine's resources at the current source

`recordedExitIngressOfStep` walks the archive from the recorded exec to the first exit row. The
same walk, run to the end of the history, gives the engine's image and input descriptor at every
current source at which the engine's task exists. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem lastAfter {h : List Edge} {j : KernelState} (reach : Reached installed h j) {e : Edge}
    (last : h.getLast? = some e) : e.after = j := by
  cases reach with
  | boot => simp at last
  | snoc prior step =>
    rw [List.getLast?_concat] at last
    cases last
    rfl

/-- The image, input descriptor and wait facts of the recorded engine at the current source. -/
theorem recordedResourcesAtCurrent (advance : RecordedResourceStep) {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : j.external.task? run.tid = some t) :
    RecordedResources j run.tid run.source := by
  obtain ⟨x,atExec,_,eq⟩ := exec_of_projection rec.projection rec.started
  let n := projectionExecIndex (history h) q run.tid
  change h[n]? = some x at atExec
  have input := recordExecInput inv src rec
  have clean := recordedExecWait inv src rec
  have first : RecordedResources joint run.tid run.source := by
    refine ⟨fun _ _ _ => input,?_⟩
    intro b wk row ph _
    have free := clean _ row
    exact ⟨input.image,input.stdin,by simpa only [ph,WaitFreePhase] using free⟩
  have walk (m : Nat) : ∀ y, h[n+m]? = some y → RecordedResources y.after run.tid run.source := by
    induction m with
    | zero =>
      intro y hit
      rw [Nat.add_zero,atExec] at hit
      cases hit
      exact eq ▸ first
    | succ m ih =>
      intro y hit
      change h[n+m+1]? = some y at hit
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
      have prior : n+m < h.length := by omega
      let z := h[n+m]
      have atZ : h[n+m]? = some z := List.getElem?_eq_getElem prior
      have adjacent := ExecPipes.reached_adjacent inv.reached atZ hit
      obtain ⟨v,inv0⟩ := inv.prefix (n+m+1) y hit
      have split := (List.take_append_drop (n+m+1) h).symm
      rw [List.drop_eq_getElem_cons lt,(List.getElem?_eq_some_iff.mp hit).2] at split
      obtain ⟨active,present⟩ := liveAfterRecordedExec inv src rec cur found (show n < n+m+1 by omega) hit
      apply advance inv0 (Sub.Pid1FdSources.src_at src split) input.image.1 active present
        (Cleanup.reached_member_step inv.reached (List.mem_of_getElem? hit))
      simpa only [adjacent] using ih z atZ
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atExec
  have top : h.length - 1 < h.length := by omega
  have pos : h[n + (h.length - 1 - n)]? = some h[h.length - 1] := by
    rw [show n + (h.length - 1 - n) = h.length - 1 by omega]
    exact List.getElem?_eq_getElem top
  have fin : h[h.length - 1].after = j :=
    lastAfter inv.reached (by rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem top)
  simpa only [fin] using walk _ _ pos

/-- Descriptor 0 of the live recorded engine names its input pipe at the current source. -/
theorem stdinAtCurrent (safe : Llama2c.PrefixConfined engineElf) {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : j.external.task? run.tid = some t)
    (live : t.exitWork = none) :
    ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target = .pipe run.source :=
  ((recordedResourcesAtCurrent
    (recordedResourceStepOfReply safe (pendingReplyOfTransferExitWait transferExitWait))
    inv src rec cur found).live t found live).stdin

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
