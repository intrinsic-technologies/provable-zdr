import ProvableZdr.Gate.Proof.Machine.Quiet.RestWrite
import ProvableZdr.Gate.Contracts.Wire.WritePendingPath
import ProvableZdr.Gate.Contracts.Wire.WriteReplyExcludes
import ProvableZdr.Gate.Contracts.Wire.WriteFirstPost
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchInChildReads
import ProvableZdr.Gate.Proof.Machine.ParentFrame

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire

/-- The pending call's own history supplies the peer frames and saved register
facts needed to classify the first reply to a measured session write. -/
theorem write_effect_reply {h s w a u es c}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (hist : h ≠ [])
    (step : Engine.step P s (.reply a) = .next u es) (quiet : NoEmission h s (.reply a) u es)
    (call : (Edge.mk s (.reply a) u es).call = some c) (pid : c.tid = pid1)
    (writes : (siteAt h s).writes) (nr : c.nr = 1) : Effect installed h w ⟨s,.reply a,u,es⟩ w := by
  obtain ⟨pre,issued,old,ch,f,next,b,j,p⟩ := (inv.endpoint.refined.wire hist).sending _ _ _ c writes call pid nr
  have path : Nonempty (ReadyWritePath h pre issued) := by
    apply first_write_path_at (X := SourceFacts) inv src.machine p call pid nr
      (fun split => src.earlier split) (fun _ facts => facts.machine)
    · intro g v e ctx f prior facts accepted _ seen idle
      have mi := facts.machine
      have pk := facts.extra.prefixData mi
      have iso := facts.extra.parentIsolation
      exact childStepParentFrame_of_isolation f prior mi pk facts.extra.noKvmDevice iso accepted seen idle
        (fun _ _ _ _ _ _ read => KernelFrame.HandlerReadOn.of_io_mmap_exec_exit prior mi pk read
          (iso.readonly _) (Sub.ParkedPid1.switchIn_childReads prior facts read))
    · intro entry before issue delay span
      obtain ⟨_,prev⟩ := inv.prefix before.length issue (by simp [span.split])
      exact span.issuedSaved (by simpa [span.split] using prev) (src.earlier span.split).machine
    · intro g z cursor ans v events entry prior facts mi accepted
      exact write_reply_excludes_pending_steps prior mi (facts.child prior) accepted
    · intro g z cursor tid ans v events entry prior facts mi accepted after
      obtain ⟨res,ran,rfl⟩ := Resume.resume_cases accepted
      exact (Pid1Phase.resume_kept prior mi ran).1.selected after.1
  obtain ⟨path⟩ := path
  exact write_effect_of_outcome inv p step quiet call pid nr
    (first_write_reply_outcome inv src.machine p path step call pid nr)

/-- Every quiet PID-1 session write retains the cursor, both at its first
reply and when the blocked send retries. -/
theorem write_effect {h s w d u es c}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (hist : h ≠ [])
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (writes : (siteAt h s).writes) (nr : c.nr = 1) : Effect installed h w ⟨s,d,u,es⟩ w := by
  cases d with
  | reply a => exact write_effect_reply inv src hist step quiet call pid writes nr
  | resume tid a =>
    have eq := (Contracts.Attempt.call_resume rfl call).1.symm.trans pid
    subst tid
    exact write_effect_resume inv src hist step quiet call pid writes nr
  | _ => cases call

end ProvableZdr.Gate.Proof.QuietRest
