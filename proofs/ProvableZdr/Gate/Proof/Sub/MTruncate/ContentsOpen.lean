import ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TruncateReply
import ProvableZdr.Gate.Proof.Files.Reply

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Extra.KernelStop.IoFrames

theorem created {fs : FileSystem} (old : ModelContents fs) (parent name md file) :
    ModelContents (fs.createRegular parent name md file) := by
  by_cases same : file = 7
  · subst file
    exact .inr ⟨0, {}, by simp [FileSystem.createRegular, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?]⟩
  · exact old.of_row (Inode.create fs parent name md file 7 (Ne.symm same)).2

theorem openEffect {k : KernelData} {rs req} (old : ModelContents k.fileSystem)
    (choice : Open.Choice k rs req) : ModelContents (Open.effect k rs req choice).kernel.fileSystem := by
  cases choice with
  | openedExisting _ _ _ file md _ _ _ next got =>
    obtain ⟨rfl, _⟩ := Opens.opened_source got
    simp only [Open.effect, Files.truncate_on_open_eq]
    split <;> try exact old
    unfold KernelData.truncateFile
    split <;> first | exact old | exact old.truncate _
  | created => exact old.created _ _ _ _
  | failed err why =>
    cases why <;> try exact old
    case createdAfterLookup => exact old.created _ _ _ _
    case truncation st => cases st <;> first | exact old | exact old.truncate _

theorem openReply {h s w u es answers c} (inv : Invariant installed h s w)
    (old : ModelContents s.external.fileSystem) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1) (nr : c.nr = 2) :
    ModelContents u.external.fileSystem := by
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call parent
  rw [nr] at ran
  obtain ⟨tasks, _, _, out⟩ := Files.open_dispatch_tables ran
  obtain ⟨inner, rs, choice, start, effect⟩ := Files.open_dispatch_effect ran
  have quiet := Files.quiet_complete_frame out (fun _ found =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using found)) done_
  rw [quiet.filesystem, effect]
  exact openEffect (start ▸ old) choice

end ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
