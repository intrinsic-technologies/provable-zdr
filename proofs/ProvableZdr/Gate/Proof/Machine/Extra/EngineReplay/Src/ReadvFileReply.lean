import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers
import ProvableZdr.Gate.TraceProofs.PrefixReplies

/-! # The engine's `readv` of the model or the tokenizer

`readvFileReply` replays the regular-file scatter of an imported iovec array from its concrete
pre-call resources (`ReadvFileInputs`), as `readFileReply` does for `read`. The cursor and the
open-description frames follow from the parser's own transfer choice. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- Copy (`LinuxUserProofs.EngineProjection.copy_cursor`, private), over a whole scatter: with
read-only private file mappings, a scatter keeps the allocation cursor. -/
private theorem scatterCursor {t sp} (files : PrivateFilesReadOnly sp) {buffers : List Iovec} :
    ∀ {k u : KernelData} {bytes : List UInt8}, k.currentTask? = some t → k.space? t.space = some sp →
      writeIovecBytes k buffers bytes = some u → u.backing.nextPage = k.backing.nextPage := by
  induction buffers with
  | nil => intro k u bytes _ _ copied; cases copied; rfl
  | cons buffer rest ih =>
    intro k u bytes task space copied
    cases bytes with
    | nil => cases copied; rfl
    | cons b bs =>
      simp only [writeIovecBytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at copied
      obtain ⟨mid,first,tail⟩ := copied
      rw [files.copyToUser task space,Option.map_eq_some_iff] at first
      obtain ⟨written,stored,rfl⟩ := first
      exact (ih (k := {k with backing := written}) task space tail).trans (VM.writeBytes_nextPage stored)

private theorem scatterChoiceCursor {k} (site : VectorReadSite k) {t} (files : PrivateFilesReadOnly site.file.space)
    (task : k.currentTask? = some t) (space : k.space? t.space = some site.file.space) (c : ReadChoiceView) {u}
    (copied : site.scatter c = some u) : k.backing.nextPage ≤ u.backing.nextPage := by
  cases c with
  | failed =>
    simp only [VectorReadSite.scatter,Option.some.injEq] at copied
    subst copied; exact Nat.le_refl _
  | transferred n =>
    simp only [VectorReadSite.scatter] at copied
    exact Nat.le_of_eq (scatterCursor files task space copied).symm
  | stopped n =>
    simp only [VectorReadSite.scatter] at copied
    exact Nat.le_of_eq (scatterCursor files task space copied).symm

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
