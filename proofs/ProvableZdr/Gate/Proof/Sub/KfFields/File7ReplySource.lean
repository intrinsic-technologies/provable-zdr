import ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplyOpen
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EffectFiles
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedMmaps
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedCpu
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MemoryInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source

/-! # `Fields.File7` after a reply, from the source facts

`file7_reply_of_source` gives `Files.File7 u` from `file7_reply_of_inode` (`File7ReplyAssembly`)
and `InodeAt u`. `inodeAt_reply` cases on the reply:
* a pending call outside rows 1, 2, 9 and 20 (or no pending call): The `replyFiles`
  keeps the inodes (`Files.InodeFrame`), and `inodeAt_of_frame` carries the inode part;
* a row-1/2/9/20 reply that is a spec `ModelWriter`: PID 1's `open` of `/m` (`inodeAt_open`) or
  a `write` through an inode-7 description (`inodeAt_write_file7`);
* any other row-1/2/9/20 reply: the premise `OtherWriterEffects` keeps the
  inodes.
The seal at the source is `Quiet.sealed_source_final`, the edge's `permitted` clause is
`permitted_of_sources` on the archived descriptors, so no name of `Machine/Invariant.lean` is used. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof

/-- Premise (using the `FileEffect` form of
`Quiet.Handlers.OtherWriterReplies`, which `otherWriterReplies_of` proves through
`reply_files … : FileEffect s.external u.external` without reading `MachineInv u`): a reply to
`write`, `open`, `mmap` or `writev` that is not a spec `ModelWriter` keeps the inodes. -/
def OtherWriterEffects : Prop :=
  ∀ {h s w u es answers tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → s.external.current = some tid →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c) →
    ¬ ModelWriter ⟨s, .reply answers, u, es⟩ → Quiet.Retry.FileEffect s.external u.external

/-- A reply edge's call is the current task's pending call. -/
private theorem reply_call_fields {s u : KernelState} {answers es tid}
    {call : KernelData.PendingSyscall s.external tid}
    (hc : s.external.current = some tid) (pending : s.external.pendingSyscall? tid = some call) {c : Call}
    (hit : (Edge.mk s (.reply answers) u es).call = some c) :
    c.tid = tid ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
      c.args = Engine.syscallArguments call.entry.context := by
  obtain ⟨ct, cnr, cargs, cres⟩ := c
  obtain ⟨ref, pend, nr, args, _⟩ := Contracts.Attempt.call_reply rfl hit
  dsimp only at ref pend nr args ⊢
  obtain ⟨sel, _, _⟩ := pendingSyscall_lookup ref
  have same : ct = tid := Option.some.inj (sel.symm.trans hc)
  subst same
  obtain rfl := Option.some.inj (pend.symm.trans pending)
  exact ⟨rfl, nr, args⟩

/-- The inode part after a reply, from the source facts. -/
theorem inodeAt_reply (handlers : Quiet.CatalogHandlerFrames) (other : OtherWriterEffects)
    {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) : InodeAt u.external := by
  have mi := src.machine
  have sealed := Quiet.sealed_source_final handlers Quiet.Handlers.sealedFileRows inv src
  have permitted := permitted_of_sources (d := .reply answers) inv src.extra.replay mi (MachineInv.callSites inv mi)
    (Sub.ChildSetup.ReplyOther.writesAt inv src) (fun _ _ eq => nomatch eq) step
  have ofEffect : Quiet.Retry.FileEffect s.external u.external → InodeAt u.external := fun eff =>
    have kept := eff sealed mi.pid1.noKvm
    inodeAt_of_frame mi.file7 kept.1 kept.2.1
  by_cases row : ∃ tid call, s.external.current = some tid ∧
      s.external.pendingSyscall? tid = some call ∧
      (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20]
  · obtain ⟨tid, call, hc, pending, nr⟩ := row
    by_cases writer : ModelWriter ⟨s, .reply answers, u, es⟩
    · obtain ⟨c, hit, _, model⟩ := writer
      obtain ⟨ctid, cnr, cargs⟩ := reply_call_fields hc pending hit
      rcases model with ⟨two, _⟩ | ⟨one, f, file, target⟩
      · exact inodeAt_open src call pending (cnr.symm.trans two) step
      · refine inodeAt_write_file7 src call pending (by rw [← cnr, one]; simp) ⟨f, ?_, target⟩ step
        rw [← cargs, ← ctid]
        exact file
    · exact ofEffect (other call inv src hc pending nr step permitted writer)
  · obtain ⟨_, procs⟩ := mi.procs
    have facts : ∀ tid call, s.external.current = some tid → s.external.pendingSyscall? tid = some call →
        (Engine.syscallNumber call.entry.context).toNat ∈ Quiet.permittedNumbers ∧
          (Engine.syscallNumber call.entry.context).toNat ∉ [1, 2, 9, 20] := by
      intro tid call hc pending
      obtain ⟨c, hit⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
        simp [Edge.call, hc, pending]
      have nr : c.nr = (Engine.syscallNumber call.entry.context).toNat := by
        simp [Edge.call, hc, pending] at hit; rw [← hit]
      exact ⟨nr ▸ Quiet.permitted_mem (permitted c hit), fun four => row ⟨tid, call, hc, pending, four⟩⟩
    exact ofEffect (Sub.ChildAssembly.EffectFilesProof.replyFiles Quiet.Handlers.memoryInodes
      Quiet.cpuInodes handlers step procs.noNotification (Quiet.handlerAlive inv src) facts)

/-- `Files.File7` after a reply, from the source facts. -/
theorem file7_reply_of_source (handlers : Quiet.CatalogHandlerFrames) (other : OtherWriterEffects)
    {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) : Files.File7 u.external :=
  file7_reply_of_inode inv src (Sub.Pid1OpenSites.siteFacts inv src) step
    (inodeAt_reply handlers other inv src step)

end ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
