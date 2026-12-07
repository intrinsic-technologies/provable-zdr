import ProvableZdr.Gate.Proof.Machine.Quiet.ReplyInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedCpu
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MemoryInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # The replies to rows 1, 2, 9 and 20 that are not PID 1's model-file calls

`FileRowReplies` (`Sub/ChildAssembly/EffectFiles.lean`) asks for `OnlyModelFile` on a
reply to `write`, `open`, `mmap` or `writev`. `Pid1Entries` proves it for PID 1's model-file calls
(`ModelFileCall`: a write through a description of inode 7, or an `open` of `/m`); this file
proves it for every other such reply, which keeps the inodes (`Files.InodeFrame`):

* every seccomp verdict but `allow` keeps them (`replyRow_files`, as the main proof's `replyFiles`);
* an allowed handler keeps them under the facts its caller has (`RowHandlerFiles`): a `write` or
  `writev` whose descriptor is no file, an `open` that neither creates nor truncates, an `mmap`
  that is anonymous or private over a file with no holes. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Retry

/-- A seccomp verdict on a pending call keeps the inodes when its allowed handler does. -/
theorem replyRow_files (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid answers es}
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Engine.replySyscall P s call answers = .next u es)
    (handler : ∀ {result}, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result →
        FileEffect s.external result.kernel) :
    FileEffect s.external u.external := by
  unfold Engine.replySyscall at ran
  dsimp +zetaHave only at ran
  cases verdict : Engine.seccompVerdict s.external call <;> simp only [verdict] at ran
  case allow =>
    split at ran
    · rename_i stop _; cases stop <;> contradiction
    · rename_i result body
      exact (handler body).trans (completeFiles mem cpu ran)
  case returns =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    apply FileEffect.trans _ (deliverFiles mem cpu ran)
    exact .of_tables rfl
  case trap =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    split at ran
    · exact killedEffect mem ran
    · let rax := call.entry.context.get .rax
      cases restart : Syscalls.Errno.restartCode? rax <;>
        simp only [rax] at restart <;> simp only [restart] at ran <;>
        (apply FileEffect.trans _ (trappedEffect mem cpu _ _ _ ran); exact .of_tables rfl)
  case killProcess =>
    split at ran <;> try cases ran
    exact killedEffect mem ran
  case killThread =>
    split at ran <;> cases ran
    exact .of_tables (ExitEffects.beginThread s.external tid call.task (.killed Signal.SIGSYS false) true)

/-- A reply to the current task's pending call keeps the inodes when its allowed handler does. -/
theorem reply_files {s u : KernelState} {tid answers es} (call : KernelData.PendingSyscall s.external tid)
    (hc : s.external.current = some tid) (pending : s.external.pendingSyscall? tid = some call)
    (step : Engine.step P s (.reply answers) = .next u es)
    (handler : ∀ {result}, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result →
        FileEffect s.external result.kernel) :
    FileEffect s.external u.external := by
  have body : Engine.replySyscall P s call answers = .next u es := by
    simpa only [Engine.step, hc, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
      pending] using step
  exact replyRow_files memoryInodes cpuInodes call body handler

/-- The half of `FileRowReplies` (`Sub/ChildAssembly/EffectFiles.lean`):
a reply to `write`, `open`, `mmap` or `writev` that is not one of PID 1's model-file writes
(the spec's `ModelWriter`) keeps the only-model-file clause. The other half is
`Pid1Entries.ModelWriterReplies` (`Sub/Pid1Entries/ModelFileDefs.lean`). -/
def OtherWriterReplies : Prop :=
  ∀ {h s w u es answers tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → MachineInv u → s.external.current = some tid →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c) →
    FilePagesSealed s.external → ¬ ModelWriter ⟨s, .reply answers, u, es⟩ →
    OnlyModelFile ⟨s, .reply answers, u, es⟩

/-- `FileRowReplies` from its two halves, cased on the spec's `ModelWriter`. The first argument
is `Pid1Entries.ModelWriterReplies`, stated here verbatim until its file lands. -/
theorem fileRowReplies_of
    (m : ∀ {h s w u es answers tid} (call : KernelData.PendingSyscall s.external tid),
      Invariant installed h s w → SourceFacts h s → MachineInv u → s.external.current = some tid →
      s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] →
      Engine.step P s (.reply answers) = .next u es →
      (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
        permittedCall installed ⟨s, .reply answers, u, es⟩ c) →
      FilePagesSealed s.external → ModelWriter ⟨s, .reply answers, u, es⟩ →
      OnlyModelFile ⟨s, .reply answers, u, es⟩)
    (o : OtherWriterReplies) :
    ∀ {h s w u es answers tid} (call : KernelData.PendingSyscall s.external tid),
      Invariant installed h s w → SourceFacts h s → MachineInv u → s.external.current = some tid →
      s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] →
      Engine.step P s (.reply answers) = .next u es →
      (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
        permittedCall installed ⟨s, .reply answers, u, es⟩ c) →
      FilePagesSealed s.external → OnlyModelFile ⟨s, .reply answers, u, es⟩ := by
  intro h s w u es answers tid call inv src target hc pending nr step permitted sealed
  by_cases writer : ModelWriter ⟨s, .reply answers, u, es⟩
  · exact m call inv src target hc pending nr step permitted sealed writer
  · exact o call inv src target hc pending nr step permitted sealed writer

end ProvableZdr.Gate.Proof.Quiet.Handlers
