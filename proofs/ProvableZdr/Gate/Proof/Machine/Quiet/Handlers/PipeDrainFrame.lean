import ProvableZdr.Gate.Contracts.Launch.ExecPipes
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeDrainResume
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkHeldSrc
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames ReadTail

private theorem present {s : KernelState} {id : PipeId} (usable : Extra.KernelStop.usableFiles s.external)
    (held : ExecPipes.Pid1HoldsPipe s id) : s.external.pipe? id ≠ none := by
  obtain ⟨fd, file, desc, target⟩ := held
  unfold descriptorFile? at desc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at desc
  obtain ⟨_, _, _, _, _, _, found⟩ := desc
  exact Option.isSome_iff_ne_none.mp (SinkHeld.pipe_of_file usable found target)

private theorem stored_pipes {k u : KernelData} (stored : KernelFrame.Stored k u) : u.pipes = k.pipes := by
  have eq := congrArg KernelData.pipes stored.fields
  exact eq

theorem reply_witness {h s u w answers es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (valid : PipeBuffersValid s.external) (step : Engine.step P s (.reply answers) = .next u es)
    (id : PipeId) (nonempty : pbytes s.external id ≠ []) (empty : pbytes u.external id = [])
    (live : u.external.pipe? id ≠ none) : Witness ⟨s, .reply answers, u, es⟩ id := by
  have fails {k : KernelData} (survives : Survives s.external k) (eq : u.external.pipes = k.pipes) : False := by
    apply survives id nonempty (by simpa only [KernelData.pipe?, eq] using live)
    simpa only [pbytes_congr eq] using empty
  cases KernelFrame.reply src.machine step with
  | syscall ref result pending ran finish allowed _ _ _ _ _ _ _ _ _ _ _ stored =>
    obtain ⟨c, seen, tid, number, args⟩ := reply_call (e := Edge.mk s (.reply answers) u es) rfl ref.selected pending
    by_cases read : c.nr = 0 ∨ c.nr = 19
    · obtain ⟨file, count, fd, target, reported, pos⟩ := reply inv src seen read step (id := id)
        (fun same => nonempty (same.symm.trans empty))
      exact ⟨c, file, count, seen, read, fd, target, reported, pos⟩
    · apply False.elim (fails (nonread src.machine valid allowed ?_ ran) (stored_pipes stored))
      rwa [← number, ← not_or]
  | exit result current found phase ran finish stage release notify stored =>
    obtain ⟨last, op, kernel⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok ran
    have sub := PipeExit.Rows.advanceExit s.external _ (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P})
      (PipesSub.refl _) op
    exact (fails (of_sub sub) ((stored_pipes stored).trans (congrArg KernelData.pipes kernel))).elim
  | start current found phase ran finish stores noStore started tasks groups stored =>
    obtain ⟨v, growth, edited⟩ := stores.edits
    have equal : u.external.pipes = s.external.pipes := (stored_pipes stored).trans
      ((PipesEq.of_stores edited).trans ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferReply
        ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid.growing) growth))
    exact (nonempty ((pbytes_congr equal id).symm.trans empty)).elim

/-- On a reached edge that empties a pipe still held by PID 1, the caller really consumed bytes from it. -/
theorem step {h s u w d es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (safe : Llama2c.PrefixConfined engineElf) (post : Extra.KernelStop.usableFiles u.external)
    (accepted : Engine.step P s d = .next u es) (id : PipeId) (nonempty : pbytes s.external id ≠ [])
    (empty : pbytes u.external id = []) (held : ExecPipes.Pid1HoldsPipe u id) :
    Witness ⟨s,d,u,es⟩ id := by
  have live := present post held
  have valid := PipeBuffersValid.of_source inv src
  have unchanged (eq : u.external.pipes = s.external.pipes) : False := nonempty ((pbytes_congr eq id).symm.trans empty)
  cases d with
  | reply answers => exact reply_witness inv src valid accepted id nonempty empty live
  | resume tid answers => exact resume_witness safe src valid accepted id nonempty empty live
  | run i => exact (unchanged (SinkRun.run_pipes src.machine accepted)).elim
  | schedule tid => exact (unchanged (SinkRun.schedule_pipes src.machine accepted)).elim
  | network _ _ => exact (unchanged (Quiet.network_frame accepted).2).elim
  | trigger _ _ => exact (unchanged (Quiet.trigger_frame accepted).2).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (unchanged (Quiet.reapExternal_frame accepted).2.1).elim

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
