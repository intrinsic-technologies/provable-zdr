import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Machine.Quiet.TtySteps
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `effect_edge_files` from the catalog handler frames and the file-changing replies

`effect_edge_files` (`Machine/Invariant.lean`) asks for `OnlyModelFile` on every accepted edge.
Every edge but a reply to `write`, `open`, `mmap` or `writev` keeps the inodes
(`Files.InodeFrame`), which gives the clause (`onlyModelFile_of_inodeFrame`):
* an instruction, a schedule (`runFiles`, `scheduleFiles`), a resume of a gate wait
  (`resumeEffect` with `gateFrames`; `GateWaits` from `MachineInv`), the network, a trigger and
  an external reap (their `EdgeFrame`);
* a reply (`replyFiles`, after `replySealed` of `SealedSteps.lean` with the inode frame kept): an
  exit stage, the end of an exec, a clone start, and every seccomp verdict on a pending call;
  an allowed raw call through its `HandlerTables` when its footprint keeps the files, else it is
  `exit_group` (`ExitEffects.group`, `executeExitGroup`), since a permitted number whose
  footprint may change the files is `1`, `2`, `9`, `20` or `231` (`file_rows`).
The replies to rows 1, 2, 9 and 20 are the premise `FileRowReplies`. The seal at the source
is an argument (`sealed_source_final` supplies it), as are the source facts and the edge's
`permitted` clause, so this file uses no name of `Machine/Invariant.lean`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Retry

/-- Premise (model-file writers, rows 1, 2, 9, 20): a reply
to `write`, `open`, `mmap` or `writev` keeps the only-model-file clause. True: PID 1 creates and
fills the model inode 7 (`Files.CreateReply`, `Files.WeightsReply` and the other `Files/*Reply`
lemmas); every other write targets a pipe, a socket or a tty, every other open creates nothing,
and every `mmap` is anonymous or private (`privateMmaps`). -/
def FileRowReplies : Prop :=
  ∀ {h s w u es answers tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → MachineInv u → s.external.current = some tid →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c) →
    FilePagesSealed s.external → OnlyModelFile ⟨s, .reply answers, u, es⟩

namespace EffectFilesProof

/-- `exit_group`'s catalog body and the driver sweep keep the inodes. -/
theorem executeExitGroup (mem : MemoryInodes) {k nr raw answers cpu result}
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) (exit : nr.toNat = 231) :
    FileEffect k result.kernel := by
  unfold Syscalls.execute at ran
  cases route : catalog.lookup nr with
  | none => rw [route] at ran; contradiction
  | some handler =>
    rw [route] at ran
    obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold withDriverReleaseOnReturn at whole
    obtain ⟨out, mid, body, tail⟩ := run_bind_ok whole
    have h : FileEffect k mid.kernel := by
      obtain rfl : nr = 231 := BitVec.eq_of_toNat_eq exit
      have which : catalog.lookup 231 =
          some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
      obtain rfl := Option.some.inj (route.symm.trans which)
      exact grownEffect mem (fun base => ExitEffects.group base _) body
    dsimp only at tail
    split at tail
    · obtain ⟨cur, ctx, read, release⟩ := run_bind_ok tail
      obtain ⟨rfl, _⟩ := run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := run_bind_ok release
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      intro sealed free
      obtain ⟨frame, sealed, nk⟩ := h sealed free
      have skip := VM.releaseUnheld_run_of_allKvmReferenced cur.space ctx nk.allKvmReferenced
      change Kvm.releaseUnheld cur.space ctx = _ at sweep
      rw [skip] at sweep
      cases sweep
      exact ⟨frame, sealed, nk⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact h

/-- Every seccomp verdict on a pending call outside rows 1, 2, 9, 20 keeps the inodes. -/
theorem syscallFiles (mem : MemoryInodes) (cpu : CpuInodes) (handlers : CatalogHandlerFrames)
    {s u : KernelState} {tid answers es} (call : KernelData.PendingSyscall s.external tid)
    (ran : Engine.replySyscall P s call answers = .next u es)
    (alive : ∀ {result}, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result →
        Alive result.kernel)
    (allowed : (Engine.syscallNumber call.entry.context).toNat ∈ permittedNumbers)
    (notRow : (Engine.syscallNumber call.entry.context).toNat ∉ [1, 2, 9, 20]) :
    FileEffect s.external u.external := by
  unfold Engine.replySyscall at ran
  dsimp +zetaHave only at ran
  cases verdict : Engine.seccompVerdict s.external call <;> simp only [verdict] at ran
  case allow =>
    split at ran
    · rename_i stop _; cases stop <;> contradiction
    · rename_i result body
      have first : FileEffect s.external result.kernel := by
        cases row : (footprint (Engine.syscallNumber call.entry.context).toNat).files
        · intro sealedPages free
          have tables := (handlers.execute body).tables sealedPages free (alive body)
          have nonempty : footprint (Engine.syscallNumber call.entry.context).toNat ≠ {} := by
            intro eq; rw [eq] at row; contradiction
          exact ⟨(tables.files row).1, (tables.files row).2, tables.noKvm nonempty⟩
        · rcases file_rows allowed row with four | exit
          · exact absurd four notRow
          · exact executeExitGroup mem body exit
      exact first.trans (completeFiles mem cpu ran)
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

/-- An exit stage or the end of an exec, then syscall completion. -/
theorem outcomeFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid answers es}
    {body : SysM Outcome}
    (effect : ∀ {last out}, body.run {kernel := s.external, answers, cpu := Engine.cpuInfo P} = .ok (out, last) →
      FileEffect s.external last.kernel)
    (step : (match Syscalls.runOutcome s.external answers body (Engine.cpuInfo P) with
      | .ok r => Engine.completeSyscall P s tid r
      | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u es) :
    FileEffect s.external u.external := by
  cases h : Syscalls.runOutcome s.external answers body (Engine.cpuInfo P) with
  | error stop => rw [h] at step; cases stop <;> contradiction
  | ok r =>
    rw [h] at step
    obtain ⟨last, ran, same⟩ := Walk.runOutcome_ok h
    have start : FileEffect s.external r.kernel := by rw [same]; exact effect ran
    exact start.trans (completeFiles mem cpu step)

/-- Every reply outside rows 1, 2, 9, 20 keeps the inodes, with no parent notification
pending. -/
theorem replyFiles (mem : MemoryInodes) (cpu : CpuInodes) (handlers : CatalogHandlerFrames)
    {s u : KernelState} {answers es}
    (ran : Engine.step P s (.reply answers) = .next u es)
    (quiet : s.external.notifyingChild = none) (alive : HandlerAlive s.external)
    (facts : ∀ tid call, s.external.current = some tid → s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ permittedNumbers ∧
        (Engine.syscallNumber call.entry.context).toNat ∉ [1, 2, 9, 20]) :
    FileEffect s.external u.external := by
  unfold Engine.step at ran
  dsimp +zetaHave only at ran
  have notify : (s.external.current.isNone && s.external.notifyingChild.isSome) = false := by
    simp [quiet]
  simp only [notify, Bool.false_eq_true, ite_false] at ran
  cases hc : s.external.current with
  | none => simp [hc] at ran
  | some tid =>
    simp only [hc] at ran
    cases pending : s.external.pendingSyscall? tid with
    | some call =>
      simp only [pending] at ran
      obtain ⟨allowed, notRow⟩ := facts tid call hc pending
      exact syscallFiles mem cpu handlers call ran (alive call pending) allowed notRow
    | none =>
      simp only [pending] at ran
      cases phase : (s.external.task? tid).map Task.phase with
      | none => simp [phase] at ran
      | some ph =>
        simp only [phase] at ran
        cases ph with
        | exec =>
          obtain ⟨body, eq, keeps⟩ := ExitEffects.finishExec
          rw [eq] at ran
          exact outcomeFiles mem cpu (fun run => grownEffect mem keeps run) ran
        | exiting work =>
          exact outcomeFiles mem cpu
            (fun run => grownEffect mem (fun base => ExitEffects.advance base work none) run) ran
        | starting context addr =>
          dsimp only at ran
          cases run : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) with
          | error stop => rw [run] at ran; cases stop <;> contradiction
          | ok r =>
            simp only [run, Rseq.guardTransition] at ran
            split at ran
            · obtain ⟨v, grew, edits⟩ := KernelFrame.start run
              have first : FileEffect s.external v := by
                apply grew.induct_state (A := FileEffect s.external) (.refl _)
                intro k id start count region hit held
                exact held.trans (mem.growth k id start count region.permissions region.kind
                  (fun sealed => sealed.mapping_unshared hit))
              refine (first.trans (.store mem.stores edits)).trans (FileEffect.trans ?_ (deliverFiles mem cpu ran))
              exact .of_tables rfl
            · contradiction
        | _ => contradiction

end EffectFilesProof

open EffectFilesProof in
/-- Only the four file-writer replies consume the target machine invariant. -/
theorem effect_edge_files_of_reply_targets (handlers : CatalogHandlerFrames) (rows : FileRowReplies)
    {h s w d u es} (invariant : Invariant installed h s w) (src : SourceFacts h s)
    (target : ∀ {answers tid} (call : KernelData.PendingSyscall s.external tid),
      d = .reply answers → s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] → MachineInv u)
    (step : Engine.step P s d = .next u es)
    (permitted : ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c)
    (sealed : FilePagesSealed s.external) : OnlyModelFile ⟨s,d,u,es⟩ := by
  have source := src.machine
  have free := source.pid1.noKvm
  obtain ⟨_, procs⟩ := source.procs
  have mem := Handlers.memoryInodes
  cases d with
  | reply answers =>
    by_cases row : ∃ tid call, s.external.current = some tid ∧
        s.external.pendingSyscall? tid = some call ∧
        (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20]
    · obtain ⟨tid, call, hc, pending, nr⟩ := row
      exact rows call invariant src (target call rfl pending nr) hc pending nr step permitted sealed
    · have facts : ∀ tid call, s.external.current = some tid → s.external.pendingSyscall? tid = some call →
          (Engine.syscallNumber call.entry.context).toNat ∈ permittedNumbers ∧
            (Engine.syscallNumber call.entry.context).toNat ∉ [1, 2, 9, 20] := by
        intro tid call hc pending
        obtain ⟨c, hit⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
          simp [Edge.call, hc, pending]
        have nr : c.nr = (Engine.syscallNumber call.entry.context).toNat := by
          simp [Edge.call, hc, pending] at hit; rw [← hit]
        exact ⟨nr ▸ permitted_mem (permitted c hit), fun four => row ⟨tid, call, hc, pending, four⟩⟩
      exact onlyModelFile_of_inodeFrame invariant
        ((replyFiles mem cpuInodes handlers step procs.noNotification (handlerAlive invariant src)
          facts) sealed free).1
  | run i => exact onlyModelFile_of_inodeFrame invariant ((runFiles mem cpuInodes step) sealed free).1
  | schedule tid =>
    exact onlyModelFile_of_inodeFrame invariant ((scheduleFiles mem cpuInodes step) sealed free).1
  | resume tid answers =>
    exact onlyModelFile_of_inodeFrame invariant (resumeEffect mem.growth step
      (fun found phase => gateFrames tid _ _ _ mem.stores (procs.waits tid _ _ _ found phase))
      sealed free).1
  | network sock event => exact onlyModelFile_of_inodeFrame invariant (network_frame step).1.files
  | trigger file answers => exact onlyModelFile_of_inodeFrame invariant (trigger_frame step).1.files
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact onlyModelFile_of_inodeFrame invariant (reapExternal_frame step).1.files

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
