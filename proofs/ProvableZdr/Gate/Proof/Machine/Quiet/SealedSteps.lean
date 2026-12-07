import ProvableZdr.Gate.Proof.Machine.Quiet.ReplyInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerDispatch
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedRows
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedReached
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # One accepted edge keeps the seal

`sealedStep` discharges `SealedStep` decision by decision. Runs, schedules and the network keep
the seal through the inode frames. A resume holds a gate wait (`GateWaits`), whose frames keep
the files. A reply is a raw call, an exit stage, the end of an exec or a clone start. The raw
calls whose footprint keeps the files carry the seal in `HandlerTables`; the gate permits four
others: `write`, `open`, `mmap` (anonymous or private) and `writev` (`SealedFileRows`), and
`exit_group`, which goes through `ExitEffects`. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Retry

/-- The seal and the absence of KVM objects, without the inode frame. -/
def SealEffect (k u : KernelData) : Prop :=
  FilePagesSealed k → VM.NoKvm k → FilePagesSealed u ∧ VM.NoKvm u

theorem SealEffect.trans {k m u} (a : SealEffect k m) (b : SealEffect m u) : SealEffect k u :=
  fun sealed free => let ⟨s, f⟩ := a sealed free; b s f

theorem SealEffect.of_file {k u} (h : FileEffect k u) : SealEffect k u :=
  fun sealed free => let ⟨_, s, f⟩ := h sealed free; ⟨s, f⟩

/-- Every number `permittedCall` admits, for some caller. -/
def permittedNumbers : List Nat :=
  [0,1,2,3,8,9,10,11,12,16,19,20,33,34,41,42,57,59,61,62,117,119,158,218,228,230,231,293,302,318]

theorem permitted_mem {model e} {c : Call} (ok : permittedCall model e c) : c.nr ∈ permittedNumbers := by
  have numbers := ok.1
  have union : ∀ n, (n ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] ∨ n ∈ Llama2c.allowedNumbers ∨
      n ∈ [1,33,34,59,117,119,231,302]) → n ∈ permittedNumbers := by
    intro n h
    simp only [Llama2c.allowedNumbers, Llama2c.SYS_read, Llama2c.SYS_write, Llama2c.SYS_open,
      Llama2c.SYS_close, Llama2c.SYS_lseek, Llama2c.SYS_mmap, Llama2c.SYS_mprotect,
      Llama2c.SYS_munmap, Llama2c.SYS_brk, Llama2c.SYS_ioctl, Llama2c.SYS_readv,
      Llama2c.SYS_writev, Llama2c.SYS_arch_prctl, Llama2c.SYS_set_tid_address,
      Llama2c.SYS_exit_group, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [permittedNumbers, List.mem_cons, List.not_mem_nil, or_false]
    omega
  apply union
  split at numbers
  · exact .inl numbers
  · split at numbers
    · exact .inr (.inl numbers)
    · exact .inr (.inr numbers)

/-- Among the permitted numbers, only these footprint rows may change the files. -/
theorem file_rows {nr : Nat} (allowed : nr ∈ permittedNumbers) (row : (footprint nr).files = true) :
    nr ∈ [1, 2, 9, 20] ∨ nr = 231 := by
  have all : ∀ n ∈ permittedNumbers, (footprint n).files = true → n ∈ [1, 2, 9, 20] ∨ n = 231 := by decide
  exact all nr allowed row

/-- What the seal needs about a reply's raw call. -/
structure SealedCall (nr : Nat) (raw : RawArguments) : Prop where
  allowed : nr ∈ permittedNumbers
  mmap : nr = 9 → MmapPrivate raw

/-- Every reached reply to an `mmap` is anonymous or private: PID 1's measured site maps
anonymous memory, the engine's rules admit only private shapes, and the gate child calls none. -/
def PrivateMmaps : Prop :=
  ∀ {h s w tid answers u es} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → s.external.current = some tid →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat = 9 → Engine.step P s (.reply answers) = .next u es →
    MmapPrivate (Engine.syscallArguments call.entry.context)

/-- Stack growth around exit edits. -/
theorem grownEffect (mem : MemoryInodes) {α : Type} {body : SysM α}
    (keeps : ∀ base, ExitEffects.Keeps base body) {ctx next : Context} {v : α}
    (ran : (growingStacks body).run ctx = .ok (v, next)) : FileEffect ctx.kernel next.kernel :=
  KernelFrame.stack_retries_with (S := FileEffect ctx.kernel) (Q := fun _ k => FileEffect ctx.kernel k)
    (.refl _)
    (fun before _ hit => before.trans (mem.growth _ _ _ _ _ _ (fun sealed => sealed.mapping_unshared hit)))
    (@fun source _ _ before run =>
      before.trans (fileEffect_exit mem.stores (keeps source.kernel (ctx := source) (.tables rfl) run))) ran

/-- A catalog row whose handler keeps the seal keeps it across the driver sweep. -/
private theorem executeSealed (mem : MemoryInodes) (rows : SealedFileRows) {k nr raw answers cpu result}
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) (call : SealedCall nr.toNat raw)
    (row : (footprint nr.toNat).files = true) (device : NoKvmDevice k) : SealEffect k result.kernel := by
  unfold Syscalls.execute at ran
  cases route : catalog.lookup nr with
  | none => rw [route] at ran; contradiction
  | some handler =>
    rw [route] at ran
    obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold withDriverReleaseOnReturn at whole
    obtain ⟨out, mid, body, tail⟩ := run_bind_ok whole
    have h : SealEffect k mid.kernel := by
      rcases file_rows call.allowed row with four | exit
      · exact fun sealed free => rows nr handler route four raw call.mmap body sealed free device
      · obtain rfl : nr = 231 := BitVec.eq_of_toNat_eq exit
        have which : catalog.lookup 231 =
            some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
        obtain rfl := Option.some.inj (route.symm.trans which)
        exact .of_file (grownEffect mem (fun base => ExitEffects.group base _) body)
    dsimp only at tail
    split at tail
    · obtain ⟨cur, ctx, read, release⟩ := run_bind_ok tail
      obtain ⟨rfl, _⟩ := run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := run_bind_ok release
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      intro sealed free
      obtain ⟨sealed, nk⟩ := h sealed free
      have skip := VM.releaseUnheld_run_of_allKvmReferenced cur.space ctx nk.allKvmReferenced
      change Kvm.releaseUnheld cur.space ctx = _ at sweep
      rw [skip] at sweep
      cases sweep
      exact ⟨sealed, nk⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact h

/-- Every seccomp verdict on a pending call keeps the seal. -/
private theorem syscallSealed (mem : MemoryInodes) (cpu : CpuInodes) (handlers : CatalogHandlerFrames)
    (rows : SealedFileRows) {s u : KernelState} {tid answers es}
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Engine.replySyscall P s call answers = .next u es)
    (alive : ∀ {result}, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result → Alive result.kernel)
    (device : NoKvmDevice s.external)
    (facts : SealedCall (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context)) :
    SealEffect s.external u.external := by
  unfold Engine.replySyscall at ran
  dsimp +zetaHave only at ran
  cases verdict : Engine.seccompVerdict s.external call <;> simp only [verdict] at ran
  case allow =>
    split at ran
    · rename_i stop _; cases stop <;> contradiction
    · rename_i result body
      have first : SealEffect s.external result.kernel := by
        cases row : (footprint (Engine.syscallNumber call.entry.context).toNat).files
        · intro sealedPages free
          have tables := (handlers.execute body).tables sealedPages free (alive body)
          have nonempty : footprint (Engine.syscallNumber call.entry.context).toNat ≠ {} := by
            intro eq; rw [eq] at row; contradiction
          exact ⟨(tables.files row).2, tables.noKvm nonempty⟩
        · exact executeSealed mem rows body facts row device
      exact first.trans (.of_file (completeFiles mem cpu ran))
  case returns =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    apply SealEffect.of_file
    apply FileEffect.trans _ (deliverFiles mem cpu ran)
    exact .of_tables rfl
  case trap =>
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    split at ran
    · exact .of_file (killedEffect mem ran)
    · let rax := call.entry.context.get .rax
      cases restart : Syscalls.Errno.restartCode? rax <;>
        simp only [rax] at restart <;> simp only [restart] at ran <;>
        (apply SealEffect.of_file; apply FileEffect.trans _ (trappedEffect mem cpu _ _ _ ran);
          exact .of_tables rfl)
  case killProcess =>
    split at ran <;> try cases ran
    exact .of_file (killedEffect mem ran)
  case killThread =>
    split at ran <;> cases ran
    exact .of_file (.of_tables (ExitEffects.beginThread s.external tid call.task (.killed Signal.SIGSYS false) true))

/-- An exit stage or the end of an exec, then syscall completion. -/
private theorem outcomeEffect (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid answers es}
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

/-- Every reply keeps the seal, with no parent notification pending. -/
theorem replySealed (mem : MemoryInodes) (cpu : CpuInodes) (handlers : CatalogHandlerFrames)
    (rows : SealedFileRows) {s u : KernelState} {answers es}
    (ran : Engine.step P s (.reply answers) = .next u es)
    (quiet : s.external.notifyingChild = none) (alive : HandlerAlive s.external) (device : NoKvmDevice s.external)
    (facts : ∀ tid call, s.external.current = some tid → s.external.pendingSyscall? tid = some call →
      SealedCall (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context)) :
    SealEffect s.external u.external := by
  unfold Engine.step at ran
  dsimp +zetaHave only at ran
  have notify : (s.external.current.isNone && s.external.notifyingChild.isSome) = false := by simp [quiet]
  simp only [notify, Bool.false_eq_true, ite_false] at ran
  cases hc : s.external.current with
  | none => simp [hc] at ran
  | some tid =>
    simp only [hc] at ran
    cases pending : s.external.pendingSyscall? tid with
    | some call =>
      simp only [pending] at ran
      exact syscallSealed mem cpu handlers rows call ran (alive call pending) device (facts tid call hc pending)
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
          exact .of_file (outcomeEffect mem cpu (fun run => grownEffect mem keeps run) ran)
        | exiting work =>
          exact .of_file (outcomeEffect mem cpu
            (fun run => grownEffect mem (fun base => ExitEffects.advance base work none) run) ran)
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
              apply SealEffect.of_file
              refine (first.trans (.store mem.stores edits)).trans (FileEffect.trans ?_ (deliverFiles mem cpu ran))
              exact .of_tables rfl
            · contradiction
        | _ => contradiction

/-- A reply's pending call is one the edge permits, and an `mmap` is private. -/
private theorem sealedCall {h s w u es answers tid call} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (permitted : ∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s,.reply answers,u,es⟩ c) (mmaps : PrivateMmaps)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hc : s.external.current = some tid) (pending : s.external.pendingSyscall? tid = some call) :
    SealedCall (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context) := by
  obtain ⟨c, hit⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    simp [Edge.call, hc, pending]
  have nr : c.nr = (Engine.syscallNumber call.entry.context).toNat := by
    simp [Edge.call, hc, pending] at hit; rw [← hit]
  exact ⟨nr ▸ permitted_mem (permitted c hit), fun nine => mmaps call inv src hc pending nine step⟩

/-- One accepted edge keeps the seal, from the source facts and the edge's `permitted` clause. -/
theorem sealedStep (handlers : CatalogHandlerFrames) (mem : MemoryInodes) (cpu : CpuInodes)
    (rows : SealedFileRows) (mmaps : PrivateMmaps)
    (alive : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → HandlerAlive s.external)
    (device : ∀ {h s w}, Invariant installed h s w → NoKvmDevice s.external) : SealedStep := by
  intro h s w d u es inv src step permitted sealed
  have source := src.machine
  have free := source.pid1.noKvm
  obtain ⟨_, procs⟩ := source.procs
  cases d with
  | run i => exact ((runFiles mem cpu step) sealed free).2.1
  | schedule tid => exact ((scheduleFiles mem cpu step) sealed free).2.1
  | reply answers =>
    exact (replySealed mem cpu handlers rows step procs.noNotification (alive inv src) (device inv)
      (fun tid call hc pending => sealedCall inv src permitted mmaps step hc pending) sealed free).1
  | resume tid answers => exact gateSealed mem.stores mem.growth procs.waits step sealed free
  | network sock event =>
    have view := EngineProjection.network_view step
    have field {α : Type} (f : KernelData → α) := congrArg
      (fun v : EngineProjection.EngineSocketView => f v.machine.external) view
    exact sealed.same (field (·.fileSystem)) (field (·.backing.nextPage)) (field (·.spaces))
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_,_,_,_,_,_,_,expired,_⟩
    · rw [reject] at step; contradiction
    · rw [expired] at step; cases step; exact sealed.same rfl rfl rfl
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    simp only [Engine.step] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i next reaped
    cases step
    unfold KernelData.reapExternal at reaped
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at reaped
    obtain ⟨_, _, _, _, rfl⟩ := reaped
    exact sealed.same rfl rfl rfl

end ProvableZdr.Gate.Proof.Quiet
