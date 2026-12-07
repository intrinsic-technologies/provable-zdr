import LinuxUser
import LinuxUserPrelude
import X86.Decode.Selection
import ProvableZdr.Ladder
import ProvableZdr.Spec.Basic

/-!
# Spec: observation, run shape, and the statements as Props

THEOREMS.md A4 (`zdrTrace`, `NoHiddenCompletions`, `Forbidden`, `fetchBytes`, `executedDecodes`,
`ExecutedAllowed`, `ZdrRuns`, `PrefixSafe`, `StepBounded`), A3 (`ZdrLaunch`) and E (`ZeroDataRetentionFor`),
generic in the configuration and the ELF file (`…For`). The statements of section B are Props
here (`ConfinedFor`, `PrefixSafeStmtFor`, `NoGapsStmtFor`, `DeployLaunchOkFor`), so that the
theorems are `theorem confined : Engine.Confined := …`.

Names: `ttyWritten`, `FileSystemUnchanged`, `ExitedWith`, `userStepCount`, `NoGaps`, `SameTask`
are LinuxUserPrelude's (Observable/Change.lean, Execution/*.lean), as THEOREMS.md cites them;
`trace`, `run`, `syscalls`, `syscallsAfter`, `Fair`, `NeverRejected`, `CanAdvance`, `Trace`,
`SyscallsAre`, `ExpectedSyscall` are the vendored Ladder's and are written `Ladder.…`, because
LinuxUserPrelude also has a `run`, a `decisionsBefore` and a `NeverRejected` (of other types or
meanings) and both namespaces are open in THEOREMS.md's text.
-/

namespace ProvableZdr.Spec

open LinuxUser LinuxUserPrelude

/-! ## A4. Observation and run shape -/

/-- The trace: read(0, inBuf, reqBufLen) → n; write(1, outBuf, respLen) of `resp` → wres;
exit_group(0). All six argument registers are fixed (SyscallIs compares a prefix, Ladder
Execution.lean:146-151). -/
def zdrTraceFor (cfg : PublicConfig) (n : Nat) (resp : List UInt8) (wres : Int) :
    List Ladder.ExpectedSyscall :=
  [ { number := 0,   arguments := [0, .ofNat 64 cfg.inBuf,  .ofNat 64 reqBufLen, 0, 0, 0],
      result := some n },
    { number := 1,   arguments := [1, .ofNat 64 cfg.outBuf, .ofNat 64 cfg.respLen, 0, 0, 0],
      passedBytes := resp, result := some wres },
    { number := 231, arguments := [0, 0, 0, 0, 0, 0], result := none } ]

/-- Ladder's completedSyscall records nothing for a filtered task or a blocking syscall
(Execution.lean:85, :104). This rules out both on a state. -/
def NoHiddenCompletions (s : KernelState) : Prop :=
  ∀ t task, s.external.task? t = some task →
    task.seccompFilters = [] ∧ (∀ e wt, task.phase ≠ .blocked e wt) ∧
      (∀ e c, task.phase ≠ .interrupted e c)

open X86.Syntax in
/-- Every constructor of `X86.Syntax.Form` in the forbidden classes of THEOREMS.md A4
(design section 11): CPUID; RDTSC; every LOCK-prefixed form; XCHG with a memory operand; SGDT,
SIDT, SLDT, SMSW, STR; far JMP/CALL/RET; IRET; INT n (CD ib); INT1; MOV/PUSH/POP of a segment
register; LFS/LGS/LSS; LSL, LAR, VERR, VERW; HLT; IN/OUT/INS/OUTS (and their REP forms); CLI, STI.
The other listed forms have no constructor at the pin (XGETBV, XSETBV, XSAVE*, XRSTOR*, RDTSCP,
RDPID, RDPMC, RDRAND, RDSEED, RDPRU, RD/WR FSBASE/GSBASE, WRPKRU, RDPKRU, SYSENTER, SYSEXIT,
INTO, LDS, LES, MONITOR, MWAIT, MONITORX, MWAITX, VMCALL, VMMCALL, VMFUNC, TDCALL, ENCLU,
CLZERO): `selectForm` cannot name them, so `ExecutedAllowed` fails closed on them. FXSAVE and
FXRSTOR are not XSAVE*/XRSTOR* and are not listed. -/
def forbiddenForms : List Form := [
  .ADC_LOCK_MEMb_GPR8,
  .ADC_LOCK_MEMb_IMMb_80r2,
  .ADC_LOCK_MEMv_GPRv,
  .ADC_LOCK_MEMv_IMMb,
  .ADC_LOCK_MEMv_IMMz,
  .ADD_LOCK_MEMb_GPR8,
  .ADD_LOCK_MEMb_IMMb_80r0,
  .ADD_LOCK_MEMv_GPRv,
  .ADD_LOCK_MEMv_IMMb,
  .ADD_LOCK_MEMv_IMMz,
  .AND_LOCK_MEMb_GPR8,
  .AND_LOCK_MEMb_IMMb_80r4,
  .AND_LOCK_MEMv_GPRv,
  .AND_LOCK_MEMv_IMMb,
  .AND_LOCK_MEMv_IMMz,
  .BTC_LOCK_MEMv_GPRv,
  .BTC_LOCK_MEMv_IMMb,
  .BTR_LOCK_MEMv_GPRv,
  .BTR_LOCK_MEMv_IMMb,
  .BTS_LOCK_MEMv_GPRv,
  .BTS_LOCK_MEMv_IMMb,
  .CALL_FAR_MEMp2,
  .CLI,
  .CMPXCHG16B_LOCK_MEMdq,
  .CMPXCHG8B_LOCK_MEMq_1,
  .CMPXCHG_LOCK_MEMb_GPR8,
  .CMPXCHG_LOCK_MEMv_GPRv,
  .CPUID,
  .DEC_LOCK_MEMb,
  .DEC_LOCK_MEMv,
  .HLT,
  .INC_LOCK_MEMb,
  .INC_LOCK_MEMv,
  .INSB,
  .INSD_2,
  .INSD_3,
  .INSW_2,
  .INT1,
  .INT_IMMb,
  .IN_AL_DX,
  .IN_AL_IMMb,
  .IN_OeAX_DX,
  .IN_OeAX_IMMb,
  .IRETD_2,
  .IRETQ,
  .IRET_2,
  .JMP_FAR_MEMp2,
  .LAR_GPRv_GPRv,
  .LAR_GPRv_MEMw,
  .LFS_GPRv_MEMp2,
  .LGS_GPRv_MEMp2,
  .LSL_GPRv_GPRz,
  .LSL_GPRv_MEMw,
  .LSS_GPRv_MEMp2,
  .MOV_GPRv_SEG,
  .MOV_MEMw_SEG,
  .MOV_SEG_GPR16,
  .MOV_SEG_MEMw,
  .NEG_LOCK_MEMb,
  .NEG_LOCK_MEMv,
  .NOT_LOCK_MEMb,
  .NOT_LOCK_MEMv,
  .OR_LOCK_MEMb_GPR8,
  .OR_LOCK_MEMb_IMMb_80r1,
  .OR_LOCK_MEMv_GPRv,
  .OR_LOCK_MEMv_IMMb,
  .OR_LOCK_MEMv_IMMz,
  .OUTSB,
  .OUTSD_2,
  .OUTSD_3,
  .OUTSW_2,
  .OUT_DX_AL,
  .OUT_DX_OeAX,
  .OUT_IMMb_AL,
  .OUT_IMMb_OeAX,
  .POP_FS,
  .POP_GS,
  .PUSH_FS,
  .PUSH_GS,
  .RDTSC,
  .REP_INSB_0,
  .REP_INSB_1,
  .REP_INSD_2,
  .REP_INSD_3,
  .REP_INSD_6,
  .REP_INSD_7,
  .REP_INSW_2,
  .REP_INSW_5,
  .REP_OUTSB_0,
  .REP_OUTSB_1,
  .REP_OUTSD_2,
  .REP_OUTSD_3,
  .REP_OUTSD_6,
  .REP_OUTSD_7,
  .REP_OUTSW_2,
  .REP_OUTSW_5,
  .RET_FAR,
  .RET_FAR_IMMw,
  .SBB_LOCK_MEMb_GPR8,
  .SBB_LOCK_MEMb_IMMb_80r3,
  .SBB_LOCK_MEMv_GPRv,
  .SBB_LOCK_MEMv_IMMb,
  .SBB_LOCK_MEMv_IMMz,
  .SGDT_MEMs64,
  .SIDT_MEMs64,
  .SLDT_GPRv,
  .SLDT_MEMw,
  .SMSW_GPRv,
  .SMSW_MEMw,
  .STI,
  .STR_GPRv,
  .STR_MEMw,
  .SUB_LOCK_MEMb_GPR8,
  .SUB_LOCK_MEMb_IMMb_80r5,
  .SUB_LOCK_MEMv_GPRv,
  .SUB_LOCK_MEMv_IMMb,
  .SUB_LOCK_MEMv_IMMz,
  .VERR_GPR16,
  .VERR_MEMw,
  .VERW_GPR16,
  .VERW_MEMw,
  .XADD_LOCK_MEMb_GPR8,
  .XADD_LOCK_MEMv_GPRv,
  .XCHG_MEMb_GPR8_0,
  .XCHG_MEMb_GPR8_1,
  .XCHG_MEMv_GPRv_0,
  .XCHG_MEMv_GPRv_1,
  .XOR_LOCK_MEMb_GPR8,
  .XOR_LOCK_MEMb_IMMb_80r6,
  .XOR_LOCK_MEMv_GPRv,
  .XOR_LOCK_MEMv_IMMb,
  .XOR_LOCK_MEMv_IMMz
  ]

/-- THEOREMS.md A4 `Forbidden`. -/
def Forbidden (f : X86.Syntax.Form) : Bool := forbiddenForms.contains f

/-- 64-bit-mode decode features of the platform's x86-64-v1 processor (LinuxUser/Machine/
Profile.lean:7-8: no feature past x86-64-v1, so no CMPXCHG16B or LZCNT; no CET). -/
def features64 : X86.Decode.DecodeFeatures :=
  { lzcnt := false, mmx := true, sse := true, sse2 := true, cet := false, cmpxchg16b := false }

/-- Up to 15 bytes at the current task's RIP, read for execution from its address space (what the
guest fetches); fewer where the fetch would fault. -/
def fetchBytes (s : KernelState) : ByteArray :=
  match s.external.currentSpace? with
  | some space =>
    ⟨((space.readPrefix s.external.backing .execute
      (Machine.ThreadContext.capture s).RIP.toNat 15).bytes).toArray⟩
  | none => ByteArray.empty

/-- For each `.run` decision accepted along `Ladder.trace P s₀ ds` (one that `Engine.step` takes
to `.next`, up to and including the exit): lean-x86's static decoder applied to `fetchBytes` of
the state before it, with 64-bit-mode decode features. -/
def executedDecodes (s₀ : KernelState) : List Decision → List (Except String X86.Syntax.Form)
  | [] => []
  | d :: rest =>
    match Engine.step P s₀ d with
    | .reject | .gap _ | .brokenInvariant _ => []
    | .next next events =>
      let here := match d with
        | .run _ => [X86.Decode.selectForm features64 (fetchBytes s₀)]
        | _ => []
      if (Ladder.exitStatus? events).isSome then here else here ++ executedDecodes next rest

/-- Every executed instruction decodes, to a form outside `Forbidden` (undecodable bytes are not
allowed). -/
def ExecutedAllowed (s₀ : KernelState) (ds : List Decision) : Prop :=
  ∀ r ∈ executedDecodes s₀ ds, ∃ f, r = .ok f ∧ Forbidden f = false

/-- `.run` decisions accepted before the trace stops (T6 only; replies are not counted). -/
def runCount (s₀ : KernelState) (ds : List Decision) : Nat := (executedDecodes s₀ ds).length

/-- The response relation: the argv, the line and the frame. -/
abbrev RespRel := List (List UInt8) → List UInt8 → List UInt8 → Prop

/-! ## A3. Launch: what is assumed about the state execve gives -/

/-- THEOREMS.md A3 `ZdrLaunch`, for configuration `cfg` and ELF file `elf` (section E's
`ZdrLaunchFor`). Every loader input that `LoadedWith` admits is covered; no weights hypothesis. -/
structure ZdrLaunchFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) (s₀ : KernelState)
    (tid : Tid) (launch : Loader.Launch) (input : Loader.Input) (line : List UInt8) (tty : TtyId) :
    Prop where
  loaded   : LoadedWith P elf input launch s₀ tid
  tidOk    : 0 < tid.val ∧ tid.val < pidMaxLimit ∧ tid.toProcessId ≠ ProcessId.namespaceInit
  parent   : launch.inherited.parentTgid.isSome = true
  stack    : StackRoom s₀ cfg.stackBytes
  stdin    : keptTty? launch STDIN_FILENO = some tty
  stdout   : keptTty? launch STDOUT_FILENO = some tty
  readable : (keptFile? launch STDIN_FILENO).any (fun f => f.readable?.isSome) = true
  writable : (keptFile? launch STDOUT_FILENO).any (fun f => f.writable?.isSome) = true
  only01   : ∀ d, (keptFile? launch d).isSome → d = STDIN_FILENO ∨ d = STDOUT_FILENO
  ttyOnly  : ∀ id f, s₀.external.openFiles.openFiles.get? id = some f → f.target = .tty tty
  blocking : ∀ f, keptFile? launch STDOUT_FILENO = some f →
               f.hasFlag Syscalls.Files.OpenFlags.O_NONBLOCK = false
  /-- spawn_engine duplicates the same devpts slave onto fds 0 and 1 (M3 guest fd table). -/
  slave : (s₀.external.tty? tty).map Tty.ptySlave = some true
  /-- zdr-seal sets c_lflag to ICANON alone, observed as 0x2 in the guest. -/
  canonical : (s₀.external.tty? tty).map Tty.canonical = some true
  /-- THEOREMS.md names this field `line`; renamed, since a field `line` would shadow the
  parameter `line` in `lineOk`. -/
  lineInput : ∃ rest, (s₀.external.tty? tty).map Tty.remainingInput =
               some (lineEntries line ++ rest)
  lineOk   : LineOk line

/-! ## A4. The run shapes -/

/-- The process outside the model that holds a pipe's read end stays passive: no decision is
`Decision.externalPipeEnd`, the outside acting on that end (lean-x86, where any such action
is an environment gap). Earlier pins had no such decision, so the outside reader was passive by
construction. The deployment honours it: zdr-gate touches the engine's output pipe only after
SIGKILL and a reaping wait4, whose return may be -EFAULT (`gateway/crates/zdr-gate/src/engine.rs`,
`collect`; on that error `Request::cleanup` closes the read end, still after the reap). -/
def PassiveOutside (decisions : Nat → Decision) : Prop :=
  ∀ i id, decisions i ≠ .externalPipeEnd id

/-- `PassiveOutside` for a finite decision list. -/
def PassiveOutsideList (ds : List Decision) : Prop :=
  ∀ d ∈ ds, ∀ id, d ≠ .externalPipeEnd id

/-- THEOREMS.md A4 `ZdrRuns` (section E's `ZdrRunsFor`). Fair runs in which the outside reader stays
passive (`PassiveOutside`): progress, then exit, with the exact trace. -/
def ZdrRunsFor (cfg : PublicConfig) (s₀ : KernelState) (tid : Tid) (tty : TtyId)
    (input : Loader.Input) (line : List UInt8) (Resp : RespRel) : Prop :=
  Ladder.CanAdvance s₀ ∧
  ∀ decisions : Nat → Decision, Ladder.Fair decisions → Ladder.NeverRejected s₀ decisions →
    PassiveOutside decisions →
    ∃ (k : Nat) (final : Ladder.Trace) (resp : List UInt8) (wres : Int),
      Ladder.run s₀ decisions k = final ∧ final.ending = .exited ∧
      FrameShapedFor cfg resp ∧ Resp input.argv line resp ∧
      (wres = cfg.respLen ∨ wres = -12) ∧
      Ladder.SyscallsAre tid (zdrTraceFor cfg line.length resp wres)
        (Ladder.syscallsAfter s₀ decisions k) ∧
      (∀ i ≤ k, NoHiddenCompletions (Ladder.run s₀ decisions i).state) ∧
      (∀ t, ttyWritten s₀ final.state t = if t = tty ∧ wres = cfg.respLen then resp else []) ∧
      FileSystemUnchanged s₀ final.state ∧
      ExitedWith s₀ tid 0 final.events

/-- THEOREMS.md A4 `PrefixSafe` (section E's `PrefixSafeFor`). Every finite decision list in which the
outside reader stays passive (`PassiveOutsideList`), with no fairness assumption: safety on every
prefix. No step bound (that is `StepBounded`, StepBounded). -/
def PrefixSafeFor (cfg : PublicConfig) (s₀ : KernelState) (tid : Tid) (tty : TtyId)
    (input : Loader.Input) (line : List UInt8) (Resp : RespRel) : Prop :=
  ∀ ds : List Decision, PassiveOutsideList ds →
    let tr := Ladder.trace P s₀ ds
    (∀ g, tr.ending ≠ .gap g) ∧
    NoHiddenCompletions tr.state ∧
    ExecutedAllowed s₀ ds ∧
    FileSystemUnchanged s₀ tr.state ∧
    (tr.events = [] ∨ ExitedWith s₀ tid 0 tr.events) ∧
    ∃ (resp : List UInt8) (wres : Int) (pre : List Ladder.ExpectedSyscall),
      FrameShapedFor cfg resp ∧ Resp input.argv line resp ∧ (wres = cfg.respLen ∨ wres = -12) ∧
      pre <+: zdrTraceFor cfg line.length resp wres ∧
      Ladder.SyscallsAre tid pre (Ladder.syscalls P s₀ ds) ∧
      ∀ t, ttyWritten s₀ tr.state t <+: (if t = tty ∧ wres = cfg.respLen then resp else [])

/-- THEOREMS.md A4 `StepBounded` (StepBounded, proved but not claimed: D15 keeps option (c)): every
finite list with at least `bound` user steps and a passive outside reader (`PassiveOutsideList`) has
stopped by exiting, or was rejected. -/
def StepBounded (s₀ : KernelState) (bound : Nat) : Prop :=
  ∀ ds : List Decision, PassiveOutsideList ds → bound ≤ userStepCount ds →
    ((Ladder.trace P s₀ ds).ending = .exited ∨ (Ladder.trace P s₀ ds).ending = .rejected)

/-- The NoGaps corollary's postcondition: the file system unchanged, and no other tty written. -/
def NoGapsPost (s₀ : KernelState) (tty : TtyId) (fin : KernelState) : Prop :=
  FileSystemUnchanged s₀ fin ∧ ∀ t, t ≠ tty → ttyWritten s₀ fin t = []

/-! ## B. The delivered statements, as Props, for a configuration and an ELF file -/

/-- Confined `confined`. -/
def ConfinedFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ {s₀ : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
    {line : List UInt8} {tty : TtyId},
    ZdrLaunchFor cfg elf s₀ tid launch input line tty →
    ZdrRunsFor cfg s₀ tid tty input line (fun _ _ _ => True)

/-- PrefixConfined `prefix_confined`. -/
def PrefixSafeStmtFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ {s₀ : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
    {line : List UInt8} {tty : TtyId},
    ZdrLaunchFor cfg elf s₀ tid launch input line tty →
    PrefixSafeFor cfg s₀ tid tty input line (fun _ _ _ => True)

/-- `no_gaps`: the committed corollary in lean-x86's vocabulary
(LinuxUserPrelude/Execution/Conditions.lean:58; SameTask in Execution/Decisions.lean). -/
def NoGapsStmtFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ {s₀ : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
    {line : List UInt8} {tty : TtyId},
    ZdrLaunchFor cfg elf s₀ tid launch input line tty →
    NoGaps P s₀ (SameTask tid) tid.toProcessId (.exited 0) (NoGapsPost s₀ tty)

/-- StepBounded `step_bounded` (proved but not claimed: D15 keeps option (c)). -/
def StepBoundedStmtFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ {s₀ : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
    {line : List UInt8} {tty : TtyId},
    ZdrLaunchFor cfg elf s₀ tid launch input line tty → StepBounded s₀ cfg.stepBound

/-- `correct_within` (proved but not claimed, like StepBounded; Conditions.lean:81). -/
def CorrectWithinStmtFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ {s₀ : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
    {line : List UInt8} {tty : TtyId},
    ZdrLaunchFor cfg elf s₀ tid launch input line tty →
    CorrectWithin P s₀ (SameTask tid) tid.toProcessId (.exited 0) (NoGapsPost s₀ tty) cfg.stepBound

/-- DeployLaunchOk `zdr_deploy_launch_ok`: the deployment record satisfies every ZdrLaunch field, symbolically
in `w` and `line`. -/
def DeployLaunchOkFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ (w line : List UInt8) (tid : Tid) (parent : Nat),
    WeightsOkFor cfg w → LineOk line → (2 ≤ tid.val ∧ tid.val < pidMaxLimit) →
    parent < pidMaxLimit →
    ∃ s₀, ZdrLaunchFor cfg elf s₀ tid (deployLaunchFor cfg parent line) (deployInputFor cfg w)
      line deployTty

/-- DeployLaunchOkAt `zdr_deploy_launch_ok_at`: the same for one weights blob `w₀`, one line `line₀`, tid 2 and
parent 1 (the fallback gate, by kernel evaluation). -/
def DeployLaunchOkAtFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked)
    (w₀ line₀ : List UInt8) : Prop :=
  ∃ s₀, ZdrLaunchFor cfg elf s₀ ⟨2⟩ (deployLaunchFor cfg 1 line₀) (deployInputFor cfg w₀) line₀
    deployTty

/-! ## E. The phase-3 template -/

/-- THEOREMS.md E `ZeroDataRetentionFor`: the ELF's size, Confined and PrefixConfined for every launch, and DeployLaunchOk. The step
bound is not a clause (D15 (c)); `cfg.stepBound` appears only in `StepBoundedStmtFor`. -/
def ZeroDataRetentionFor (cfg : PublicConfig) (elf : Prelude.Bytes.Chunked) : Prop :=
  elf.size = cfg.elfSize ∧
  (∀ s₀ tid launch input line tty, ZdrLaunchFor cfg elf s₀ tid launch input line tty →
     ZdrRunsFor cfg s₀ tid tty input line (fun _ _ _ => True) ∧
     PrefixSafeFor cfg s₀ tid tty input line (fun _ _ _ => True)) ∧
  (∀ w line tid parent, WeightsOkFor cfg w → LineOk line → 2 ≤ tid.val ∧ tid.val < pidMaxLimit →
     parent < pidMaxLimit →
     ∃ s₀, ZdrLaunchFor cfg elf s₀ tid (deployLaunchFor cfg parent line) (deployInputFor cfg w)
       line deployTty)

end ProvableZdr.Spec
