import ProvableZdr.Gate.Proof.Machine.ChildKept

/-!
# Child components of `InvariantExtra`, below the child field proofs

The child components of `InvariantExtra` (`Machine/Extra.lean`) are stated here so that the
reply handlers of `Machine/ChildCases.lean` can take them as source facts. `Machine/Extra.lean`
carries them through the single history induction.

`ChildDup2Progress.sources` derives the `dup2` handler's premise `ChildDup2Sources` from the
progress component and the gate copy's table (`ChildGateFds`), without `sorry`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Extra

/-- Engine stdio occupancy: while the engine image (`/e`, inode 4) runs in a child and has a
pending `open` (2), its descriptors 0, 1 and 2 are occupied, so a fresh open lands at 3 or
above. -/
def EngineStdio (s : KernelState) : Prop :=
  ∀ t, t ≠ pid1 → childExecutable s t = some 4 →
    ∀ c : KernelData.PendingSyscall s.external t, Engine.syscallNumber c.entry.context = 2 →
      ∀ n ∈ [0, 1, 2], ∃ file, descriptorFile? s t n = some file

/-- The close-on-exec flag of a task's descriptor, read from its actual file table. -/
def descriptorCloexec (s : KernelState) (tid : Tid) (fd : Nat) : Option Bool := do
  let task ← s.external.task? tid
  let table ← s.external.fileTable? task.fileTable
  return (← table.descriptors.get? fd).closeOnExec

/-- Pre-exec child `dup2` progress, projected at a pending `dup2` (33) of the forked gate copy:
the measured loop (`gateway/crates/zdr-gate/src/engine.rs:24`) issues `dup2(2, 0)` while slot 2
of this child's table is close-on-exec, then `dup2(5, 1)` and `dup2(5, 2)`. The descriptors are
the low 32 bits of the saved arguments. -/
def ChildDup2Progress (s : KernelState) : Prop :=
  ∀ tid, tid ≠ pid1 → ∀ ref : KernelData.PendingSyscall s.external tid,
    childExecutable s tid ≠ some 4 →
    Engine.syscallNumber ref.entry.context = Syscalls.Files.Dup2.number →
    ((((Engine.syscallArguments ref.entry.context).arg1.setWidth 32).toNat = 2 ∧
        ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = 0 ∧
        descriptorCloexec s tid 2 = some true) ∨
      (((Engine.syscallArguments ref.entry.context).arg1.setWidth 32).toNat = 5 ∧
        (((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = 1 ∨
          ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = 2)))

/-- Fork clearance at the source state of one edge: at PID 1's measured fork site
(`0x400214`, RAX = 57) no child lifetime is outstanding. The bare-reach `Procs.ForkSiteClear`
(`Machine/Defs.lean`) is its projection over every reached state, after the induction. -/
def ForkClearAt (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400214 → s.regValue .rax = 57 → ProcessDomain s.external none

/-- PID 1's pipe descriptors 2 and 5 while its `fork` is pending (the statement of
`ChildCases.forkPendingStatuses`). -/
def ForkStatuses (s : KernelState) : Prop :=
  ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 57 →
    ∃ input output inputPipe outputPipe,
      descriptorFile? s pid1 2 = some input ∧ descriptorFile? s pid1 5 = some output ∧
      input.target = .pipe inputPipe ∧ input.status = 0 ∧
      output.target = .pipe outputPipe ∧ output.status = 1

/-- The model inode's allocator cursor: every file reference stays below `nextFile`
(`Files.BoundedReferences`), and while inode 7 is absent the cursor is still 7. -/
structure ModelCursor (s : KernelState) : Prop where
  refs : Files.BoundedReferences s.external.fileSystem.nextFile s.external
  absent : s.external.fileSystem.metadata.get? 7 = none → s.external.fileSystem.nextFile = 7

/-- While `/m` is absent, the inode a creating open allocates is 7. -/
theorem ModelCursor.fresh {s : KernelState} (cursor : ModelCursor s)
    (absent : s.external.fileSystem.metadata.get? 7 = none) : s.external.freshFile = 7 :=
  cursor.refs.fresh.trans (cursor.absent absent)

/-- The child source facts the reply handlers take: `dup2` progress, engine stdio occupancy,
the pipe descriptors at a pending `fork`, the model inode's fresh id and the saved `open` arguments.
The first two are
projections of the carried components `ChildSetup` and `EngineOccupied` below; the third comes
from the machine archive (`SourceFacts.child`, `ForkHistory.forkPendingStatuses_of_prior`); the
fourth projects the carried `ModelCursor`; the fifth, PID 1's saved `open` arguments, comes from
the source archive (`Pid1Prov.pendingOpenFlagsAndPage_of_table`). -/
structure ChildSource (s : KernelState) : Prop where
  dup2 : ChildDup2Progress s
  stdio : EngineStdio s
  forkStatuses : ForkStatuses s
  fresh : s.external.fileSystem.metadata.get? 7 = none → s.external.freshFile = 7
  openArgs : ∀ call : KernelData.PendingSyscall s.external pid1,
    Engine.syscallNumber call.entry.context = 2 →
      (Engine.syscallArguments call.entry.context).arg1.toNat % 4096 + 16 ≤ 4096 ∧
        (LinuxUser.Syscalls.Files.Open.Arguments.decode
          (Engine.syscallArguments call.entry.context)).toRequest.pathOnly = false

/-! ## Carried child components

`EngineStdio` and `ChildDup2Progress` are use-site projections, guarded on a pending call. The
history induction carries the stronger states below instead, which hold over the whole engine
lifetime and the whole pre-exec child incarnation (`docs/gate/design/quiet-session.md`, rows
"Engine stdio occupancy" and "Pre-exec child dup2 progress"). -/

/-- Engine stdio occupancy over the engine's lifetime: while a child runs the engine image
(`/e`, inode 4) and has not begun to exit, its descriptors 0, 1 and 2 are occupied. -/
def EngineOccupied (s : KernelState) : Prop :=
  ∀ t task, t ≠ pid1 → s.external.task? t = some task → (∀ work, task.phase ≠ .exiting work) →
    childExecutable s t = some 4 → ∀ n ∈ [0, 1, 2], ∃ file, descriptorFile? s t n = some file

/-- The projection at the engine's pending `open`. -/
theorem EngineOccupied.stdio {s : KernelState} (occupied : EngineOccupied s) : EngineStdio s := by
  intro t child image c _ n member
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
  exact occupied t c.task child found (fun work bad => by rw [phase] at bad; cases bad) image n member

/-- Where a task resumes: its live registers while current in user mode, its parked or starting
context, or the context saved by its syscall entry, resuming at the saved return point
(`pending`). Trapped, exiting and exec phases have none. -/
structure Resume where
  pending : Bool
  pc : Nat
  ctx : Machine.ThreadContext

def taskResume? (s : KernelState) (t : Tid) : Option Resume := do
  let task ← s.external.task? t
  match task.phase with
  | .user =>
    if s.external.current == some t then
      some ⟨false, (Machine.ThreadContext.capture s).RIP.toNat, Machine.ThreadContext.capture s⟩
    else none
  | .parked ctx => some ⟨false, ctx.RIP.toNat, ctx⟩
  | .starting ctx _ => some ⟨false, ctx.RIP.toNat, ctx⟩
  | .syscall e => some ⟨true, e.returnPoint.rip.toNat, e.context⟩
  | .blocked e _ => some ⟨true, e.returnPoint.rip.toNat, e.context⟩
  | .interrupted e _ => some ⟨true, e.returnPoint.rip.toNat, e.context⟩
  | _ => none

/-- A permission-checked user read in task `t`'s own address space. -/
def taskByte (s : KernelState) (t : Tid) (addr : Nat) : Option UInt8 := do
  let task ← s.external.task? t
  let space ← s.external.space? task.space
  if AddressSpace.isUserAddress addr then space.readByte? s.external.backing .read addr else none

/-- The `n` little-endian bytes of `v`. -/
def leBytes (n v : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

def taskBytes (s : KernelState) (t : Tid) (addr : Nat) (bytes : List UInt8) : Prop :=
  ∀ i (lt : i < bytes.length), taskByte s t (addr + i) = some bytes[i]

/-- The forked gate copy's descriptor table after `j` successful `dup2` calls of the measured
loop (`gateway/crates/zdr-gate/src/engine.rs:24`): the input pipe's read end `input` and the
output pipe's write end `output` (distinct pipes, statuses 0 and 1); slot 2 holds `input` and slot
5 holds `output`, both close-on-exec, as inherited from PID 1; exactly the slots below `j` are
not close-on-exec, and they hold `input`, `output`, `output`. At `j = 3`, `execve` leaves exactly
the three stdio slots (`ExecStdio`). -/
def SetupTable (s : KernelState) (t : Tid) (j : Nat) : Prop :=
  ∃ task table input output a b fin fout,
    s.external.task? t = some task ∧ s.external.fileTable? task.fileTable = some table ∧
    s.external.openFiles.openFiles.get? input = some fin ∧ fin.target = .pipe a ∧ fin.status = 0 ∧
    s.external.openFiles.openFiles.get? output = some fout ∧ fout.target = .pipe b ∧
    fout.status = 1 ∧ a ≠ b ∧ j ≤ 3 ∧
    (∀ fd entry, table.descriptors.get? fd = some entry → (entry.closeOnExec = false ↔ fd < j)) ∧
    (0 < j → table.descriptors.get? 0 = some ⟨input, false⟩) ∧
    (1 < j → table.descriptors.get? 1 = some ⟨output, false⟩) ∧
    (2 < j → table.descriptors.get? 2 = some ⟨output, false⟩) ∧
    (j < 3 → table.descriptors.get? 2 = some ⟨input, true⟩) ∧
    table.descriptors.get? 5 = some ⟨output, true⟩

/-- Register and memory facts at one measured position of the child arm of `gate_phase`. The
session record is at `0x44e040`; its words at `+0x3040` (`0x451080`) and `+0x304c` (`0x45108c`)
hold the input and output descriptors 2 and 5 in the child's copy. `result` relates the table
index to the sign of a returned `dup2` (`j = k + 1` on success, `j = k` on failure). -/
structure ArmRegs where
  rax0 : Bool := false
  zf : Option Bool := none
  sf : Option Bool := none
  sfRax : Bool := false
  base : Bool := false
  rdi : Option Nat := none
  rsi : Option Nat := none
  r14 : Bool := false
  ret : Option Nat := none
  result : Bool := false

def ArmRegs.holds (g : ArmRegs) (s : KernelState) (t : Tid) (ctx : Machine.ThreadContext)
    (k j : Nat) : Prop :=
  (g.rax0 = true → (ctx.get .rax).toNat = 0) ∧
  (∀ z, g.zf = some z → ctx.RFLAGS.getLsbD 6 = z) ∧
  (∀ f, g.sf = some f → ctx.RFLAGS.getLsbD 7 = f) ∧
  (g.sfRax = true → ctx.RFLAGS.getLsbD 7 = (ctx.get .rax).msb) ∧
  (g.base = true → (ctx.get .rbx).toNat = 0x44e040 ∧
    taskBytes s t 0x451080 (leBytes 4 2) ∧ taskBytes s t 0x45108c (leBytes 4 5)) ∧
  (∀ v, g.rdi = some v → (ctx.get .rdi).toNat = v) ∧
  (∀ v, g.rsi = some v → (ctx.get .rsi).toNat = v) ∧
  (g.r14 = true → (ctx.get .r14).toNat = 5) ∧
  (∀ a, g.ret = some a → taskBytes s t (ctx.get .rsp).toNat (leBytes 8 a)) ∧
  (if g.result then ((ctx.get .rax).msb = false → j = k + 1) ∧ ((ctx.get .rax).msb = true → j = k)
   else j = k)

/-- Source descriptor and continuation of the `k`-th `dup2` (`0x404467`, `0x40448a`, `0x4044ad`). -/
def dup2Src (k : Nat) : Nat := if k = 0 then 2 else 5
def dup2Ret (k : Nat) : Nat := if k = 0 then 0x40446c else if k = 1 then 0x40448f else 0x4044b2

/-- The `dup2` wrapper (`0x400180`) up to its `SYSCALL` at `0x400190`. -/
def dup2WrapperPcs : List Nat := [0x400180, 0x400182, 0x400185, 0x400188, 0x40018b, 0x400190]

def dup2Regs (k : Nat) : ArmRegs :=
  { rdi := some (dup2Src k), rsi := some k, r14 := true, ret := some (dup2Ret k) }

/-- The measured positions of the forked gate copy from the fork's return (`0x400216`, RAX = 0)
through its three `dup2` calls, with stage `k` (the `dup2` it is working on). -/
def armRows : List (Nat × Nat × ArmRegs) :=
  [(0x400216, 0, { rax0 := true, base := true, ret := some 0x4037aa }),
   (0x4037aa, 0, { rax0 := true, base := true }),
   (0x4037ad, 0, { rax0 := true, zf := some true, sf := some false, base := true }),
   (0x4037b3, 0, { zf := some true, base := true }),
   (0x404444, 0, { base := true }), (0x40444b, 0, { base := true }),
   (0x404452, 0, { rdi := some 2, base := true }), (0x404455, 0, { rdi := some 2, base := true }),
   (0x404458, 0, { rdi := some 2, zf := some false, base := true }),
   (0x40445e, 0, { rdi := some 2, base := true }),
   (0x404465, 0, { rdi := some 2, r14 := true }),
   (0x404467, 0, { rdi := some 2, rsi := some 0, r14 := true }),
   (0x404475, 1, { r14 := true }), (0x404478, 1, { r14 := true }),
   (0x40447c, 1, { r14 := true, zf := some false }), (0x404482, 1, { r14 := true }),
   (0x404487, 1, { r14 := true, rsi := some 1 }),
   (0x40448a, 1, { r14 := true, rsi := some 1, rdi := some 5 }),
   (0x404498, 2, { r14 := true }), (0x40449b, 2, { r14 := true }),
   (0x40449f, 2, { r14 := true, zf := some false }), (0x4044a5, 2, { r14 := true }),
   (0x4044aa, 2, { r14 := true, rsi := some 2 }),
   (0x4044ad, 2, { r14 := true, rsi := some 2, rdi := some 5 })] ++
  ([0, 1, 2].flatMap fun k =>
    dup2WrapperPcs.map (fun pc => (pc, k, dup2Regs k)) ++
    [(0x400192, k, { r14 := true, ret := some (dup2Ret k), result := true }),
     (dup2Ret k, k, { r14 := true, result := true }),
     (dup2Ret k + 3, k, { r14 := true, result := true, sfRax := true })])

/-- A syscall wrapper: its instruction addresses through the `ret`, its `SYSCALL` and number. -/
structure Wrapper where
  pcs : List Nat
  sys : Nat
  nr : Nat

/-- Positions in a straight-line region, or inside one of its wrappers called from it. -/
def InRegion (s : KernelState) (t : Tid) (pcs : List Nat) (ws : List Wrapper) (r : Resume) : Prop :=
  (r.pending = false ∧ r.pc ∈ pcs) ∨
  ∃ w ∈ ws, ∃ ret ∈ pcs, taskBytes s t (r.ctx.get .rsp).toNat (leBytes 8 ret) ∧
    ((r.pending = false ∧ r.pc ∈ w.pcs) ∨
     (r.pending = true ∧ r.pc = w.sys + 2 ∧ ((r.ctx.get .rax).setWidth 32).toNat = w.nr))

/-- After the third `dup2`: `setresgid`, `setresuid`, five `prlimit64` and `execve`
(`0x4044bb..0x4046b6`, `ChildControl.exec_calls_in_order`). -/
def postPcs : List Nat :=
  [0x4044bb, 0x4044c3, 0x4044c7, 0x4044ca, 0x4044cd, 0x4044d2, 0x4044d5, 0x4044db, 0x4044e3,
   0x4044e7, 0x4044ea, 0x4044ed, 0x4044f2, 0x4044f5, 0x4044fb, 0x404507, 0x404513, 0x40451b,
   0x404520, 0x404525, 0x404528, 0x40452e, 0x40453a, 0x404546, 0x40454e, 0x404553, 0x404558,
   0x40455b, 0x404561, 0x40456d, 0x404579, 0x404581, 0x404586, 0x40458b, 0x40458e, 0x404594,
   0x40459e, 0x4045a6, 0x4045ae, 0x4045b6, 0x4045bb, 0x4045c0, 0x4045c3, 0x4045c9, 0x4045d3,
   0x4045db, 0x4045e3, 0x4045eb, 0x4045f0, 0x4045f5, 0x4045f8, 0x4045fe, 0x40460a, 0x404616,
   0x404622, 0x40462e, 0x40463a, 0x404646, 0x404652, 0x40465e, 0x40466a, 0x404676, 0x404682,
   0x40468e, 0x40469a, 0x4046a2, 0x4046a6, 0x4046ae, 0x4046b3, 0x4046b6]

def postWrappers : List Wrapper :=
  [⟨[0x4002c0, 0x4002c3, 0x4002c6, 0x4002c9, 0x4002ce, 0x4002d0], 0x4002ce, 119⟩,
   ⟨[0x4002a0, 0x4002a3, 0x4002a6, 0x4002a9, 0x4002ae, 0x4002b0], 0x4002ae, 117⟩,
   ⟨[0x400120, 0x400123, 0x400126, 0x400128, 0x40012b, 0x40012e, 0x400131, 0x400136, 0x400138],
     0x400136, 302⟩,
   ⟨[0x400240, 0x400247, 0x40024a, 0x40024d, 0x400250, 0x400255, 0x400257], 0x400255, 59⟩]

/-- The stage stubs and the status-byte reporter (`ChildControl.marker_excludes_exec`). -/
def failPcs : List Nat :=
  [0x405d3e, 0x405d41, 0x405d43, 0x405d46, 0x405d8b, 0x405d8e, 0x405d90, 0x405d93, 0x405d95,
   0x405d98, 0x405da9, 0x405dac, 0x405dae, 0x405db1, 0x405db8, 0x405dc0, 0x405dc8, 0x405dcd,
   0x405dd2, 0x405dd6, 0x405dd8, 0x405de0, 0x405de5, 0x405de7, 0x405df0, 0x405df5]

def failWrappers : List Wrapper :=
  [⟨[0x400160, 0x400163, 0x400166, 0x400169, 0x40016e, 0x400170], 0x40016e, 1⟩,
   ⟨[0x400350, 0x400355, 0x400357, 0x400359, 0x40035c, 0x40035f, 0x400362, 0x400367, 0x400369],
     0x400367, 231⟩,
   ⟨[0x4001a0, 0x4001a2, 0x4001a4, 0x4001a6, 0x4001a9, 0x4001ac, 0x4001af, 0x4001b4, 0x4001b6],
     0x4001b4, 34⟩]

/-- The measured position of the forked gate copy, given its table index `j`. -/
def ArmPosition (s : KernelState) (t : Tid) (j : Nat) (r : Resume) : Prop :=
  (r.pending = false ∧ ∃ row ∈ armRows, row.1 = r.pc ∧ row.2.2.holds s t r.ctx row.2.1 j) ∨
  (r.pending = true ∧ ∃ k < 3, r.pc = 0x400192 ∧ (dup2Regs k).holds s t r.ctx k j) ∨
  (j = 3 ∧ InRegion s t postPcs postWrappers r) ∨
  InRegion s t failPcs failWrappers r

/-- Forward facts at PID 1's measured fork site (`0x400214`, RAX = 57), the source of a child's
first edge: `gate_phase`'s session base in RBX (`0x44e040`), the fork wrapper's continuation
`0x4037aa` on the stack, the input and output descriptors 2 and 5 in the session record
(`+0x3040`, `+0x304c`), every PID-1 descriptor close-on-exec, and distinct pipes behind slots 2
and 5. The child starts from a copy of exactly this state. -/
def ForkSetupAt (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400214 → s.regValue .rax = 57 →
    (s.regValue .rbx).toNat = 0x44e040 ∧
    taskBytes s pid1 (s.regValue .rsp).toNat (leBytes 8 0x4037aa) ∧
    taskBytes s pid1 0x451080 (leBytes 4 2) ∧ taskBytes s pid1 0x45108c (leBytes 4 5) ∧
    (∀ fd flag, descriptorCloexec s pid1 fd = some flag → flag = true) ∧
    ∀ input output a b, descriptorFile? s pid1 2 = some input →
      descriptorFile? s pid1 5 = some output → input.target = .pipe a →
      output.target = .pipe b → a ≠ b

/-- The issued fork's setup, carried while PID 1's `fork` is pending (phase `.syscall`, selected or
not) up to the reply that creates the child: the saved context (RBX = the session record, the
return point `0x400216` after the `SYSCALL` at `0x400214`), the return word `0x4037aa` at the saved
RSP, the descriptor words 2 and 5 at `0x451080`/`0x45108c`, every PID-1 descriptor
close-on-exec, and distinct pipes behind slots 2 and 5. Captured at issue from `ForkSetupAt`. -/
def PendingForkAt (s : KernelState) : Prop :=
  ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
    Engine.syscallNumber entry.context = 57 →
    (entry.context.get .rbx).toNat = 0x44e040 ∧ entry.returnPoint.rip.toNat = 0x400216 ∧
    taskBytes s pid1 (entry.context.get .rsp).toNat (leBytes 8 0x4037aa) ∧
    taskBytes s pid1 0x451080 (leBytes 4 2) ∧ taskBytes s pid1 0x45108c (leBytes 4 5) ∧
    (∀ fd flag, descriptorCloexec s pid1 fd = some flag → flag = true) ∧
    ∀ input output a b, descriptorFile? s pid1 2 = some input →
      descriptorFile? s pid1 5 = some output → input.target = .pipe a →
      output.target = .pipe b → a ≠ b

/-- Pre-exec child setup, carried over the child incarnation from fork until `execve` or exit:
every resumable pre-exec child is at a measured position of the child arm with its table. -/
def ChildSetup (s : KernelState) : Prop :=
  ∀ t r, t ≠ pid1 → childExecutable s t ≠ some 4 → taskResume? s t = some r →
    ∃ j, SetupTable s t j ∧ ArmPosition s t j r

private theorem resume_of_pending {s : KernelState} {t : Tid}
    (ref : KernelData.PendingSyscall s.external t) :
    taskResume? s t = some ⟨true, ref.entry.returnPoint.rip.toNat, ref.entry.context⟩ := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup ref
  simp [taskResume?, found, phase]

private theorem low32_of_number {ctx : Machine.ThreadContext} {n : Nat} (small : n < 2 ^ 32)
    (number : Engine.syscallNumber ctx = BitVec.ofNat 64 n) :
    ((ctx.get .rax).setWidth 32).toNat = n := by
  have := congrArg BitVec.toNat number
  simp only [Engine.syscallNumber, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have lt : (ctx.get .rax).toNat % 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by decide))] at this
  simpa only [BitVec.toNat_setWidth] using this

/-- The projection at a pending child `dup2`: the stage row fixes its arguments, the table at
stage 0 gives slot 2's close-on-exec flag, and the later regions issue other numbers. -/
theorem ChildSetup.progress {s : KernelState} (setup : ChildSetup s) : ChildDup2Progress s := by
  intro tid child ref preExec number
  have low := low32_of_number (n := 33) (by decide) number
  obtain ⟨j, table, pos⟩ := setup tid _ child preExec (resume_of_pending ref)
  rcases pos with ⟨bad, _⟩ | ⟨_, k, lt, _, regs⟩ | ⟨_, region⟩ | region
  · cases bad
  · obtain ⟨_, _, _, _, _, rdi, rsi, _, _, jk⟩ := regs
    have hrdi := rdi _ rfl
    have hrsi := rsi _ rfl
    have jk : j = k := by simpa [dup2Regs] using jk
    subst jk
    simp only [Engine.syscallArguments, BitVec.toNat_setWidth]
    obtain ⟨task, tab, input, output, a, b, fin, fout, htask, htab, -, -, -, -, -, -, -, -, -, -, -,
      -, low2, -⟩ := table
    match j, lt with
    | 0, _ =>
      simp only [dup2Src] at hrdi hrsi
      left
      refine ⟨by simp [hrdi], by simp [hrsi], ?_⟩
      have slot := low2 (by decide)
      rw [Std.TreeMap.get?_eq_getElem?] at slot
      simp [descriptorCloexec, htask, htab, slot]
    | 1, _ =>
      simp only [dup2Src] at hrdi hrsi
      right
      exact ⟨by simp [hrdi], .inl (by simp [hrsi])⟩
    | 2, _ =>
      simp only [dup2Src] at hrdi hrsi
      right
      exact ⟨by simp [hrdi], .inr (by simp [hrsi])⟩
  · exfalso
    rcases region with ⟨bad, _⟩ | ⟨w, member, _, _, _, ⟨bad, _⟩ | ⟨_, _, nr⟩⟩
    · cases bad
    · cases bad
    · simp only [postWrappers, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> simp_all
  · exfalso
    rcases region with ⟨bad, _⟩ | ⟨w, member, _, _, _, ⟨bad, _⟩ | ⟨_, _, nr⟩⟩
    · cases bad
    · cases bad
    · simp only [failWrappers, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> simp_all

/-- A descriptor lookup through the actual table, with its entry. -/
private theorem descriptorFile_entry {s : KernelState} {tid : Tid} {fd : Nat} {file : OpenFile}
    (found : descriptorFile? s tid fd = some file) :
    ∃ task table entry, s.external.task? tid = some task ∧
      s.external.fileTable? task.fileTable = some table ∧
      table.descriptors.get? fd = some entry ∧
      s.external.openFiles.openFiles.get? entry.openFileId = some file := by
  unfold descriptorFile? at found
  cases ht : s.external.task? tid with
  | none => simp [ht] at found
  | some task =>
    cases htab : s.external.fileTable? task.fileTable with
    | none => simp [ht, htab] at found
    | some table =>
      cases he : table.descriptors.get? fd with
      | none =>
        rw [Std.TreeMap.get?_eq_getElem?] at he
        simp [ht, htab, he] at found
      | some entry =>
        simp only [ht, htab, he, Option.bind_eq_bind, Option.bind_some] at found
        exact ⟨task, table, entry, rfl, htab, he, found⟩

private theorem cloexec_entry {s : KernelState} {tid : Tid} {fd : Nat} {task table entry}
    (ht : s.external.task? tid = some task)
    (htab : s.external.fileTable? task.fileTable = some table)
    (he : table.descriptors.get? fd = some entry)
    (flag : descriptorCloexec s tid fd = some true) : entry.closeOnExec = true := by
  unfold descriptorCloexec at flag
  rw [Std.TreeMap.get?_eq_getElem?] at he
  simpa [ht, htab, he] using flag

/-- `ChildDup2Sources` from the progress component and the gate copy's table: a close-on-exec
slot 2 is the input pipe's read end (`ChildCopyTarget 2`), and slot 5 is the output pipe's write
end whether or not it is close-on-exec (`ChildCopyTarget 5`; `ChildStdio 5` is impossible). -/
theorem ChildDup2Progress.sources {s : KernelState} (gate : ChildGateFds s)
    (progress : ChildDup2Progress s) : ChildDup2Sources s := by
  intro tid child ref preExec number file held
  obtain ⟨task, table, entry, ht, htab, he, hf⟩ := descriptorFile_entry held
  have kept := gate tid task table _ entry file child ht preExec htab he hf
  rcases progress tid child ref preExec number with ⟨src, dst, flag⟩ | ⟨src, dst⟩
  · rw [src] at he kept
    rw [dst]
    have copy := kept.2 (cloexec_entry ht htab he (src ▸ flag))
    rcases copy with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, status, pipe⟩ | ⟨lo, _⟩
    · exact absurd bad (by decide)
    · exact absurd bad (by decide)
    · exact .inl ⟨rfl, status, pipe⟩
    · exact absurd lo (by decide)
  · rw [src] at kept
    cases flag : entry.closeOnExec with
    | false =>
      rcases kept.1 flag with ⟨bad, _⟩ | ⟨bad, _⟩
      · exact absurd bad (by decide)
      · rcases bad with bad | bad <;> exact absurd bad (by decide)
    | true =>
      rcases kept.2 flag with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, _, pipe, status⟩
      · exact absurd bad (by decide)
      · exact absurd bad (by decide)
      · exact absurd bad (by decide)
      · exact .inr ⟨dst, status rfl, pipe⟩

end Extra

end ProvableZdr.Gate.Proof
