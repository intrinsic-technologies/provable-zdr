import ProvableZdr.Gate.Contracts.Coverage.BlockedWait
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers
import ProvableZdr.Gate.Contracts.CallSetup.ReverseData
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

/-- Syscall numbers at the 26 wrapper instructions in the measured release.
Some of these wrappers are only used by the child. -/
def syscallRows : List (Nat × Nat) := [
  (0x4000ae,34), (0x4000ce,0), (0x4000f6,16), (0x400115,293), (0x400136,302),
  (0x400155,318), (0x40016e,1), (0x400190,33), (0x4001b4,34), (0x4001da,41),
  (0x4001f3,42), (0x400214,57), (0x400232,3), (0x400255,59), (0x400270,61),
  (0x400295,62), (0x4002ae,117), (0x4002ce,119), (0x400306,9), (0x400328,228),
  (0x400349,230), (0x400367,231), (0x400386,2), (0x4003a6,2), (0x4003c6,2),
  (0x4003e6,2)]

theorem syscallRows_pcs : syscallRows.map Prod.fst = syscallPCs.map BitVec.toNat := by decide +kernel

/-- Facts about registers required by the PID-1 clauses of the frozen call policy. -/
structure Pid1CallRegisters (pc : BitVec 64) (nr : Nat) (a : Syscalls.RawArguments) : Prop where
  site : pc ∈ syscallPCs
  row : (pc.toNat,nr) ∈ syscallRows
  allowed : nr ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]
  socket : nr = 41 → a.arg1 = 40 ∧ a.arg2 = 0x80001 ∧ a.arg3 = 0
  kill : nr = 62 → a.arg2 = 9
  ioctl : nr = 16 → a.arg2.setWidth 32 = 0xc0200a00
  wait : nr = 61 → a.arg3 = 0 ∧ a.arg4 = 0
  openFlags : (nr = 2 → a.arg2 &&& 0x80000 != 0) ∧
    (nr = 257 → a.arg3 &&& 0x80000 != 0) ∧
    (nr = 293 → a.arg2 &&& 0x80000 != 0)

/-- Every PID-1 open/openat and pipe2 call carries `O_CLOEXEC` in its flags
argument.  The proposition is stated on the call so descriptor proofs can
consume it without unpacking the measured row. -/
def Pid1OpenFlagsCloexec (c : Call) : Prop :=
  (c.nr = 2 → c.args.arg2 &&& 0x80000 != 0) ∧
  (c.nr = 257 → c.args.arg3 &&& 0x80000 != 0) ∧
  (c.nr = 293 → c.args.arg2 &&& 0x80000 != 0)

/-- The program-position input consumed by the frozen `permittedCall` policy.
It records the measured syscall row and the register facts that are independent
of the kernel result.  File and child-process side conditions remain supplied
by the site-local call proof. -/
structure Pid1CallSite (e : Edge) (c : Call) : Prop where
  measured : ∃ pc, pc ∈ syscallPCs ∧ Pid1CallRegisters pc c.nr c.args
  openFlags : Pid1OpenFlagsCloexec c

/-- Every reached PID-1 call is required to expose its measured syscall row.
This is the named program-position premise for the machine-invariant policy
proof. -/
def Pid1CallSites (s : KernelState) : Prop :=
  ∀ {h : List Edge}, Reached installed h s →
    ∀ {d : Decision} {u : KernelState} {es : List Event} {c : Call},
    (Edge.mk s d u es).call = some c → c.tid = pid1 → Pid1CallSite (Edge.mk s d u es) c

/-- The saved return PC determines the issuing SYSCALL. RAX and the six
argument registers are interpreted in the saved context. The last conjunct is
about the flags the call returns with: Linux restores them from the saved R11
(`SyscallEntry.complete`), so it is stated on the completed context, for every
return value. -/
def MeasuredEntry (entry : SyscallEntry) : Prop :=
  ∃ pc, entry.returnPoint.rip = BitVec.add pc 2 ∧
    Pid1CallRegisters pc (Engine.syscallNumber entry.context).toNat (Engine.syscallArguments entry.context) ∧
    entry.context.get .rax = Engine.syscallNumber entry.context ∧
    ∀ v, (entry.complete v).RFLAGS.DF = 0

/-- What a saved PID-1 context must be, by task phase.

* A context parked by a switch is the capture of a reached, selected PID-1 state,
  or the completion of a measured call; either way its DF is clear.
* A pending or blocked call carries a measured entry. A blocked call is not `fork` (57): only
  a call that waits blocks. A VSOCK send wait retains the entry for scalar write (1).
* No PID-1 call is interrupted: only a pending signal interrupts a blocked call, and PID 1 has
  none (`Cleanup.Pid1SignalsQuiet`). An interrupted call could be rewound to its `SYSCALL`.
* PID 1 is not a starting clone and never calls `execve`, so it is in neither of those phases;
  both would resume it with a context that is not one of its own.
* The other phases save no user context. -/
def SavedCtx (phase : Task.Phase) : Prop :=
  match phase with
  | .parked ctx =>
      ((∃ h user, Reached installed h user ∧ Control.selected user ∧
        Machine.ThreadContext.capture user = ctx) ∨
      ∃ entry v, MeasuredEntry entry ∧ ctx = entry.complete v) ∧ ctx.RFLAGS.DF = 0
  | .syscall entry => MeasuredEntry entry
  | .blocked entry wait =>
      MeasuredEntry entry ∧ (Engine.syscallNumber entry.context).toNat ≠ 57 ∧
        ∀ it, wait = .socket (.vsock (.send it)) → (Engine.syscallNumber entry.context).toNat = 1
  | .interrupted _ _ => False
  | .starting _ _ | .exec => False
  | _ => True

/-- PID 1's user contexts, live and saved: while PID 1 runs user code
(`Control.selected`) the direction flag is clear, and its saved context is
`SavedCtx`. -/
def Pid1Ctx (s : KernelState) : Prop :=
  (Control.selected s → s.RFLAGS.DF = 0) ∧
  ∀ task, s.external.task? pid1 = some task → SavedCtx task.phase

/-- DF is clear whenever PID 1 runs user code. -/
theorem Pid1Ctx.df {s : KernelState} (ctx : Pid1Ctx s) (selected : Control.selected s) :
    s.RFLAGS.DF = 0 := ctx.1 selected

/-- The saved entry of a pending PID-1 call is measured. -/
theorem Pid1Ctx.pending {s : KernelState} (ctx : Pid1Ctx s) {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry) :
    MeasuredEntry entry := by
  have h := ctx.2 task found
  rw [phase] at h
  exact h

/-- The saved entry of a blocked PID-1 call is measured. -/
theorem Pid1Ctx.blocked {s : KernelState} (ctx : Pid1Ctx s) {task : Task} {entry : SyscallEntry}
    {wait : Wait} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait) : MeasuredEntry entry := by
  have h := ctx.2 task found
  rw [phase] at h
  exact h.1

/-- A blocked PID-1 call is not `fork`. -/
theorem Pid1Ctx.blocked_number {s : KernelState} (ctx : Pid1Ctx s) {task : Task}
    {entry : SyscallEntry} {wait : Wait} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait) :
    (Engine.syscallNumber entry.context).toNat ≠ 57 := by
  have h := ctx.2 task found
  rw [phase] at h
  exact h.2.1

/-- PID 1 can enter or retry a VSOCK send wait only for scalar write. -/
theorem Pid1Ctx.blocked_send_number {s : KernelState} (ctx : Pid1Ctx s)
    {task : Task} {entry : SyscallEntry} {it : SocketTransfer}
    (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry (.socket (.vsock (.send it)))) :
    (Engine.syscallNumber entry.context).toNat = 1 := by
  have saved := ctx.2 task found
  rw [phase] at saved
  exact saved.2.2 it rfl

theorem Pid1Ctx.sendWaitNumber {s : KernelState} (ctx : Pid1Ctx s) :
    SendWaitNumber s.external :=
  fun _ _ ⟨_, found, phase⟩ => ctx.blocked_send_number found phase

/-- No PID-1 call is interrupted. -/
theorem Pid1Ctx.not_interrupted {s : KernelState} (ctx : Pid1Ctx s) {task : Task}
    {entry : SyscallEntry} {code : Syscalls.Errno} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .interrupted entry code) : False := by
  have h := ctx.2 task found
  rw [phase] at h
  exact h

/-- A parked PID-1 context is a reached capture or a completed measured call, with DF clear. -/
theorem Pid1Ctx.parked {s : KernelState} (ctx : Pid1Ctx s) {task : Task}
    {saved : Machine.ThreadContext} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .parked saved) :
    ((∃ h user, Reached installed h user ∧ Control.selected user ∧
        Machine.ThreadContext.capture user = saved) ∨
      ∃ entry v, MeasuredEntry entry ∧ saved = entry.complete v) ∧ saved.RFLAGS.DF = 0 := by
  have h := ctx.2 task found
  rw [phase] at h
  exact h

private theorem load_df {input : Loader.Input} {launch : Loader.Launch} {choice : Loader.Choice}
    {tid : Tid} {s : KernelState}
    (loaded : (Loader.load P Qemu.image input launch choice tid).toOption = some s) :
    s.RFLAGS.DF = 0 := by
  cases q : Loader.load P Qemu.image input launch choice tid with
  | error err =>
    rw [q] at loaded
    simp only [Except.toOption] at loaded
    cases loaded
  | ok t =>
    rw [q] at loaded
    have eq : t = s := by simpa only [Except.toOption, Option.some.injEq] using loaded
    subst s
    rw [VM.load_ok_eq_build q (LinuxLemmas.gate_static Qemu.read_image)]
    simp [Loader.build, Loader.startThread, Machine.ThreadContext.installUser,
      Machine.ThreadContext.install, Machine.ThreadContext.capture,
      X86.RFLAGS_Type.DF, X86.UserProcess.Profile.initialState]
    change BitVec.extractLsb' 10 1 (514 : BitVec 64) = 0
    decide +kernel

private theorem boot_df {b s} (loaded : sBoot installed gateElf b = some s) :
    s.RFLAGS.DF = 0 := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  change (Loader.loadInit P Qemu.image b.arguments b.environmentOptions _ _ b.choice).toOption = some s at loaded
  exact load_df (LinuxLemmas.loadInit_load_some loaded)

theorem Pid1Ctx.boot {b s} (loaded : sBoot installed gateElf b = some s) : Pid1Ctx s := by
  obtain ⟨_, found, phase⟩ := (boot_pid1_process loaded).2
  refine ⟨fun _ => boot_df loaded, ?_⟩
  intro task observed
  cases Option.some.inj (found.symm.trans observed)
  simp [SavedCtx, phase]

/-- The state-only shadow stack has a reached history as its witness.
A forward step can extend this same witness. The write-caller bound is
on the next push address, before the CALL writes the eight-byte word. -/
structure Pid1Stack (s : KernelState) : Prop where
  frames : ∃ h, Reached installed h s ∧ LiveFrames h s ∧
    (Control.selected s → 0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
      Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
      ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot)
  write_caller_stack : Control.selected s → s.RIP.toNat ∈ gateDirectSources 0x400160 →
    0x408000 ≤ (pushAddr s).toNat ∧ (pushAddr s).toNat + 8 ≤ 0x554728

theorem Pid1Stack.boot {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : Pid1Stack s := by
  have rip : s.RIP = 0x400000 := (boot_machine (img := Img.image) rfl loaded).entry
  refine ⟨⟨[], Reached.boot ok loaded, LiveFrames.boot s, ?_⟩, ?_⟩
  · intro selected lo hi opcode
    rw [rip] at opcode
    have no : ¬ Qemu.image.byte (0x23000 + (0x400000 - 0x400000)) = 0xc3 := by decide
    exact (no (by simpa using opcode)).elim
  · intro selected source
    rw [rip] at source
    exact ((by decide : ¬ (0x400000 ∈ gateDirectSources 0x400160)) source).elim

def Pid1SiteNumbers (s : KernelState) : Prop :=
  ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
    ∀ nr, (Engine.syscallNumber entry.context).toNat = nr →
      ∃ pc, pc ∈ syscallPCs ∧ entry.returnPoint.rip = BitVec.add pc 2 ∧
        (pc.toNat, nr) ∈ syscallRows ∧
        entry.context.get .rax = Engine.syscallNumber entry.context

theorem pid1SiteNumbers_of_ctx {s : KernelState} (ctx : Pid1Ctx s) :
    Pid1SiteNumbers s := by
  intro task entry found phase nr number
  obtain ⟨pc, ret, regs, rax, _⟩ := ctx.pending found phase
  exact ⟨pc, regs.site, ret, number ▸ regs.row, rax⟩

end ProvableZdr.Gate.Proof.Coverage
