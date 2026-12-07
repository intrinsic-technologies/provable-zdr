import ProvableZdr.Spec.Statements
import ProvableZdr.Spec.Llama2c.Basic

/-! The v4 call, mapping, exit and instruction rules on the gate kernel pin.
The two trace traversals also stop at the new broken-invariant result. -/
namespace ProvableZdr.Spec.Llama2c
open LinuxUser LinuxUserPrelude Llama2c

/-! ## A4. System calls and their argument rules (design §4.1; census
`evidence/llama2c/syscalls/summary.json`) -/

/-- x86-64 numbers of the calls the engine may complete. -/
def SYS_read : Nat := 0
def SYS_write : Nat := 1
def SYS_open : Nat := 2
def SYS_close : Nat := 3
def SYS_lseek : Nat := 8
def SYS_mmap : Nat := 9
def SYS_mprotect : Nat := 10
def SYS_munmap : Nat := 11
def SYS_brk : Nat := 12
def SYS_ioctl : Nat := 16
def SYS_readv : Nat := 19
def SYS_writev : Nat := 20
def SYS_arch_prctl : Nat := 158
def SYS_set_tid_address : Nat := 218
def SYS_exit_group : Nat := 231

/-- The fifteen allowed numbers: design §4.1's fourteen, and `write` on fds 1 and 2 (in the binary,
not reached in chat mode). -/
def allowedNumbers : List Nat :=
  [SYS_read, SYS_write, SYS_open, SYS_close, SYS_lseek, SYS_mmap, SYS_mprotect, SYS_munmap,
    SYS_brk, SYS_ioctl, SYS_readv, SYS_writev, SYS_arch_prctl, SYS_set_tid_address,
    SYS_exit_group]

/-- `O_RDONLY | O_LARGEFILE`: the flags musl's `fopen("rb")` and `open(O_RDONLY)` pass (0x8000). -/
def openFlagsRO : BitVec 64 := 0x8000
def SEEK_CUR : BitVec 64 := 1
def SEEK_END : BitVec 64 := 2
def PROT_NONE : BitVec 64 := 0
def PROT_READ : BitVec 64 := 1
/-- `PROT_READ | PROT_WRITE`. -/
def PROT_RW : BitVec 64 := 3
def MAP_PRIVATE : BitVec 64 := 0x02
/-- `MAP_PRIVATE | MAP_ANONYMOUS`. -/
def MAP_PRIVATE_ANON : BitVec 64 := 0x22
/-- `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`: mallocng's guard page over the brk area. -/
def MAP_PRIVATE_ANON_FIXED : BitVec 64 := 0x32
/-- fd −1 as musl passes it (`(long)-1`). -/
def fdNone : BitVec 64 := BitVec.allOnes 64
def TIOCGWINSZ : BitVec 64 := 0x5413
def ARCH_SET_FS : BitVec 64 := 0x1002

/-- The descriptor numbers are fixed: fds 0-2 are open and descriptors are allocated lowest
first, so the checkpoint is fd 3 and the tokenizer fd 4 (design §4.1). -/
def fdIn (fd : BitVec 64) (allowed : List Nat) : Bool := allowed.any (fd == BitVec.ofNat 64 ·)

/-- The two mmap shapes (design §4.1, row 9): the checkpoint, whole, read-only and private, at
fd 3; or anonymous private memory for mallocng, `PROT_NONE` or `PROT_READ | PROT_WRITE`, with or
without `MAP_FIXED`. Never `PROT_EXEC`, never `MAP_SHARED`. -/
def mmapOk (a : Syscalls.RawArguments) : Bool :=
  (a.arg1 == 0 && a.arg2 == BitVec.ofNat 64 ckptLen && a.arg3 == PROT_READ &&
      a.arg4 == MAP_PRIVATE && a.arg5 == 3 && a.arg6 == 0) ||
    ((a.arg3 == PROT_NONE || a.arg3 == PROT_RW) &&
      (a.arg4 == MAP_PRIVATE_ANON || a.arg4 == MAP_PRIVATE_ANON_FIXED) &&
      a.arg5 == fdNone && a.arg6 == 0)

/-- The register rules of design §4.1, call by call (v5.1: `lseek` also on stdin with
`SEEK_CUR`, any offset). Every other number is refused. `open`'s
path is checked against memory (`OpenPathOk`), since `Ladder.Syscall` records no path bytes. -/
def argsOk (number : Nat) (a : Syscalls.RawArguments) : Bool :=
  if number = SYS_read then fdIn a.arg1 [0, 3, 4]
  else if number = SYS_write then fdIn a.arg1 [1, 2]
  else if number = SYS_open then a.arg2 == openFlagsRO
  else if number = SYS_close then fdIn a.arg1 [3, 4]
  else if number = SYS_lseek then
    (a.arg1 == 3 && a.arg2 == 0 && (a.arg3 == SEEK_CUR || a.arg3 == SEEK_END)) ||
      -- v5.1: musl's exit-time `lseek(0, -n, SEEK_CUR)` on stdin with unread buffered bytes;
      -- on the stdin pipe it returns ESPIPE and moves no data.
      (a.arg1 == 0 && a.arg3 == SEEK_CUR)
  else if number = SYS_mmap then mmapOk a
  else if number = SYS_mprotect then a.arg3 == PROT_RW
  else if number = SYS_munmap then true
  else if number = SYS_brk then true
  else if number = SYS_ioctl then a.arg1 == 1 && a.arg2 == TIOCGWINSZ
  else if number = SYS_readv then fdIn a.arg1 [0, 3, 4] && a.arg3 == 2
  else if number = SYS_writev then fdIn a.arg1 [1, 2] && decide (a.arg3.toNat ≤ 2)
  else if number = SYS_arch_prctl then a.arg1 == ARCH_SET_FS
  else if number = SYS_set_tid_address then true
  else if number = SYS_exit_group then a.arg1 == 0 || a.arg1 == 1
  else false

/-- A path as the kernel reads it: its bytes and the terminating NUL. -/
def cPath (path : String) : List UInt8 := path.toUTF8.toList ++ [0]

/-- The path argument at `address`, read in the caller's address space in the state before the
call completes, is exactly `/m` or `/t`. -/
def OpenPathOk (s : KernelState) (address : BitVec 64) : Prop :=
  ∃ space, s.external.currentSpace? = some space ∧
    ((space.readPrefix s.external.backing .read address.toNat 3).bytes = cPath "/m" ∨
      (space.readPrefix s.external.backing .read address.toNat 3).bytes = cPath "/t")

/-- A completed call `c`, in the state `before` it completed, is allowed: task `tid` made it, its
number and registers meet `argsOk`, and an `open` names `/m` or `/t`. -/
def CallOk (tid : Tid) (before : KernelState) (c : Ladder.Syscall) : Prop :=
  c.tid = tid ∧ argsOk c.number c.arguments = true ∧
    (c.number = SYS_open → OpenPathOk before c.arguments.arg1)

/-- `Ladder.syscalls`, with the state each call completes from: the same steps, decisions and
calls, so `(syscallsAt P s ds).map (·.2)` is `Ladder.syscalls P s ds`. -/
def syscallsAt (s : KernelState) : List Decision → List (KernelState × Ladder.Syscall)
  | [] => []
  | decision :: rest =>
    match LinuxUser.Engine.step P s decision with
    | .reject | .gap _ | .brokenInvariant _ => []
    | .next next events =>
      let calls := match decision with
        | .reply answers => ((Ladder.completedSyscall P s answers).map (s, ·)).toList
        | _ => []
      if (Ladder.exitStatus? events).isSome then calls else calls ++ syscallsAt next rest

/-! ## A4. What may be open, mapped and written -/

/-- Private, read-only mappings of the checkpoint; executable regions are confined to the initial image. -/
def MappedOnly (s₀ s : KernelState) (tid : Tid) (ckpt : FileId) : Prop :=
  ∀ task space, s.external.task? tid = some task → s.external.space? task.space = some space →
    (∀ start region page, space.regions.get? start = some region →
        region.kind.filePage? = some page →
        region.kind = .privateFile page ∧ page.file = ckpt ∧
          region.permissions.write = false ∧ region.permissions.execute = false) ∧
    (∀ address mapping, space.mappingAt? address = some mapping →
        mapping.permissions.execute = true →
        ∃ task₀ space₀ mapping₀, s₀.external.task? tid = some task₀ ∧
          s₀.external.space? task₀.space = some space₀ ∧
          space₀.mappingAt? address = some mapping₀ ∧ mapping₀.permissions.execute = true)

/-- The signals the claim allows to end the run: SIGSEGV only (D-L6). SIGBUS is excluded by the
fixed length, SIGFPE by the fixed divisors and the masked FP state. -/
def faultSignals : List Nat := [Signal.SIGSEGV]

/-- The allowed outcomes (D-L6): exit 0, exit 1, or a kill by SIGSEGV. -/
def Outcome (st : ExitStatus) : Prop :=
  st = .exited 0 ∨ st = .exited 1 ∨ ∃ sig ∈ faultSignals, ∃ core, st = .killed sig core

/-- `events` are task `tid`'s process ending with an allowed status, after at most the trap
events of that task that a fatal fault reports (`Engine.trapped`). -/
def ExitedAmong (s₀ : KernelState) (tid : Tid) (events : List Event) : Prop :=
  ∃ task st traps, s₀.external.task? tid = some task ∧ Outcome st ∧
    (∀ e ∈ traps, ∃ trap, e = .trap tid trap) ∧ events = traps ++ [.exit task.process st]

/-- A finite trace can stop after the task's traps while its fatal exit is still pending. -/
def ExitPrefixAmong (s₀ : KernelState) (tid : Tid) (events : List Event) : Prop :=
  (∃ task, s₀.external.task? tid = some task ∧
    ∀ e ∈ events, ∃ trap, e = .trap tid trap) ∨ ExitedAmong s₀ tid events

def cacheLineBytes : Nat := 64

/-- The forms the LOCK rule admits: LOCK read-modify-writes with a register or no source operand,
and XCHG with memory, at byte width. -/
def lockRuleByteForms : List X86.Syntax.Form :=
  [.ADC_LOCK_MEMb_GPR8, .ADD_LOCK_MEMb_GPR8, .AND_LOCK_MEMb_GPR8, .OR_LOCK_MEMb_GPR8,
    .SBB_LOCK_MEMb_GPR8, .SUB_LOCK_MEMb_GPR8, .XOR_LOCK_MEMb_GPR8, .CMPXCHG_LOCK_MEMb_GPR8,
    .XADD_LOCK_MEMb_GPR8, .DEC_LOCK_MEMb, .INC_LOCK_MEMb, .NEG_LOCK_MEMb, .NOT_LOCK_MEMb,
    .XCHG_MEMb_GPR8_0, .XCHG_MEMb_GPR8_1]

/-- The same at operand width (16, 32 or 64 bits). -/
def lockRuleWordForms : List X86.Syntax.Form :=
  [.ADC_LOCK_MEMv_GPRv, .ADD_LOCK_MEMv_GPRv, .AND_LOCK_MEMv_GPRv, .OR_LOCK_MEMv_GPRv,
    .SBB_LOCK_MEMv_GPRv, .SUB_LOCK_MEMv_GPRv, .XOR_LOCK_MEMv_GPRv, .CMPXCHG_LOCK_MEMv_GPRv,
    .XADD_LOCK_MEMv_GPRv, .DEC_LOCK_MEMv, .INC_LOCK_MEMv, .NEG_LOCK_MEMv, .NOT_LOCK_MEMv,
    .XCHG_MEMv_GPRv_0, .XCHG_MEMv_GPRv_1]

/-- The width of the rule form's memory access: 1 for byte forms, 8 for CMPXCHG8B, and for word
forms 8 with REX.W, else 2 with 0x66, else 4. `none` for every other form, which the rule does
not admit: the immediate forms, the BT forms (whose register bit offset moves the address),
CMPXCHG16B, and every form outside the LOCK class. -/
def lockWidth? (f : X86.Syntax.Form) (operand16 rexW : Bool) : Option Nat :=
  if lockRuleByteForms.contains f then some 1
  else if lockRuleWordForms.contains f then some (if rexW then 8 else if operand16 then 2 else 4)
  else if f == .CMPXCHG8B_LOCK_MEMq_1 then some 8
  else none

/-- The prefix fields the memory operand's address needs. -/
structure OperandPrefixes where
  operand16 : Bool := false
  address32 : Bool := false
  /-- An FS or GS segment override, whose base the rule does not read: it fails closed. -/
  fsOrGs : Bool := false
  rexW : Bool := false
  rexX : Bool := false
  rexB : Bool := false
  deriving DecidableEq, Repr

/-- Scan the legacy prefixes and REX from `position`, as lean-x86's `parsePrefixes` does (a REX
followed by a legacy prefix is dropped; the last REX before the opcode counts). Gives the fields
and the opcode's position; `none` on truncated bytes or more than `fuel` prefixes. -/
def scanPrefixes (bytes : ByteArray) : Nat → Nat → OperandPrefixes → Option (OperandPrefixes × Nat)
  | 0, _, _ => none
  | fuel + 1, position, state => do
    let byte ← X86.Decode.byteAt bytes position
    let legacy := { state with rexW := false, rexX := false, rexB := false }
    if byte == 0x66 then scanPrefixes bytes fuel (position + 1) { legacy with operand16 := true }
    else if byte == 0x67 then scanPrefixes bytes fuel (position + 1) { legacy with address32 := true }
    else if byte == 0x64 || byte == 0x65 then
      scanPrefixes bytes fuel (position + 1) { legacy with fsOrGs := true }
    else if byte == 0xf0 || byte == 0xf2 || byte == 0xf3 || byte == 0x26 || byte == 0x2e ||
        byte == 0x36 || byte == 0x3e then
      scanPrefixes bytes fuel (position + 1) legacy
    else if 0x40 ≤ byte && byte ≤ 0x4f then
      scanPrefixes bytes fuel (position + 1)
        { state with rexW := byte / 8 % 2 == 1, rexX := byte / 2 % 2 == 1, rexB := byte % 2 == 1 }
    else some (state, position)

/-- The little-endian `count` bytes at `position`, sign-extended to 64 bits (a displacement). -/
def signedAt (bytes : ByteArray) (position count : Nat) : Option (BitVec 64) := do
  let value ← (List.range count).foldrM (fun i acc => do
    let byte ← X86.Decode.byteAt bytes (position + i)
    return acc * 256 + byte) 0
  return (BitVec.ofNat (8 * count) value).signExtend 64

/-- The linear address and width of the memory operand of a rule form (`lockWidth?`), from the
instruction's bytes, the general registers (by encoding number, 0 = RAX … 15 = R15) and its RIP:
ModRM, then SIB and the displacement; RIP-relative addresses count from the next instruction,
which ends at the displacement, since no rule form has an immediate. `none` when the operand is a
register, the address is 32-bit (0x67) or FS/GS-relative, or the bytes are truncated: the rule then
does not admit the instruction. -/
def lockedAccess? (f : X86.Syntax.Form) (bytes : ByteArray) (gpr : Nat → BitVec 64)
    (rip : BitVec 64) : Option (BitVec 64 × Nat) := do
  let (pre, opcodeAt) ← scanPrefixes bytes 15 0 {}
  if pre.address32 || pre.fsOrGs then none
  let width ← lockWidth? f pre.operand16 pre.rexW
  let first ← X86.Decode.byteAt bytes opcodeAt
  let modrmAt := if first == 0x0f then opcodeAt + 2 else opcodeAt + 1
  let modrm ← X86.Decode.byteAt bytes modrmAt
  let mode := modrm / 64
  let rm := modrm % 8
  if mode == 3 then none
  let hasSib := rm == 4
  let sib ← if hasSib then X86.Decode.byteAt bytes (modrmAt + 1) else pure 0
  let dispAt := if hasSib then modrmAt + 2 else modrmAt + 1
  let ripRelative := mode == 0 && rm == 5
  let noBase := hasSib && mode == 0 && sib % 8 == 5
  let dispCount := if mode == 1 then 1 else if mode == 2 || ripRelative || noBase then 4 else 0
  let disp ← signedAt bytes dispAt dispCount
  let base : BitVec 64 :=
    if ripRelative then rip + BitVec.ofNat 64 (dispAt + dispCount)
    else if noBase then 0
    else gpr ((if hasSib then sib % 8 else rm) + if pre.rexB then 8 else 0)
  let index : BitVec 64 :=
    if hasSib then
      let register := sib / 8 % 8 + if pre.rexX then 8 else 0
      if register == 4 then 0 else gpr register <<< (sib / 64)
    else 0
  return (base + index + disp, width)

/-- The `width` bytes at `address` lie in one cache line (lean-x86-proofs' `InCacheLine` at 64-byte
lines): no split lock, so no #AC and no bus lock. -/
def inCacheLine (address : BitVec 64) (width : Nat) : Bool :=
  address.toNat / cacheLineBytes == (address.toNat + width - 1) / cacheLineBytes

/-- D-L7: a rule form whose memory access stays within one cache line. -/
def lockRuleAllows (f : X86.Syntax.Form) (bytes : ByteArray) (gpr : Nat → BitVec 64)
    (rip : BitVec 64) : Bool :=
  match lockedAccess? f bytes gpr rip with
  | some (address, width) => inCacheLine address width
  | none => false

/-- Whether form `f`, decoded from `bytes` at `rip` with registers `gpr`, is allowed: outside
today's `Forbidden`, or admitted by the LOCK rule. Everything else in `forbiddenForms` (CPUID,
RDTSC, HLT, the system and segment forms, the immediate and BT LOCK forms, …) stays forbidden. -/
def allowedAt (f : X86.Syntax.Form) (bytes : ByteArray) (gpr : Nat → BitVec 64)
    (rip : BitVec 64) : Bool :=
  !Forbidden f || lockRuleAllows f bytes gpr rip

/-- The general register with encoding number `n` (0 = RAX … 15 = R15). -/
def gprByNumber : Nat → X86.Syntax.Reg
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi
  | 7 => .rdi | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13
  | 14 => .r14 | _ => .r15

/-- The current task's general registers in state `s`. -/
def gprOf (s : KernelState) (n : Nat) : BitVec 64 :=
  (Machine.ThreadContext.capture s).get (gprByNumber n)

/-- `allowedAt` for the instruction at the current task's RIP in `s` (`fetchBytes`). -/
def AllowedIn (s : KernelState) (f : X86.Syntax.Form) : Prop :=
  allowedAt f (fetchBytes s) (gprOf s) (Machine.ThreadContext.capture s).RIP = true

/-- Today's `executedDecodes`, with the state before each instruction: for each `.run` decision
accepted along `Ladder.trace P s₀ ds`, the state and lean-x86's static decode of `fetchBytes` of
it. `(executedAt s₀ ds).map (·.2)` is `executedDecodes s₀ ds`. -/
def executedAt (s : KernelState) : List Decision →
    List (KernelState × Except String X86.Syntax.Form)
  | [] => []
  | decision :: rest =>
    match LinuxUser.Engine.step P s decision with
    | .reject | .gap _ | .brokenInvariant _ => []
    | .next next events =>
      let here := match decision with
        | .run _ => [(s, X86.Decode.selectForm features64 (fetchBytes s))]
        | _ => []
      if (Ladder.exitStatus? events).isSome then here else here ++ executedAt next rest

/-- Every executed instruction decodes, to a form outside `Forbidden` or to one the LOCK rule
admits in the state it executes in. Undecodable bytes are not allowed. -/
def ExecutedAllowedL2 (s₀ : KernelState) (ds : List Decision) : Prop :=
  ∀ p ∈ executedAt s₀ ds, ∃ f, p.2 = .ok f ∧ AllowedIn p.1 f


structure Llama2cConfig where
  elfSize : Nat

end ProvableZdr.Spec.Llama2c
