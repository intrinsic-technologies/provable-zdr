import ProvableZdr.Spec.Llama2c.TtyLaunch

/-!
# Spec v4 sanity checks (kernel-checked)

Concrete checks of the llama2.c statement's constants and decidable pieces: the header bytes and
the checkpoint length, the tokenizer bytes, argv, the gateway's pty input and what the model's tty
reads from it, the deployment record's limits, files and descriptors, the argument rules, and the
forbidden set with D-L7's LOCK rule. Nothing here needs the engine bytes.
-/

namespace ProvableZdr.Spec.Llama2c.Tests

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c


/-! ## A1. Constants, header and length -/

example : outMax = 13848 := by decide
example : header.length = hdrLen := by decide +kernel

/-- The 256 header bytes: "24ka" (0x616b3432 little-endian), version 2, dim 4096, hidden_dim
11008, 32 layers, 32 heads, 32 kv heads, vocab 32000, seq_len 4096, unshared classifier, group
size 64, then 215 zeros. -/
example : header =
    [0x32, 0x34, 0x6b, 0x61, 0x02, 0x00, 0x00, 0x00,
     0x00, 0x10, 0x00, 0x00, 0x00, 0x2b, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00,
     0x20, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x7d, 0x00, 0x00,
     0x00, 0x10, 0x00, 0x00,
     0x00,
     0x40, 0x00, 0x00, 0x00] ++ List.replicate 215 0 := by decide +kernel

/-- `headerOf` reproduces the first 256 bytes of the phase-0 synthetic checkpoint
`l2-data/llama2-7b-shape-L4-q80.bin` (4 layers, seq_len 512; hex from `xxd`), so the encoding is
`export.py --version 2`'s. -/
example : (headerOf { releaseConfig with nLayers := 4, seqLen := 512 }).take 41 =
    [0x32, 0x34, 0x6b, 0x61, 0x02, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x2b, 0x00, 0x00,
     0x04, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x7d, 0x00, 0x00,
     0x00, 0x02, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00] := by decide +kernel

/-- The Q8_0 layout gives the design's length: 7,160,348,928 bytes, 7,160,348,672 after the
header. -/
example : bodyLen = 7160348672 := by decide
example : ckptLen = 7160348928 := by decide

/-- The same formula gives the 4-layer synthetic file's exact size, 1,138,770,176 bytes (design
§1.2 row 7). -/
example : hdrLen + bodyLenOf { releaseConfig with nLayers := 4, seqLen := 512 } = 1138770176 := by
  decide

/-- runq.c's int products stay below 2^31 at this shape (design §1.2 row 6): the KV cache
`n_layers * seq_len * kv_dim` (runq.c:106) and the embedding `vocab_size * dim` (:204, :358). -/
example : releaseConfig.nLayers * releaseConfig.seqLen *
    (releaseConfig.dim * releaseConfig.nKvHeads / releaseConfig.nHeads) < 2 ^ 31 := by decide
example : releaseConfig.vocabSize * releaseConfig.dim < 2 ^ 31 := by decide
/-- Every divisor runq.c uses is nonzero and every tensor splits into whole groups. -/
example : releaseConfig.groupSize ≠ 0 ∧ releaseConfig.nHeads ≠ 0 ∧
    releaseConfig.dim % releaseConfig.groupSize = 0 ∧
    releaseConfig.hiddenDim % releaseConfig.groupSize = 0 := by decide

/-- The checkpoint takes 1,748,133 pages, the last one holding 256 bytes. -/
example : BackingStore.pageCount ckptLen = 1748133 := by decide

/-! ## The tokenizer -/

example : tokBytes.size = tokLen := by decide +kernel
/-- `max_token_length` (the first int32) is 27, the longest printed piece. -/
example : tokBytes.readLE 0 4 = maxPiece := by decide +kernel
/-- The first entry: score 0.0, length 5, "<unk>". -/
example : tokBytes.readLE 4 4 = 0 ∧ tokBytes.readLE 8 4 = 5 := by decide +kernel
example : tokBytes.toListFrom 12 5 = "<unk>".toUTF8.toList := by decide +kernel
example : tokPages = 106 := by decide +kernel

/-! ## argv -/

example : releaseArgv.length = 12 := by decide +kernel
example : releaseArgv.take 2 = [[0x72, 0x75, 0x6e, 0x71], [0x2f, 0x6d]] := by decide +kernel
/-- runq reads options in pairs from argv[2] (runq.c:1040-1055). -/
example : (releaseArgv.drop 2).length % 2 = 0 := by decide +kernel
/-- Neither `-i` nor `-y` (design §1.2 row 1), and no top-p option (row 3). -/
example : "-i".toUTF8.toList ∉ releaseArgv ∧ "-y".toUTF8.toList ∉ releaseArgv ∧
    "-p".toUTF8.toList ∉ releaseArgv := by decide +kernel
example : deployInputL2.envp = [] := rfl

/-! ## A2. The pty input -/

/-- The longest and the shortest prompts. -/
def longSys : List UInt8 := List.replicate promptCap 0x61
def longUser : List UInt8 := List.replicate promptCap 0x62
def hello : List UInt8 := [0x68, 0x65, 0x6c, 0x6c, 0x6f]

example : PromptOk longSys ∧ PromptOk longUser ∧ PromptOk [] ∧ PromptOk hello := by decide +kernel
example : ¬ PromptOk (List.replicate (promptCap + 1) 0x61) := by decide +kernel
example : ∀ b ∈ ttySpecial, ¬ PromptOk [0x61, b] := by decide +kernel

/-- Every request writes 1,025 bytes and queues 1,025 entries. -/
example : (gatewayBytes longSys longUser).length = inputLen ∧
    (gatewayBytes [] []).length = inputLen ∧ (gatewayBytes [] hello).length = inputLen := by
  decide +kernel
example : (gatewayInput longSys longUser).length = inputLen ∧
    (gatewayInput [] []).length = inputLen := by decide +kernel
example : padLen longSys longUser = 1 ∧ padLen [] [] = 1021 := by decide +kernel

/-- The queue is one `Tty.valid` tty can hold, in canonical mode, on a devpts slave. -/
example : (deploySlaveL2 longSys longUser).valid = true ∧ (deploySlaveL2 [] []).valid = true := by
  decide +kernel
example : (deploySlaveL2 hello hello).ptySlave = true ∧
    (deploySlaveL2 hello hello).canonical = true := by decide +kernel

/-- What the model's tty gives three reads of 1,024 bytes (musl's stdin buffer): the system line,
the user line, then end of file, which consumes the marker. The pad line is left unread. -/
def readsOk (sys user : List UInt8) : Bool :=
  match (deploySlaveL2 sys user).readInput 1024 1024 with
  | some (first, t1) =>
    first == sys ++ [0x0a] &&
    match t1.readInput 1024 1024 with
    | some (second, t2) =>
      second == user ++ [0x0a] &&
      match t2.readInput 1024 1024 with
      | some (third, t3) =>
        third.isEmpty &&
          t3.remainingInput == lineEntries (List.replicate (padLen sys user) padByte ++ [0x0a])
      | none => false
    | none => false
  | none => false

example : readsOk hello hello = true := by decide +kernel
example : readsOk [] [] = true := by decide +kernel
example : readsOk longSys longUser = true := by decide +kernel

/-! ## A3b. The deployment record -/

example : Loader.hostFailure (deployLaunchL2 1 [] [] []).host = none := by decide +kernel
example : (deployLaunchL2 1 [] [] []).limit? RLIMIT_NOFILE = some 5 ∧
    (deployLaunchL2 1 [] [] []).limit? RLIMIT_AS = some (12 * 2 ^ 30) ∧
    (deployLaunchL2 1 [] [] []).limit? RLIMIT_DATA = some (5 * 2 ^ 30) ∧
    (deployLaunchL2 1 [] [] []).limit? RLIMIT_STACK = some (16 * 2 ^ 20) ∧
    (deployLaunchL2 1 [] [] []).limit? RLIMIT_CORE = some 0 := by decide +kernel
example : (deployLaunchL2 1 [] [] []).uid = 65534 ∧ (deployLaunchL2 1 [] [] []).euid = 65534 ∧
    (deployLaunchL2 1 [] [] []).gid = 65534 ∧ (deployLaunchL2 1 [] [] []).egid = 65534 ∧
    (deployLaunchL2 1 [] [] []).secure = false := by decide +kernel
example : (deployLaunchL2 1 [] [] []).host.vdso = false := rfl

/-- fds 0, 1 and 2 are kept on the slave, fd 3 (the memfd) is closed at exec, and only the tty's
description remains. -/
example : keptTty? (deployLaunchL2 1 [] hello hello) 0 = some deployTty ∧
    keptTty? (deployLaunchL2 1 [] hello hello) 1 = some deployTty ∧
    keptTty? (deployLaunchL2 1 [] hello hello) 2 = some deployTty ∧
    keptFile? (deployLaunchL2 1 [] hello hello) 3 = none := by decide +kernel
example : (Loader.closeOnExec (deployLaunchL2 1 [] hello hello).inherited).2.openFiles.toList.map
    (·.1) = [0] := by decide +kernel

/-- The record passes the loader's inheritance checks (shown for a header-only checkpoint: the
check reads the tree's shape and page ids, not the body). -/
example : (Loader.inheritedFailure (deployLaunchL2 1 [] hello hello).inherited).isNone = true := by
  decide +kernel
example : (Loader.inheritedFailure (deployLaunchL2 1 [7, 7, 7] longSys longUser).inherited).isNone =
    true := by decide +kernel

/-- `/m` and `/t` resolve to the checkpoint and the tokenizer; the root is its own parent; no
other name resolves. -/
example : (engineTree []).root? = some rootId := by decide +kernel
example : (engineTree []).fileAt? "/m" = some ckptId ∧ (engineTree []).fileAt? "/t" = some tokId ∧
    (engineTree []).fileAt? "/dev/null" = none ∧ (engineTree []).fileAt? "/x" = none := by
  decide +kernel

/-- The files read back their bytes from the record's backing (the checkpoint for a short body;
the tokenizer's first page boundary). -/
example : ((engineTree [1, 2, 3]).contents.get? ckptId).bind
    (fun c => c.read (engineBacking [1, 2, 3]) 0 259) = some (ckptBytes [1, 2, 3]) := by
  decide +kernel
example : ((engineTree []).contents.get? tokId).bind
    (fun c => c.read (engineBacking []) 4090 12) = some (tokBytes.toListFrom 4090 12) := by
  decide +kernel

/-! ## A4. The argument rules -/

/-- Registers, in the order of `Syscalls.RawArguments`. -/
def args (a1 a2 a3 a4 a5 a6 : BitVec 64) : Syscalls.RawArguments := ⟨a1, a2, a3, a4, a5, a6⟩

/-- The calls the phase-0 runs make (design §A.2; census `coverage`) are allowed. -/
example : ttyArgsOk SYS_read (args 0 0x417000 1024 0 0 0) = true ∧
    ttyArgsOk SYS_read (args 4 0x417000 1024 0 0 0) = true ∧
    ttyArgsOk SYS_readv (args 3 0x7ffe0000 2 0 0 0) = true ∧
    ttyArgsOk SYS_open (args 0x7ffe1000 0x8000 0o666 0 0 0) = true ∧
    ttyArgsOk SYS_open (args 0x7ffe1000 0x8000 0 0 0 0) = true ∧
    ttyArgsOk SYS_close (args 3 0 0 0 0 0) = true ∧ ttyArgsOk SYS_close (args 4 0 0 0 0 0) = true ∧
    ttyArgsOk SYS_lseek (args 3 0 2 0 0 0) = true ∧ ttyArgsOk SYS_lseek (args 3 0 1 0 0 0) = true ∧
    ttyArgsOk SYS_mmap (args 0 7160348928 1 2 3 0) = true ∧
    ttyArgsOk SYS_mmap (args 0 524292096 3 0x22 (BitVec.allOnes 64) 0) = true ∧
    ttyArgsOk SYS_mmap (args 0x418000 4096 0 0x32 (BitVec.allOnes 64) 0) = true ∧
    ttyArgsOk SYS_mprotect (args 0x418000 4096 3 0 0 0) = true ∧
    ttyArgsOk SYS_munmap (args 0x7f0000000000 4096 0 0 0 0) = true ∧
    ttyArgsOk SYS_brk (args 0 0 0 0 0 0) = true ∧
    ttyArgsOk SYS_ioctl (args 1 0x5413 0x7ffe2000 0 0 0) = true ∧
    ttyArgsOk SYS_writev (args 1 0x7ffe3000 2 0 0 0) = true ∧
    ttyArgsOk SYS_writev (args 2 0x7ffe3000 2 0 0 0) = true ∧
    ttyArgsOk SYS_arch_prctl (args 0x1002 0x417b00 0 0 0 0) = true ∧
    ttyArgsOk SYS_set_tid_address (args 0x417c00 0 0 0 0 0) = true ∧
    ttyArgsOk SYS_exit_group (args 0 0 0 0 0 0) = true ∧
    ttyArgsOk SYS_exit_group (args 1 0 0 0 0 0) = true := by decide

/-- Wrong arguments are refused: other descriptors, writable or creating opens, other lseeks,
executable, shared or other-file mappings, other ioctls, other exit statuses. -/
example : ttyArgsOk SYS_read (args 1 0 1024 0 0 0) = false ∧
    ttyArgsOk SYS_writev (args 0 0 2 0 0 0) = false ∧
    ttyArgsOk SYS_writev (args 3 0 2 0 0 0) = false ∧
    ttyArgsOk SYS_write (args 5 0 1 0 0 0) = false ∧
    ttyArgsOk SYS_open (args 0x7ffe1000 0x8001 0 0 0 0) = false ∧
    ttyArgsOk SYS_open (args 0x7ffe1000 0x8042 0o644 0 0 0) = false ∧
    ttyArgsOk SYS_close (args 0 0 0 0 0 0) = false ∧
    ttyArgsOk SYS_lseek (args 4 0 2 0 0 0) = false ∧
    ttyArgsOk SYS_lseek (args 3 (-1) 1 0 0 0) = false ∧
    ttyArgsOk SYS_mmap (args 0 7160348928 5 2 3 0) = false ∧
    ttyArgsOk SYS_mmap (args 0 7160348928 1 1 3 0) = false ∧
    ttyArgsOk SYS_mmap (args 0 7160348928 1 2 4 0) = false ∧
    ttyArgsOk SYS_mmap (args 0 4096 7 0x22 (BitVec.allOnes 64) 0) = false ∧
    ttyArgsOk SYS_mmap (args 0 4096 3 0x21 (BitVec.allOnes 64) 0) = false ∧
    ttyArgsOk SYS_mprotect (args 0x418000 4096 5 0 0 0) = false ∧
    ttyArgsOk SYS_ioctl (args 0 0x5413 0 0 0 0) = false ∧
    ttyArgsOk SYS_ioctl (args 1 0x5401 0 0 0 0) = false ∧
    ttyArgsOk SYS_arch_prctl (args 0x1001 0 0 0 0 0) = false ∧
    ttyArgsOk SYS_exit_group (args 2 0 0 0 0 0) = false := by decide

/-- Every number outside the fifteen is refused, whatever the registers: socket (41), connect
(42), clone (56), fork (57), execve (59), exit (60), kill (62), fcntl (72), poll (7), mremap (25),
clock_gettime (228), gettimeofday (96), futex (202), openat (257), unlink (87), rt_sigaction (13). -/
example : ∀ n ∈ [41, 42, 56, 57, 59, 60, 62, 72, 7, 25, 228, 96, 202, 257, 87, 13],
    ttyArgsOk n (args 1 2 3 4 5 6) = false := by decide
example : ∀ n < 512, n ∉ allowedNumbers → ttyArgsOk n (args 0 0 0 0 0 0) = false := by
  decide +kernel
example : allowedNumbers.length = 15 := by decide

example : cPath "/m" = [0x2f, 0x6d, 0] ∧ cPath "/t" = [0x2f, 0x74, 0] := by decide +kernel

/-! ## A4. The forbidden set and D-L7's LOCK rule -/

/-- No registers but the ones a test names. -/
def regs (assign : List (Nat × BitVec 64)) (n : Nat) : BitVec 64 :=
  ((assign.find? (·.1 == n)).map (·.2)).getD 0

/-- `lock cmpxchg %edx, 0x162cf(%rip)` at 0x401051 (musl 1.2.6 `exit`'s lock, in the phase-0
binary): RIP-relative from the next instruction, 0x401059 + 0x162cf = 0x417328, 4 bytes. -/
def cmpxchgRip : ByteArray := ⟨#[0xf0, 0x0f, 0xb1, 0x15, 0xcf, 0x62, 0x01, 0x00]⟩
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv cmpxchgRip (regs []) 0x401051 =
    some (0x417328, 4) := by decide
example : allowedAt .CMPXCHG_LOCK_MEMv_GPRv cmpxchgRip (regs []) 0x401051 = true := by decide

/-- `lock cmpxchg %rdx, 0xac38(%rip)` at 0x40c6c7 (`cgt_init`'s `vdso_func`): REX.W, 8 bytes at
0x40c6d0 + 0xac38 = 0x417308. -/
def cmpxchgRip64 : ByteArray := ⟨#[0xf0, 0x48, 0x0f, 0xb1, 0x15, 0x38, 0xac, 0x00, 0x00]⟩
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv cmpxchgRip64 (regs []) 0x40c6c7 =
    some (0x417308, 8) := by decide

/-- `xchg %edx, 0xe435(%rip)` at 0x408e71 (`__stdout_FILE`'s lock): 0x408e77 + 0xe435. -/
def xchgRip : ByteArray := ⟨#[0x87, 0x15, 0x35, 0xe4, 0x00, 0x00]⟩
example : lockedAccess? .XCHG_MEMv_GPRv_0 xchgRip (regs []) 0x408e71 = some (0x4172ac, 4) := by
  decide

/-- `lock or %esi, 0x1c(%rbx)` (mallocng's `a_or(&g->freed_mask)`): within a line, allowed; with
the field across a line boundary (0x1003e .. 0x10041), refused. -/
def lockOr : ByteArray := ⟨#[0xf0, 0x09, 0x73, 0x1c]⟩
example : lockedAccess? .OR_LOCK_MEMv_GPRv lockOr (regs [(3, 0x10000)]) 0 = some (0x1001c, 4) := by
  decide
example : allowedAt .OR_LOCK_MEMv_GPRv lockOr (regs [(3, 0x10000)]) 0 = true := by decide
example : allowedAt .OR_LOCK_MEMv_GPRv lockOr (regs [(3, 0x10022)]) 0 = false := by decide
/-- The last fitting offset and the first split one. -/
example : allowedAt .OR_LOCK_MEMv_GPRv lockOr (regs [(3, 0x10020)]) 0 = true := by decide
example : allowedAt .OR_LOCK_MEMv_GPRv lockOr (regs [(3, 0x10021)]) 0 = false := by decide

/-- `lock cmpxchg %ecx, (%r9)` (REX.B, mallocng `alloc_slot`). -/
def cmpxchgR9 : ByteArray := ⟨#[0xf0, 0x41, 0x0f, 0xb1, 0x09]⟩
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv cmpxchgR9 (regs [(9, 0x2a0040)]) 0 =
    some (0x2a0040, 4) := by decide
example : allowedAt .CMPXCHG_LOCK_MEMv_GPRv cmpxchgR9 (regs [(9, 0x2a007e)]) 0 = false := by decide

/-- `lock cmpxchg %r8d, 0x8c(%rdx)` (disp32). -/
def cmpxchgDisp32 : ByteArray := ⟨#[0xf0, 0x44, 0x0f, 0xb1, 0x82, 0x8c, 0x00, 0x00, 0x00]⟩
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv cmpxchgDisp32 (regs [(2, 0x5000)]) 0 =
    some (0x508c, 4) := by decide

/-- SIB and a negative disp8: `lock cmpxchg %ecx, -4(%rsi,%rcx,4)`; and REX.X: `(%rax,%r12,8)`. -/
def cmpxchgSib : ByteArray := ⟨#[0xf0, 0x0f, 0xb1, 0x4c, 0x8e, 0xfc]⟩
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv cmpxchgSib (regs [(6, 0x1000), (1, 3)]) 0 =
    some (0x1008, 4) := by decide
def cmpxchgSibX : ByteArray := ⟨#[0xf0, 0x42, 0x0f, 0xb1, 0x0c, 0xe0]⟩
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv cmpxchgSibX (regs [(0, 0x1000), (12, 2)]) 0 =
    some (0x1010, 4) := by decide

/-- Fail closed: an FS override, 32-bit addressing, or a register operand gives no access. -/
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv ⟨#[0x64, 0xf0, 0x0f, 0xb1, 0x0e]⟩ (regs []) 0 =
    none := by decide
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv ⟨#[0x67, 0xf0, 0x0f, 0xb1, 0x0e]⟩ (regs []) 0 =
    none := by decide
example : lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv ⟨#[0xf0, 0x0f, 0xb1, 0xce]⟩ (regs []) 0 = none := by
  decide

/-- The rule widens only forms that were forbidden; 31 of the 132 are admitted under it. -/
example : (lockRuleByteForms ++ lockRuleWordForms ++ [X86.Syntax.Form.CMPXCHG8B_LOCK_MEMq_1]).all
    forbiddenForms.contains = true := by decide +kernel
example : (lockRuleByteForms ++ lockRuleWordForms ++ [X86.Syntax.Form.CMPXCHG8B_LOCK_MEMq_1]).length = 31 := by
  decide

/-- Forms outside the rule stay forbidden however aligned their operand: CPUID, RDTSC, HLT
(musl's `a_crash`), INT, the immediate and BT LOCK forms, CMPXCHG16B. -/
example : ∀ f ∈ [X86.Syntax.Form.CPUID, .RDTSC, .HLT, .INT_IMMb, .ADD_LOCK_MEMv_IMMb,
      .OR_LOCK_MEMv_IMMz, .BTS_LOCK_MEMv_GPRv, .BTR_LOCK_MEMv_IMMb, .CMPXCHG16B_LOCK_MEMdq,
      .MOV_SEG_GPR16, .IN_AL_DX],
    allowedAt f lockOr (regs [(3, 0x10000)]) 0 = false := by decide +kernel
/-- Ordinary forms are allowed whatever the bytes. -/
example : allowedAt .MOV_GPRv_MEMv_1 lockOr (regs []) 0 = true ∧
    allowedAt .SYSCALL lockOr (regs []) 0 = true ∧
    allowedAt .XCHG_GPRv_GPRv lockOr (regs []) 0 = true := by decide

/-- lean-x86's decoder names the frozen binary's locked instructions as the rule expects (one
check per form; each takes about 40 s of kernel time). -/
example : (X86.Decode.selectForm features64 cmpxchgRip).toOption.any
    (· == .CMPXCHG_LOCK_MEMv_GPRv) = true := by decide +kernel
example : (X86.Decode.selectForm features64 lockOr).toOption.any (· == .OR_LOCK_MEMv_GPRv) =
    true := by decide +kernel
example : (X86.Decode.selectForm features64 xchgRip).toOption.any
    (fun f => f == .XCHG_MEMv_GPRv_0 || f == .XCHG_MEMv_GPRv_1) = true := by decide +kernel

/-- The allowed outcomes. -/
example : Outcome (.exited 0) ∧ Outcome (.exited 1) ∧ Outcome (.killed 11 true) := by
  refine ⟨.inl rfl, .inr (.inl rfl), .inr (.inr ⟨11, by decide, true, rfl⟩)⟩

end ProvableZdr.Spec.Llama2c.Tests
