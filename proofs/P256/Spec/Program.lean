import Prelude
import P256.Spec.Program.Extracted.Image

/-!
# P-256 call semantics

The machine-level contract of the 13 one-function entry points of `P256/program`, under
`P256.Spec.Program.Routines`: one `Routine` structure, one `ValidCall`, one `outputRegion` and one
`readOutput`, each taking the routine, and the status each failure returns. `Program/Functions.lean`
holds one `Routine` per wrapper: its entry, its stack budget, what its slices must hold, which of
them the function accepts, its output register, its result's size and its heap bound. Everything
that differs between the entry points is data in that routine, which the one `ValidCall` reads.
Each theorem's call premise is `ValidCall routine initial inputs`,
`inputs` the list of the call's byte arrays in the wrapper's slice order, such as
`ValidCall signingKeyTrySign initial [signingKey, msg]`, as the other release specifications write
it: `ValidCall` says that slices at the addresses of the pointer
table hold them (`ValidCallWithSlices`), and takes the output capacity and the heap length from R8
and the first stack argument rather than as arguments. `outputRegion` alone also takes the inputs,
because the result's size depends on them: 0 on a failure, and for `ProjectivePoint::add` one
byte for the identity against 65 for another point. Every frame lists the written regions in the
order the release specifications share: output, heap (`heapRegion`), the allocator's state
(`allocatorStateRegion`), the other static (`randomSourceRegion`), the stack (`callStack`), leaving
out the heap where a routine allocates nothing.

## Build

The image is built without p256's default `precomputed-tables` feature (`program/Cargo.toml`).
With it, the multiplications by the base point `G` use p256's basepoint table, which the first such
call fills: a written static that the frames of the 13 theorems do not list. The feature stays off,
though it is the crate's default, as the specifications use no precomputed basepoint table. Without
the table, no call has writable state beyond its output, its stack, the statics and the heap: the
image has no `.data` section (`program/layout.ld`), and a multiplication by `G` doubles and adds
like any other scalar multiplication.

## The wrappers

Each calls one public function of the crate, at one generic instance (`program/src/abi.rs`), as a
System V function `f(input, num_inputs, input_lens, output, capacity, heap, heap_len) -> u32`: the
`num_inputs` input slices given by a pointer table at RDI, their count in RSI and a length table at
RDX; an output buffer at RCX of `capacity` bytes, in R8; and the caller's heap at R9, `heap_len`
bytes, in the first stack argument, which the wrapper's bump allocator serves
(`program/src/arena.rs`). All 13 wrappers take their arguments through the pointer and length
tables: one input layout for every entry point lets one generic contract (`Routine`, `ValidCall`)
describe them all, rather than a wrapper layout per call shape. The wrapper only moves the caller's
bytes into the function's arguments, calls it, and moves its result out. It checks nothing: the
slices must be as many as the function's arguments, each the bytes of a value of its argument's Rust
type (a fixed size, such as the 32 bytes of a `FieldBytes`; 32 big-endian bytes in `1..n` for a
secret key or `NonZeroScalar`; a valid encoding where the wrapper builds a crate value such as a
`PublicKey`, an `AffinePoint` or a `Signature` with a crate decoder that is not the function itself;
one byte from 0 to 3 for a `RecoveryId`), and for `SigningKey::generate_from_rng` enough random
bytes to reach an accepted block; the output buffer must hold the result and the heap what the call
allocates; `ValidCall` requires all of it (`routine.arguments`, `routine.outputBytes`,
`routine.heapBytes`). Status 0 is success, and the output then holds the result's length as eight
little-endian bytes followed by the result; status 1 is the function's error, `None` or `false`, and
nothing is written to the output. Each function's error has its own named status
(`invalidSecretKeyStatus` and the others below), all 1. A function that cannot fail always returns
0, which its theorem does not state: the result is what it claims.

## What applies to every theorem

- each call starts afresh: a wrapper starts its allocator at the heap's first byte
  and empties the random source on entry,
  and a value one call computes is passed to another only as bytes, so reuse of one in-memory
  value across calls is not covered
- randomness: the caller supplies it as bytes, through a generator over one input slice
  (`ByteRng`, which `SigningKey::generate_from_rng` draws from); a request for more bytes than
  remain fails, consuming nothing, and the theorem of a call that draws them requires enough.
  getrandom's custom backend (`__getrandom_v03_custom`, `src/abi.rs`) serves an empty source,
  emptied on every entry; no entry point of this specification calls it
- allocation: a routine's `heapBytes` is 0 for a function that allocates nothing, else a bound on
  what the call allocates; the one-off host run of the stack budgets below also read the bump
  allocator's final offset of each call: within its bound on every call, and 0 for every routine
  whose bound is 0
- key material: the stack, the heap (`heapRegion`) and caller-saved registers may still hold
  secret scalars, nonces and key bytes after a call; the theorems say only where memory may change,
  not what is left there
- stack budgets: the extraction's estimate where it has one, else derived from the disassembly of
  `.text`; `Extracted/Symbols.lean` gives each estimate or the estimator's reason for none. Of the
  13 routines only `p256_secret_key_from_bytes` has an estimate, 560 bytes. For the other 12 the
  estimator stops at a site it does not resolve: a call through a register, the drop of a
  `Box<dyn Error>` source of a `signature::Error` (in `p256_signature_from_der`,
  `p256_signature_from_slice`, `p256_signing_key_try_sign`, `p256_verifying_key_recover_from_msg`
  and `p256_verifying_key_verify`); a recursive call, through alloc's `raw_vec::handle_error` (in
  `p256_public_key_to_sec1_bytes`); or a "stack allocation in a loop": a `jne` in core's
  `char::is_assigned` that jumps back to a `ret` (six routines). Each such budget is the deepest
  returning call path in the disassembly plus the same 128 bytes of slack as the extraction's
  estimates, the estimator's own count: a function's frame is every `push` and
  `sub rsp` it holds, each call adds the callee's depth and its 8-byte return address, and calls
  into functions that never return (the panic functions, `abi::outside`, the allocation-failure
  handlers, which reach no `ret`) are on no returning path. Resolving the estimator's stops and
  the calls through registers: the register calls are to `memcpy`, loaded from its `[rip+…]`
  slot; the jump tables' targets lie inside their function; `handle_error`'s cycle runs
  only through the allocation-failure handlers, which never return; the image holds no vtable
  of an error type (its `.rodata` function pointers are `Debug` formatters, `PadAdapter`'s
  `fmt::Write` methods and the `[rip+…]` slots of `memcpy`, `memset`, `memcmp` and core's panic,
  formatting and Unicode-table functions), so the drop of a `signature::Error`'s boxed source runs
  on no call; core's formatting functions (`fmt::write`, `Formatter::write_str`, the `Debug` and
  `Display` formatters, `char::is_assigned`) are on no returning call path, reached only through
  the panic functions, which never return; and the backward branches that span a `push` or
  `sub rsp` go around stack arguments pushed for one call and popped after it. Each routine's doc
  in `Program/Functions.lean` gives its depth and its deepest path. The budgets are constant:
  variable-length inputs and results live in the caller's buffers and heap, and no loop allocates
  stack. A one-off host run (not in the repository) on this image agrees: a loader mapped the
  extracted image's segments at their link addresses and ran 301 calls of the 13 routines on a
  painted stack, over the test tables and inputs up to 16 MiB messages, 8 MiB DER texts and raw
  signatures, and 1 MiB of random bytes. Of the 298 calls inside the contract (the other 3 pass a
  scalar of at least `n` and panic in `abi::outside`), none wrote below its routine's derived
  depth, and each routine's deepest call wrote its lowest byte within 32 bytes of that depth, in
  7 routines exactly at it. A call on a shorter path stays further above it: in the disassembly, a
  `Signature::from_slice` call rejected for its length returns before reading `r` and `s`, its
  lowest write 112 bytes below entry RSP, against a derived 528
- tables and null pointers: every pointer is nonzero, the tables, every slice and the output
  buffer, even where its region is empty or a rejected call never touches it; the wrappers read the
  pointer and length tables with Rust's `from_raw_parts`, which needs 8-byte alignment that
  `ValidTable` does not require (the compiled code reads them with plain loads)
- output on a rejected call: a call the function rejects (`routine.accepts`) writes nothing to the
  output, so it needs only the output pointer nonzero; the output's size, memory and separation are
  required only of an accepted call. The wrapper makes the output buffer a Rust slice before the
  function runs (`src/abi.rs`, `call`), but no instruction of a rejected call reads or writes it
- 4 GiB: every region must end strictly below `userAddressLimit` (2^32), since
  `MemoryRegion.Bounded` is strict on the end, so a caller above 4 GiB, as in a normal process, is
  outside the theorems
- SSE and string stride: `SupportedSSE` (part of `SupportedIntegerMachineState`) and unit string
  stride (part of `MachineRamUnitStrideDecodable`) are assumed; the disassembly of the extracted
  `.text` has no SSE or x87 instruction, no MXCSR or x87 control-word access, no `cpuid` and no
  `syscall`; its string instructions are `rep movsq` and `rep movsb` (the copies) and, in
  `memset`, `rep stosb` and `rep stosq`, all assumed to step one element at a time
- callee-saved: `CalleeSavedRegistersUnchanged` means the general-purpose registers RBX, RBP and
  R12 to R15, RSP being fixed by the return boundary; x87 and MXCSR state are not claimed
- timing: running time, independence of the run from secret values, and which addresses are read
  are not claimed
-/

set_option autoImplicit false

namespace P256.Spec.Program.Routines

open Prelude X86

/-! ## Machine conditions of every entry point -/

/-- The direction flag is clear, so string instructions advance their pointers. -/
abbrev DirectionFlagUnset (s : Machine.RamState) : Prop :=
  Prelude.RFLAGS.DirectionFlagClear s.RFLAGS

/-- Physical RAM contains every byte of each extracted section -/
def ProgramLoaded (s : Machine.RamState) : Prop :=
  ∀ address byte, Extracted.programSections.fetchByte address = some byte →
    s.external[address]? = some byte

/-- `address` is in an extracted section -/
def InProgram (address : BitVec 64) : Prop :=
  ∃ byte, Extracted.programSections.fetchByte address = some byte

/-- `address` is in the two page-table pages of Prelude's fixed identity mapping -/
def InPageTables (address : BitVec 64) : Prop :=
  (⟨0x1000, 0x2000⟩ : MemoryRegion).Contains address.toNat

/-- The return address in the slot at RSP is below the user address limit, outside the program -/
def ValidReturnAddress [Machine.Bindings] (s : Machine.RamState) : Prop :=
  ∃ boundary, nearReturn64Boundary s = .ok boundary ∧
    boundary.rip.toNat < userAddressLimit ∧ ¬ InProgram boundary.rip

/--
Preserve the general-purpose registers the caller expects to retain across the call, as required
by the System V x86-64 calling convention
-/
def CalleeSavedRegistersUnchanged (initial final : Machine.RamState) : Prop :=
  ∀ register ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
    final.regValue register = initial.regValue register

/--
The run never returns: every finite machine-step budget is exhausted before the return boundary,
as when the crate panics, since the wrapper's panic handler loops forever
-/
def NeverReturns [Machine.Bindings] (initial : Machine.RamState) : Prop :=
  ∃ boundary, nearReturn64Boundary initial = .ok boundary ∧ Prelude.Diverges boundary initial []

/--
The bump allocator's state, the first of the wrapper's two writable statics in its `.bss` at
0x300000 (`program/layout.ld`), as the linker lays it out in the extracted image: the caller's heap
address, length and offset (`HEAP`, `src/arena.rs`, 24 bytes at 0x300000). Every entry point sets
it on entry, before reading it; it lies below `userAddressLimit`, above the image
-/
def allocatorStateRegion : MemoryRegion := ⟨0x300000, 0x18⟩

/--
The second writable static, right after the allocator's state: the address and length of the
caller's random bytes that getrandom's custom backend hands out (`RANDOM`, `src/abi.rs`, 16 bytes
at 0x300018). Every entry point empties it on entry; no entry point of this specification reads it
afterwards
-/
def randomSourceRegion : MemoryRegion := ⟨0x300018, 0x10⟩

/-! ## Entry points -/

/--
One wrapper: everything about its call that the one `ValidCall`, `outputRegion` and `readOutput`
read. All of it differs between the entry points but the output register, which every wrapper's
signature puts in RCX
-/
structure Routine where
  /-- Address of the routine's first instruction -/
  entryAddress : BitVec 64
  /-- Stack budget in bytes below entry RSP that a valid call provides; it may exceed the use -/
  minStackBytes : Nat
  /--
  What the slices must hold to be the bytes of values of the Rust arguments, a premise of
  `ValidCall` the wrapper does not check
  -/
  arguments : Array ByteArray → Bool
  /--
  Whether the function succeeds on the slices' contents, so that the call writes its output: its
  model's success; `true` everywhere for a function that cannot fail
  -/
  accepts : Array ByteArray → Bool
  /--
  The register holding the output buffer's address, where `outputRegion` and `readOutput` find
  it: RCX, the fourth System V argument, in every wrapper's signature (`program/src/abi.rs`)
  -/
  outputPointer : Syntax.Reg
  /-- The bytes of the result its model gives on the slices' contents, 0 for a failure -/
  outputBytes : Array ByteArray → Nat
  /--
  The heap bytes a call with this many slices needs: a bound on what it allocates, 0 for a function
  that allocates nothing; only the number of slices, not their contents, changes it
  -/
  heapBytes : Nat → Nat

/-- The status `SecretKey::from_bytes` returns for its `elliptic_curve::Error`: 1 -/
def invalidSecretKeyStatus : BitVec 32 := 1

/-- The status `PublicKey::from_sec1_bytes` returns for its `elliptic_curve::Error`: 1 -/
def invalidPublicKeyStatus : BitVec 32 := 1

/-- The status `DecodePublicKey::from_public_key_der` returns for its `spki::Error`: 1 -/
def invalidPublicKeyDerStatus : BitVec 32 := 1

/-- The status `Verifier::verify` returns for its `signature::Error`, a signature that fails: 1 -/
def invalidSignatureStatus : BitVec 32 := 1

/-- The status `VerifyingKey::recover_from_msg` returns for its `signature::Error`: 1 -/
def recoveryErrorStatus : BitVec 32 := 1

/-- The status `Signature::from_der` returns for its `signature::Error`: 1 -/
def invalidDerSignatureStatus : BitVec 32 := 1

/-- The status `Signature::from_slice` returns for its `signature::Error`: 1 -/
def invalidSignatureBytesStatus : BitVec 32 := 1

/-- The bytes of a model's result, 0 for its failure: `outputBytes` of a routine that can fail -/
def resultBytes : Option ByteArray → Nat
  | some bytes => bytes.size
  | none => 0

/-- One input slice in memory -/
structure Input where
  /-- Address of the slice's first byte, the word in its pointer-table entry -/
  address : BitVec 64
  /-- The slice's bytes in address order; their number is the word in its length-table entry -/
  bytes : ByteArray

/-- The bytes of the slice `input` -/
def Input.region (input : Input) : MemoryRegion := ⟨input.address.toNat, input.bytes.size⟩

/-- The slices' contents, in order -/
def inputBytes (slices : Array Input) : Array ByteArray := slices.map Input.bytes

/-- Table of `count` eight-byte slice addresses supplied through the System V RDI argument -/
def pointerTable (s : Machine.RamState) (count : Nat) : MemoryRegion :=
  registerRegion s .rdi (8 * count)

/-- Table of `count` eight-byte slice lengths supplied through the System V RDX argument -/
def lengthTable (s : Machine.RamState) (count : Nat) : MemoryRegion :=
  registerRegion s .rdx (8 * count)

/-- The eight-byte entry `i` of a table, counting from zero at the table's start -/
def tableEntry (table : MemoryRegion) (i : Nat) : MemoryRegion := ⟨table.start + 8 * i, 8⟩

/-- Validity conditions on a table in memory, at a non-null address -/
def ValidTable (table : MemoryRegion) : Prop :=
  table.start ≠ 0 ∧
  table.Bounded

/--
Validity conditions on input slice `i`: entry `i` of the pointer table holds its address, entry
`i` of the length table holds its length, and its bytes are in memory at that non-null address
-/
def ValidInput (s : Machine.RamState) (slices : Array Input) (i : Fin slices.size) : Prop :=
  let slice := slices[i]
  (tableEntry (pointerTable s slices.size) i).Word64At s.external slice.address ∧
  (tableEntry (lengthTable s slices.size) i).Word64At s.external
    (BitVec.ofNat 64 slice.bytes.size) ∧
  slice.address ≠ 0 ∧
  slice.region.Bounded ∧
  slice.region.HasBytes s.external slice.bytes

/--
Validity conditions on the slices in memory: the pointer table, the length table, and every slice
are valid
-/
structure ValidInputs (s : Machine.RamState) (slices : Array Input) : Prop where
  pointerTableValid : ValidTable (pointerTable s slices.size)
  lengthTableValid : ValidTable (lengthTable s slices.size)
  slicesValid : ∀ i, ValidInput s slices i

/-- The regions a call only reads: the pointer table, the length table, and every slice -/
def readRegions (s : Machine.RamState) (slices : Array Input) : List MemoryRegion :=
  pointerTable s slices.size :: lengthTable s slices.size :: (slices.map Input.region).toList

/--
The bytes a call on `inputs` writes to the output buffer at the routine's output register: the
result's length, then the result, `8 + routine.outputBytes` bytes
-/
def outputRegion (routine : Routine) (s : Machine.RamState) (inputs : List ByteArray) :
    MemoryRegion :=
  registerRegion s routine.outputPointer (8 + routine.outputBytes inputs.toArray)

/-- Validity conditions on the bytes of the output buffer the call writes: at a nonzero address -/
def ValidOutput (routine : Routine) (s : Machine.RamState) (inputs : List ByteArray) : Prop :=
  let region := outputRegion routine s inputs
  region.start ≠ 0 ∧
  region.Bounded ∧
  region.Allocated s.external

/--
The seventh System V argument, the heap's length: the eight bytes above the return address, the
first stack argument
-/
def heapLengthSlot (s : Machine.RamState) : MemoryRegion :=
  ⟨(s.regValue .rsp).toNat + Stack.returnAddressBytes, 8⟩

/--
The stack a call may use: `routine.minStackBytes` below entry RSP, the return address at RSP and
the heap length above it. It is `Stack.region s routine.minStackBytes`, the stack region the other
release specifications put in their frames, extended by the 8-byte slot of the heap length, the
seventh argument, which the callee owns under System V and which no other specification's wrappers
have; it stands last in every frame, where they put `Stack.region`
-/
def callStack (routine : Routine) (s : Machine.RamState) : MemoryRegion :=
  Stack.region s routine.minStackBytes (Stack.returnAddressBytes + 8)

/--
The caller's heap, given by its address in R9: the `routine.heapBytes` bytes the call may allocate
from its start, for the slice count in RSI, which `ValidCall` requires to be the number of inputs
-/
def heapRegion (routine : Routine) (s : Machine.RamState) : MemoryRegion :=
  registerRegion s .r9 (routine.heapBytes (s.regValue .rsi).toNat)

/--
The alignment the caller gives the heap's start: 8 bytes, a multiple of the alignment of every
block the 13 calls request, read from the image, where the bump allocator (`src/arena.rs`) is
inlined at each allocation: the image's one allocation, sec1's `EncodedPoint::to_bytes` inlined in
`PublicKey::to_sec1_bytes`, takes a `Box<[u8]>` at alignment 1. The allocator rounds each block's
address, not its offset, up to the block's alignment, so from a start that is a multiple of 8 no
block gains padding, and each `heapBytes` bound holds as measured.
-/
def heapAlignment : Nat := 8

/--
Validity conditions on the caller's heap of `length` bytes, the heap length argument: it is at least
what the call allocates (`heapRegion`, `routine.heapBytes` bytes); when the call allocates, the
heap's start in R9 is nonzero (the allocator's first block is the heap's start, and Rust takes a
null block for an allocation failure) and a multiple of `heapAlignment`, and the whole heap,
`length` bytes from R9, ends below `userAddressLimit` (so the allocator's end address does not
overflow); and the bytes the call needs are RAM. A call that allocates nothing needs nothing of R9
or of `length`.
-/
def ValidHeap (routine : Routine) (s : Machine.RamState) (length : Nat) : Prop :=
  (heapRegion routine s).size ≤ length ∧
  (0 < (heapRegion routine s).size →
    (s.regValue .r9).toNat ≠ 0 ∧ (s.regValue .r9).toNat % heapAlignment = 0 ∧
      (registerRegion s .r9 length).Bounded) ∧
  (heapRegion routine s).Allocated s.external

/--
The written regions are pairwise disjoint, and each avoids every region the call only reads, the
program, and the page tables. The regions the call only reads may overlap one another.
-/
def MemorySeparation {n : Nat} (written : Vector MemoryRegion n) (read : List MemoryRegion) :
    Prop :=
  MemoryRegion.PairwiseDisjoint written ∧
  ∀ region ∈ written,
    (∀ other ∈ read, other.Disjoint region) ∧
    region.Avoids fun address => InProgram address ∨ InPageTables address

/--
Validity conditions for a System V call to the wrapper `routine` on the byte arrays `inputs`, in
the wrapper's slice order, held by the slices `slices` at the addresses the pointer table gives:
the pointer table, the slice count and the length table are supplied through RDI, RSI and RDX,
the output buffer and its capacity through RCX and R8, the heap through R9 and its length through
the first stack argument. What the wrapper would otherwise have to check is required here: the
slices are as many as the Rust function's arguments and each holds a value of its argument's Rust
type (`routine.arguments`, which for `SigningKey::generate_from_rng` also asks for enough random
bytes), the capacity in R8 holds the result (`8 + routine.outputBytes`), and the heap length what
the call allocates (`routine.heapBytes`). The wrapper checks none of them, so on other calls its
behaviour is not specified.

The output is staged: every call needs the output pointer nonzero (`outputNonzero`), but its size,
memory and separation are required only of a call the function accepts (`routine.accepts`), since a
rejected call writes nothing to the output (`program/src/abi.rs`, `call`). The heap, the two
statics and the stack are written by every call, accepted or not, so they are kept apart from one
another and from every region the call reads (`separation`); an accepted call also keeps the output
apart from them (`outputSeparationIfAccepted`). The regions the call only reads may overlap one
another. Written regions are listed in one order everywhere: output, heap, allocator state, other
statics, stack.
-/
structure ValidCallWithSlices [Machine.Bindings] (routine : Routine) (s : Machine.RamState)
    (inputs : List ByteArray) (slices : Array Input) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  atEntryPoint : s.RIP = routine.entryAddress
  countArgumentMatchesInputs : (s.regValue .rsi).toNat = inputs.length
  argumentsValid : routine.arguments inputs.toArray = true
  slicesHoldInputs : inputBytes slices = inputs.toArray
  inputsInMemory : ValidInputs s slices
  outputNonzero : (outputRegion routine s inputs).start ≠ 0
  outputSufficesIfAccepted : routine.accepts inputs.toArray = true →
    8 + routine.outputBytes inputs.toArray ≤ (s.regValue .r8).toNat
  outputInMemoryIfAccepted : routine.accepts inputs.toArray = true →
    ValidOutput routine s inputs
  heapInMemory :
    ∃ length, (heapLengthSlot s).Word64At s.external length ∧ ValidHeap routine s length.toNat
  allocatorStateInMemory : allocatorStateRegion.Allocated s.external
  randomSourceInMemory : randomSourceRegion.Allocated s.external
  stackAvailable : Stack.Valid s routine.minStackBytes ∧ (callStack routine s).Bounded
  separation :
    MemorySeparation
      #v[heapRegion routine s, allocatorStateRegion, randomSourceRegion, callStack routine s]
      (readRegions s slices)
  outputSeparationIfAccepted : routine.accepts inputs.toArray = true →
    MemorySeparation
      #v[outputRegion routine s inputs, heapRegion routine s, allocatorStateRegion,
        randomSourceRegion, callStack routine s]
      (readRegions s slices)
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to the wrapper `routine` on the byte arrays `inputs`, in
the wrapper's slice order: some slices holding them, at the addresses the pointer table at RDI
gives, meet `ValidCallWithSlices`. The slices' addresses are data in memory, not arguments of the
theorems, so they are named here; the table's words determine them.
-/
def ValidCall [Machine.Bindings] (routine : Routine) (s : Machine.RamState)
    (inputs : List ByteArray) : Prop :=
  ∃ slices : Array Input, ValidCallWithSlices routine s inputs slices

/-- The byte at `address` of final memory, or the fault for a missing byte -/
def readByte (final : Machine.RamState) (address : Nat) : Except Machine.Fault UInt8 :=
  let word := BitVec.ofNat 64 address
  match final.external[word]? with
  | some byte => .ok byte
  | none => .error (.unmappedMemory word)

/--
Reads the result from final memory at the initial output pointer, in the routine's output register:
its length from the first eight bytes, little-endian, then that many bytes. Returns
`.error (.unmappedMemory address)` for the first missing byte.
-/
def readOutput (routine : Routine) (initial final : Machine.RamState) :
    Except Machine.Fault ByteArray := do
  let start := (initial.regValue routine.outputPointer).toNat
  let length ← (List.range 8).foldrM
    (fun i value => do return value * 256 + (← readByte final (start + i)).toNat) 0
  let bytes ← (List.range length).mapM fun i => readByte final (start + 8 + i)
  return ⟨bytes.toArray⟩

end P256.Spec.Program.Routines
