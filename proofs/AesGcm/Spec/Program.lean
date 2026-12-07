import AesGcm.Spec.GCM
import AesGcm.Spec.Program.Extracted.Image
import Prelude.Memory
import Prelude.Execution
import Prelude.Invariant

/-!
# Calls to the extracted `aes-gcm` entry points

The machine contract of the 8 System V x86-64 C-ABI wrappers in `AesGcm/program/src/lib.rs`,
four for `Aes128Gcm` and four for `Aes256Gcm`. Every wrapper returns a status in EAX: 0 for
`Ok`, 1 for `Err`. Each takes the 16- or 32-byte key at RDI, the 12-byte nonce at RSI, and the
associated data at RDX with its length in RCX, then one of two shapes:

- `Separate`: the input at R8, a separate output at R9, and the input length in the first stack
  argument, the 8 bytes above the return address (`*_encrypt_inout_detached`,
  `*_decrypt_inout_detached`).
- `InPlace`: one buffer at R8 that is read and overwritten, with the length of its contents in R9
  (`*_encrypt_in_place`, `*_decrypt_in_place`). `*_encrypt_in_place` also takes the buffer's
  capacity, the bytes it may grow to, as the first stack argument.

The detached forms keep the tag next to the message: the encrypting wrappers write the tag right
after the ciphertext, and the decrypting ones read it right after the ciphertext. No wrapper
allocates: the program has no allocator and no writable static, and its image is only `.text`
and `.rodata`. Each call keys a fresh cipher, so reusing one keyed `AesGcm` across calls is not
covered.

The theorems describe the release build of `AesGcm/program` for `x86_64-unknown-none` at
x86-64-v1, with the `aes` feature only (`alloc`, `hazmat` and `zeroize` off), `aes` 0.9.4
configured by `--cfg aes_backend="soft"` (the 64-bit fixsliced software AES) and `polyval` 0.7.3
under `ghash` configured by `--cfg polyval_backend="soft"`, so no runtime CPU feature detection
is compiled in.
The stack may hold the expanded key, the hash subkey and keystream after a call.
Every pointer argument is non-null on every call, slices included, as Rust requires of a slice
even when it is empty. A caller whose memory lies above 4 GiB, as in a normal process, is outside
the theorems: every region a call reads or writes ends strictly below `userAddressLimit` (2³²), so
a message is shorter than 4 GiB and the crate's `P_MAX` (2³⁶ − 32 bytes) and `A_MAX` (2⁶¹ − 1
bytes) are never exceeded. The encryption theorems' `none` branch, the crate's `Err` for a length
over these limits, is therefore unreachable for every call the theorems cover, and so is the
length part of decryption's rejection; no test reaches either with a message (`AesGcm/Tests.lean`
checks the guards on lengths alone).

`SupportedSSE` (part of `SupportedIntegerMachineState`) and unit string stride (part of
`MachineRamUnitStrideDecodable`) are assumed. The disassembly shows no SSE, x87, CPUID or SYSCALL
instructions; string instructions (`rep movs`, `rep stos`) appear only in `memcpy` and `memset`.
"Callee-saved" means the general-purpose registers; x87 and MXCSR state are not claimed. Timing,
independence from secrets, and the addresses read are not claimed.
-/

namespace AesGcm.Spec.Program

open Prelude X86

/-- Physical RAM contains every extracted byte -/
def ProgramLoaded (s : Machine.RamState) : Prop :=
  ∀ address byte, (address, byte) ∈ Extracted.programImage → s.external[address]? = some byte

/-- `address` is contained by an extracted section -/
def InProgram (address : BitVec 64) : Prop := ∃ byte, (address, byte) ∈ Extracted.programImage

/-- The page-table frames at 0x1000 and 0x2000 that `IdentityMappedMemory` requires -/
def pageTables : MemoryRegion := ⟨0x1000, 0x2000⟩

/-- The direction flag is clear, so string instructions advance their pointers. -/
abbrev DirectionFlagUnset (s : Machine.RamState) : Prop :=
  Prelude.RFLAGS.DirectionFlagClear s.RFLAGS

/-- An entry point: its link-time address and its stack budget in bytes below entry RSP -/
structure Routine where
  entryAddress : BitVec 64
  minStackBytes : Nat

/-- `aes128gcm_encrypt_inout_detached`, with the extraction's stack estimate (2976 bytes) -/
def aes128gcmEncryptInoutDetached : Routine :=
  ⟨Extracted.aes128gcmEncryptInoutDetachedAddress,
    Extracted.aes128gcmEncryptInoutDetachedStackBytes.get (by decide)⟩

/-- `aes128gcm_decrypt_inout_detached`, with the extraction's stack estimate (2976 bytes) -/
def aes128gcmDecryptInoutDetached : Routine :=
  ⟨Extracted.aes128gcmDecryptInoutDetachedAddress,
    Extracted.aes128gcmDecryptInoutDetachedStackBytes.get (by decide)⟩

/-- `aes128gcm_encrypt_in_place`, with the extraction's stack estimate (2976 bytes) -/
def aes128gcmEncryptInPlace : Routine :=
  ⟨Extracted.aes128gcmEncryptInPlaceAddress,
    Extracted.aes128gcmEncryptInPlaceStackBytes.get (by decide)⟩

/-- `aes128gcm_decrypt_in_place`, with the extraction's stack estimate (2976 bytes) -/
def aes128gcmDecryptInPlace : Routine :=
  ⟨Extracted.aes128gcmDecryptInPlaceAddress,
    Extracted.aes128gcmDecryptInPlaceStackBytes.get (by decide)⟩

/-- `aes256gcm_encrypt_inout_detached`, with the extraction's stack estimate (3632 bytes) -/
def aes256gcmEncryptInoutDetached : Routine :=
  ⟨Extracted.aes256gcmEncryptInoutDetachedAddress,
    Extracted.aes256gcmEncryptInoutDetachedStackBytes.get (by decide)⟩

/-- `aes256gcm_decrypt_inout_detached`, with the extraction's stack estimate (3632 bytes) -/
def aes256gcmDecryptInoutDetached : Routine :=
  ⟨Extracted.aes256gcmDecryptInoutDetachedAddress,
    Extracted.aes256gcmDecryptInoutDetachedStackBytes.get (by decide)⟩

/-- `aes256gcm_encrypt_in_place`, with the extraction's stack estimate (3632 bytes) -/
def aes256gcmEncryptInPlace : Routine :=
  ⟨Extracted.aes256gcmEncryptInPlaceAddress,
    Extracted.aes256gcmEncryptInPlaceStackBytes.get (by decide)⟩

/-- `aes256gcm_decrypt_in_place`, with the extraction's stack estimate (3632 bytes) -/
def aes256gcmDecryptInPlace : Routine :=
  ⟨Extracted.aes256gcmDecryptInPlaceAddress,
    Extracted.aes256gcmDecryptInPlaceStackBytes.get (by decide)⟩

/-- Key bytes supplied through the System V RDI argument -/
def keyRegion (s : Machine.RamState) (size : Nat) : MemoryRegion := registerRegion s .rdi size

/-- Nonce bytes supplied through the System V RSI argument -/
def nonceRegion (s : Machine.RamState) : MemoryRegion := registerRegion s .rsi 12

/-- Associated data supplied through the System V RDX argument -/
def associatedDataRegion (s : Machine.RamState) (associatedData : ByteArray) : MemoryRegion :=
  registerRegion s .rdx associatedData.size

/-- The first stack argument, the 8 bytes above the return address at RSP -/
def stackArgumentRegion (s : Machine.RamState) : MemoryRegion :=
  ⟨(s.regValue .rsp).toNat + 8, 8⟩

/-- Validity conditions on a read-only input in memory: a non-null address, and its bytes -/
def ValidInput (region : MemoryRegion) (memory : Machine.Ram) (bytes : ByteArray) : Prop :=
  region.start ≠ 0 ∧
  region.Bounded ∧
  region.HasBytes memory bytes

/-- Validity conditions on a written region in memory: a non-null address, and RAM to write -/
def ValidOutput (region : MemoryRegion) (memory : Machine.Ram) : Prop :=
  region.start ≠ 0 ∧
  region.Bounded ∧
  region.Allocated memory

/-- The first stack argument is below 4 GiB and holds `value` as a little-endian 8-byte word -/
def ValidStackArgument (s : Machine.RamState) (value : Nat) : Prop :=
  let region := stackArgumentRegion s
  region.Bounded ∧
  region.Word64At s.external (BitVec.ofNat 64 value)

/-- The return address in the slot at RSP is below the user address limit, outside the program -/
def ValidReturnAddress (s : Machine.RamState) : Prop :=
  ∃ address, (Stack.returnSlot s).Word64At s.external address ∧
    address.toNat < userAddressLimit ∧
    ¬ InProgram address

/--
The stack region, with `returnBytes` above RSP, is disjoint from every region the call reads or
writes; the written regions are disjoint from every read region and from one another; the stack
and the written regions avoid the program and the page tables. Read regions may overlap one
another.
-/
def MemorySeparation (s : Machine.RamState) (readRegions writtenRegions : List MemoryRegion)
    (stackBytes returnBytes : Nat) : Prop :=
  let stack := Stack.region s stackBytes returnBytes
  (∀ region ∈ readRegions ++ writtenRegions, region.Disjoint stack) ∧
  (∀ written ∈ writtenRegions, ∀ read ∈ readRegions, written.Disjoint read) ∧
  writtenRegions.Pairwise MemoryRegion.Disjoint ∧
  ∀ region ∈ stack :: writtenRegions,
    region.Avoids (fun address => InProgram address ∨ pageTables.Contains address.toNat)

/--
Preserve the general-purpose registers the caller expects to retain across the call,
as required by the System V x86-64 calling convention
-/
def CalleeSavedRegistersUnchanged (initial final : Machine.RamState) : Prop :=
  ∀ register ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
    final.regValue register = initial.regValue register

namespace Separate

/-- The input supplied through the System V R8 argument, read only -/
def inputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion := registerRegion s .r8 size

/-- The output buffer supplied through the System V R9 argument -/
def outputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion := registerRegion s .r9 size

/--
Reads `size` bytes from final memory at the initial output pointer. Returns `.ok` on success or
`.error (.unmappedMemory address)` for the first missing byte.
-/
def readOutput (initial final : Machine.RamState) (size : Nat) :
    Except Machine.Fault ByteArray :=
  let region := outputRegion initial size
  (List.range region.size).foldlM (fun bytes i =>
    let address := BitVec.ofNat 64 (region.start + i)
    match final.external[address]? with
    | some byte => .ok (bytes.push byte)
    | none => .error (.unmappedMemory address)) ByteArray.empty

/--
Validity conditions for a System V call of the `Separate` shape to `routine` with the key, the
nonce, the associated data and the `input` bytes at R8; `length` is the value of the first stack
argument and `outputSize` the bytes the output at R9 must hold. The key, nonce, associated data
and input are supplied through RDI, RSI, RDX and R8. The stack region includes the stack argument.
-/
structure ValidCall (routine : Routine) (s : Machine.RamState) (key : Vector UInt8 n)
    (nonce : Vector UInt8 12) (associatedData input : ByteArray) (length outputSize : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = routine.entryAddress
  associatedDataLengthArgumentMatchesData : (s.regValue .rcx).toNat = associatedData.size
  lengthArgumentOnStack : ValidStackArgument s length
  keyInMemory : ValidInput (keyRegion s n) s.external ⟨key.toArray⟩
  nonceInMemory : ValidInput (nonceRegion s) s.external ⟨nonce.toArray⟩
  associatedDataInMemory : ValidInput (associatedDataRegion s associatedData) s.external
    associatedData
  inputInMemory : ValidInput (inputRegion s input.size) s.external input
  outputInMemory : ValidOutput (outputRegion s outputSize) s.external
  stack : Stack.Valid s routine.minStackBytes
  separation : MemorySeparation s
    [keyRegion s n, nonceRegion s, associatedDataRegion s associatedData,
      inputRegion s input.size]
    [outputRegion s outputSize] routine.minStackBytes 16
  returnAddress : ValidReturnAddress s

end Separate

namespace InPlace

/-- The buffer supplied through the System V R8 argument, read and overwritten -/
def outputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion := registerRegion s .r8 size

/--
Reads `size` bytes from final memory at the initial buffer pointer. Returns `.ok` on success or
`.error (.unmappedMemory address)` for the first missing byte.
-/
def readOutput (initial final : Machine.RamState) (size : Nat) :
    Except Machine.Fault ByteArray :=
  let region := outputRegion initial size
  (List.range region.size).foldlM (fun bytes i =>
    let address := BitVec.ofNat 64 (region.start + i)
    match final.external[address]? with
    | some byte => .ok (bytes.push byte)
    | none => .error (.unmappedMemory address)) ByteArray.empty

/--
Validity conditions on the buffer in memory: a non-null address and `size` bytes of RAM, whose
first bytes hold `contents`
-/
def ValidBuffer (s : Machine.RamState) (contents : ByteArray) (size : Nat) : Prop :=
  let region := outputRegion s size
  ValidOutput region s.external ∧
  contents.size ≤ size ∧
  (outputRegion s contents.size).HasBytes s.external contents

/--
Validity conditions for a System V call of the `InPlace` shape to `routine` with the key, the
nonce, the associated data, and a buffer of `bufferSize` bytes that begins with `contents`, whose
length argument in R9 is `length`. The key, nonce, associated data and buffer are supplied
through RDI, RSI, RDX and R8.
-/
structure ValidCall (routine : Routine) (s : Machine.RamState) (key : Vector UInt8 n)
    (nonce : Vector UInt8 12) (associatedData contents : ByteArray) (length bufferSize : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = routine.entryAddress
  associatedDataLengthArgumentMatchesData : (s.regValue .rcx).toNat = associatedData.size
  lengthArgumentMatchesBuffer : (s.regValue .r9).toNat = length
  keyInMemory : ValidInput (keyRegion s n) s.external ⟨key.toArray⟩
  nonceInMemory : ValidInput (nonceRegion s) s.external ⟨nonce.toArray⟩
  associatedDataInMemory : ValidInput (associatedDataRegion s associatedData) s.external
    associatedData
  outputInMemory : ValidBuffer s contents bufferSize
  stack : Stack.Valid s routine.minStackBytes
  separation : MemorySeparation s
    [keyRegion s n, nonceRegion s, associatedDataRegion s associatedData]
    [outputRegion s bufferSize] routine.minStackBytes 8
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `*_encrypt_in_place` with the key, the nonce, the
associated data, and a buffer of `capacity` bytes that begins with the `plaintext`, whose
length is in R9 and `capacity` in the first stack argument. The key, nonce, associated data and
buffer are supplied through RDI, RSI, RDX and R8. The plaintext lies within the buffer, so `plaintext.size ≤ capacity`, the wrapper's documented contract
(`len <= capacity`). A call with `len > capacity` is `ValidOverCapacityCall`'s.
The stack region includes the stack argument.
-/
structure ValidCapacityCall (routine : Routine) (s : Machine.RamState) (key : Vector UInt8 n)
    (nonce : Vector UInt8 12) (associatedData plaintext : ByteArray) (capacity : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = routine.entryAddress
  associatedDataLengthArgumentMatchesData : (s.regValue .rcx).toNat = associatedData.size
  lengthArgumentMatchesBuffer : (s.regValue .r9).toNat = plaintext.size
  capacityArgumentOnStack : ValidStackArgument s capacity
  keyInMemory : ValidInput (keyRegion s n) s.external ⟨key.toArray⟩
  nonceInMemory : ValidInput (nonceRegion s) s.external ⟨nonce.toArray⟩
  associatedDataInMemory : ValidInput (associatedDataRegion s associatedData) s.external
    associatedData
  outputInMemory : ValidBuffer s plaintext capacity
  stack : Stack.Valid s routine.minStackBytes
  separation : MemorySeparation s
    [keyRegion s n, nonceRegion s, associatedDataRegion s associatedData]
    [outputRegion s capacity] routine.minStackBytes 16
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `*_encrypt_in_place` whose length argument in R9 is
any value larger than the `capacity` in the first stack argument, up to 2⁶⁴ − 1. The wrapper's
doc asks for `len <= capacity`, but nothing in Rust restricts the value, so this call is defined:
`encrypt_in_place` encrypts `SliceBuffer::as_mut`, which is then empty, and `extend_from_slice`
fails because `len..len + 16` is not within the `capacity` bytes (or `len + 16` overflows), so
the call returns status 1 and writes nothing outside the stack region. The buffer is `capacity`
bytes of RAM, the slice the wrapper makes; no plaintext is read. The key, nonce, associated data
and buffer are supplied through RDI, RSI, RDX and R8. The stack region includes the stack argument.
-/
structure ValidOverCapacityCall (routine : Routine) (s : Machine.RamState) (key : Vector UInt8 n)
    (nonce : Vector UInt8 12) (associatedData : ByteArray) (capacity : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = routine.entryAddress
  associatedDataLengthArgumentMatchesData : (s.regValue .rcx).toNat = associatedData.size
  lengthArgumentExceedsCapacity : capacity < (s.regValue .r9).toNat
  capacityArgumentOnStack : ValidStackArgument s capacity
  keyInMemory : ValidInput (keyRegion s n) s.external ⟨key.toArray⟩
  nonceInMemory : ValidInput (nonceRegion s) s.external ⟨nonce.toArray⟩
  associatedDataInMemory : ValidInput (associatedDataRegion s associatedData) s.external
    associatedData
  outputInMemory : ValidOutput (outputRegion s capacity) s.external
  stack : Stack.Valid s routine.minStackBytes
  separation : MemorySeparation s
    [keyRegion s n, nonceRegion s, associatedDataRegion s associatedData]
    [outputRegion s capacity] routine.minStackBytes 16
  returnAddress : ValidReturnAddress s

end InPlace

end AesGcm.Spec.Program
