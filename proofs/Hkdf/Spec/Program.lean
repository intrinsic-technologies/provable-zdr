import Prelude
import Hkdf.Spec.RFC5869
import Hkdf.Spec.Program.Extracted.Image

/-!
# Call semantics of the extracted entry points

The fifty-six System V entry points of `Hkdf/program/src/lib.rs`, which wraps `hkdf` 0.13.0 with
`sha1` 0.11.0's `Sha1` and `sha2` 0.11.1's `Sha256`, `Sha384` and `Sha512`: the seven calls below,
each at the four hashes and over both HMAC types. The `hkdf_<hash>_` entry points, such as
`hkdf_sha1_extract`, use `Hmac<H>`, as the crate's `Hkdf` and `HkdfExtract` do; the
`simple_hkdf_<hash>_` ones use `SimpleHmac<H>`, as `SimpleHkdf` and `SimpleHkdfExtract` do. Each
wrapper name below stands for all eight. `HashLen`, the hash's output length, is 20 bytes for SHA-1,
32 for SHA-256, 48 for SHA-384 and 64 for SHA-512, and the output limit `255 * HashLen` is 5100,
8160, 12240 and 16320 bytes.

* `extract(ikm, num_ikm, ikm_lens, salt, salt_len, prk)` calls `GenericHkdfExtract::new(salt)`,
  `input_ikm` once per IKM slice in order, and `finalize`, and writes the `HashLen`-byte PRK to
  `prk`. It returns nothing. The IKM slices come as pointer and length tables: at RDI a table of
  `num_ikm` 8-byte addresses, and at RDX one of `num_ikm` 8-byte lengths.
* `expand(prk, prk_len, info, num_info, okm, okm_len) -> u32` calls `GenericHkdf::from_prk` with
  the `prk_len` bytes at `prk` and returns 1 on `InvalidPrkLength`; otherwise it calls
  `expand_multi_info` with the info slices and the `okm_len` bytes at `okm`, and returns 2 on
  `InvalidLength` and 0 on success.
* `derive_key(salt, salt_len, secret, secret_len, info, info_len, out, out_len) -> u32` calls
  `GenericHkdfExtract::new(salt)`, then `Kdf::derive_key(secret, info, out)`, and returns 0, or 1
  on `kdf::Error`. Under System V its seventh and eighth arguments, `out` and `out_len`, are the
  words at RSP + 8 and RSP + 16 on entry.
* `extract_expand(salt, salt_len, ikm, ikm_len, info, info_len, okm, okm_len, prk) -> u32` calls
  `GenericHkdf::extract(salt, ikm)`, writes the `HashLen`-byte PRK it returns to `prk`, then calls
  `expand(info, okm)` on the `GenericHkdf` it returns, and returns 0, or 2 on `InvalidLength`. It
  writes the PRK on both outcomes, before `expand` checks the length. `okm`, `okm_len` and `prk`
  are stack arguments 1 to 3.
* `new_expand(salt, salt_len, ikm, ikm_len, info, info_len, okm, okm_len) -> u32` calls
  `GenericHkdf::new(salt, ikm)`, then `expand(info, okm)`, and returns 0, or 2 on `InvalidLength`.
  Its arguments are in the places of `derive_key`'s, with the IKM in the secret's.
* `finalize_expand(ikm, num_ikm, ikm_lens, salt, salt_len, info, info_len, okm, okm_len) -> u32`
  calls `GenericHkdfExtract::new(salt)` and `input_ikm` once per IKM slice, as `extract` does, then
  `expand(info, okm)` on the `GenericHkdf` that `finalize` returns, and returns 0, or 2 on
  `InvalidLength`. `info_len`, `okm` and `okm_len` are stack arguments 1 to 3.
* `input_ikm_derive_key(ikm, num_ikm, ikm_lens, salt, salt_len, secret, secret_len, info,
  info_len, out, out_len) -> u32` calls `GenericHkdfExtract::new(salt)` and `input_ikm` once per
  IKM slice, then `Kdf::derive_key(secret, info, out)` on that context, and returns 0, or 1 on
  `kdf::Error`. `secret_len`, `info`, `info_len`, `out` and `out_len` are stack arguments 1 to 5.

A null `salt` passes `None` and any other address passes `Some` of the `salt_len` bytes there, so
these calls cannot pass `Some` of a salt at address zero. Each entry point builds its HKDF state
afresh from its arguments and drops it on return, so no theorem covers a state kept across calls:
a `GenericHkdf` used for more than one `expand`, or a `GenericHkdfExtract` used for more than one
`derive_key`. Within one call, `finalize_expand` and `input_ikm_derive_key` use a context that has
had `input_ikm` calls, and `extract_expand` and `finalize_expand` the `GenericHkdf` that extraction
returns.

`expand` does not use pointer and length tables, unlike `extract`: `expand_multi_info` takes its
info as one `&[&[u8]]` and reads all of it again for every output block, so a wrapper given two
tables would have to build that array of `&[u8]` itself, in memory the crate does not allocate,
or with a cap on the count the crate does not have. Instead `info` points to `num_info` `&[u8]`
values, which the wrappers pass on unchanged: 16 bytes per slice, the slice's address and then its
length, as little-endian words. That is the layout the extracted code reads; Rust does not promise
it, so it is part of this contract. This departs from the pointer and length tables that the
conventions of these specifications give for a `&[&[u8]]` parameter.

The eight `extract` entry points are `Routine`s, one `def` each, the conventions' shape for variable
input slices. The others return a status and write a number of bytes an argument chooses, so they
are not `Routine`s: their calls take the entry address and a stack budget `def`, and each error
constructor has its own status `def`. Their theorems branch with a `match` on the model's result,
because an accepted call carries the output bytes; an arm for an error the combined entry points
cannot reach, `InvalidPrkLength` after extraction, is `False`. One `readOutput` over a region serves
all fifty-six entry points, in place of the conventions' `readOutput routine initial final`,
because most outputs are not a fixed size.

Every stack budget is the extraction's estimate (`Extracted.<entry>StackBytes`), which applies one
rule to every function: its pushes and `sub rsp` allocations, 8 bytes per call, and the deepest
callee, with the 128-byte System V red zone added at the deepest point; the code never addresses
memory below RSP, so it does not use that red zone. For the entry points that call
`expand_multi_info` the estimate is also higher than any path that runs: the extractor continues
past `expand_multi_info`'s call to `core::result::unwrap_failed`, which never returns, into the
next function in `.text`, the same instance's `GenericHkdf::extract`. `expand_multi_info`'s
estimate is its frame plus that `extract`'s estimate: over `Hmac` 536 plus 1728 bytes at SHA-256,
520 plus 1120 at SHA-1, 904 plus 2912 at SHA-384 and 920 plus 2944 at SHA-512; over `SimpleHmac`
568 plus 1440, 520 plus 1280, 984 plus 2416 and 1032 plus 2432. Each budget's doc gives the deepest
path that can run.

The contract describes the machine state, not the wrappers' Rust contract. The disassembly tests no
pointer for null except `salt`, so other buffers and the tables may be at address zero, and they
need no alignment; `ValidTable` therefore omits the non-zero start that the conventions' definition
has. The disassembly's length handling tied to `isize::MAX`, masks in the block buffers
(`0x7fffffffffffffc0` for the 64-byte blocks of SHA-1 and SHA-256, `0x7fffffffffffff80` for the
128-byte blocks of SHA-384 and SHA-512) and one `0x7ffffffffffffff8` in
`core::str::count::do_count_chars` on the unreachable panic path, matters only for slices of 2^63
bytes or more, which the 4 GiB bound excludes. `from_prk` compares the 64-bit `prk_len` with
`HashLen`, and `expand_multi_info` the 64-bit output length with `255 * HashLen`. Once a check
rejects, the call reads no further input and writes no further output, so a valid call requires the
inputs read after that check, and the output buffer, only when the call passes it. With no slices
the code reads neither table of `extract`, `finalize_expand` or `input_ikm_derive_key`, nor the
slice table of `expand` (it compares the count with 0 before its loop), so a valid call requires a
table only when there is at least one slice. A zero output length passes `expand_multi_info`'s check
(at SHA-256 `lea rax, [r8 - 0x1fe1]; cmp rax, -8160`, which sends 0 and lengths above 8160 to the
same early return, and the same with `255 * HashLen` at the other hashes), and the call then returns
without reading the info or touching the output buffer, so those are required only for an accepted
length of at least 1. A zero-length output, and a table with no entries, is therefore not a required
region, and a valid call places no condition on its address.

Each call writes its output only after its last read of the salt, the IKM slices and their tables,
the PRK and the secret: `extract` stores the PRK with word moves just before it returns (two words
and a doubleword at SHA-1; four, six and eight words at SHA-256, SHA-384 and SHA-512), `expand`
reads the PRK only in `hmac`'s `get_der_key`, before `expand_multi_info` runs, and the other entry
points finish extraction, which reads the salt, the IKM and the secret, before `expand_multi_info`
runs. So the output buffer may overlap those inputs, and a valid call does not keep it apart from
them. It must not overlap the info, the info slices or the slice table of `expand`, which every
output block reads again. `extract_expand` writes its PRK after extraction and before
`expand_multi_info` reads the info, so the PRK buffer may overlap the salt and the IKM but not the
info, and it must not overlap the OKM buffer, which is written after it. The entry points with stack
arguments load each of them from its slot, above the return slot and outside the stack region,
before they write anything outside the stack region, and they never write those slots, so their
inputs and outputs may each lie over them. Rust's rule that a `&mut [u8]` aliases no other live
reference is a property of the wrappers' types, not of the machine code, so the contract does not
impose it.

The call predicates of the SHA-256 entry points (`ValidExpandCall`, `ValidDeriveKeyCall`,
`ValidExtractExpandCall` with its 32-byte `extractExpandPrkRegion`, `ValidFinalizeExpandCall`
and `ValidInputIkmDeriveKeyCall`) write SHA-256's `HashLen` 32 and limit 8160 as numbers. Those of
the SHA-1, SHA-384 and SHA-512 entry points, `ValidGenericExpandCall` and the other
`ValidGeneric…Call`s, take the hash `H` of the theorem's model and state the same conditions with
`H.hashLen` and `255 * H.hashLen`, and `genericExtractExpandPrkRegion H`; the SHA-256 predicates are
these at `HashLen` 32, kept separate as they were reviewed. `ValidExtractCall` serves every hash,
since its `Routine` carries the PRK's size.

What every theorem leaves out, and assumes beyond the code:

* The stack region may still hold the PRK, HMAC states and other key material after a call; the
  theorems say nothing about its final contents. `MemoryWriteFrame` bounds final memory only, not
  the writes made during a call.
* A status is the low 32 bits of RAX, the `u32` the wrappers return. The fuel is the least that
  returns, with no numeric bound on it.
* The machine is modelled as lean-x86 does, with identity-mapped memory below 4 GiB. Every region
  a valid call requires, the stack region with its return slot and the stack-argument slots
  included, ends strictly below 2^32 (`MemoryRegion.Bounded`: start + size < 2^32), so a region
  ending exactly at 2^32 is not covered, and an empty buffer's address must still be below 2^32;
  so must the return address. A caller above 4 GiB, as in a normal process, is outside the
  theorems. The IKM tables hold fewer than 2^29 entries, since their 8 bytes per entry must fit,
  and the info table of `expand` fewer than 2^28, at 16 bytes per entry.
* `SupportedIntegerMachineState` includes lean-x86's `SupportedSSE`: the CPU reports SSE, and CR0
  and CR4 enable it. The extracted `text.bin` has no SSE, x87 or MXCSR operand, so the code does
  not need it. It does use `rep movs` and `rep stos`, which `MachineRamUnitStrideDecodable`'s
  one-element string steps and the clear direction flag of each valid call describe.
  `CalleeSavedRegistersUnchanged` covers the general-purpose registers RBX, RBP and R12–R15; the
  x87 control word and the MXCSR control bits are not claimed.
* Nothing is said of secret independence or timing, since `UniqueExecution`'s fuel may depend on
  any input, or of which memory addresses a call reads.
* No valid call panics, so there is no divergence theorem. The release build keeps one panic site of
  `hkdf` on these paths, in each instance's `expand_multi_info`: the `expect("should convert")` on
  the block counter, which reaches `unwrap_failed`; it is unreachable, since the length check limits
  the output to 255 blocks. The other source files `rodata.bin` names are `core`'s, from formatting
  code that only that panic's message would reach, and `block-buffer`'s `lib.rs` and `digest`'s
  `ct_variable.rs`, as strings that no panic location in `rodata.bin` points to; the wrappers' panic
  handler formats nothing. The `expect`s in `finalize` and in `hkdf`'s `HmacImpl` impls leave no
  panic site in the image. The `debug_assert!`s of `block-buffer` and `hybrid-array` on these paths
  check internal buffer invariants and are compiled out.
-/

namespace Hkdf.Spec.Program

open Prelude X86

/-- The direction flag is clear, so string instructions advance their pointers. -/
abbrev DirectionFlagUnset (s : Machine.RamState) : Prop := RFLAGS.DirectionFlagClear s.RFLAGS

/-- Physical RAM contains every extracted code and read-only data byte of the program -/
def ProgramLoaded (s : Machine.RamState) : Prop :=
  ∀ address byte, (address, byte) ∈ Extracted.programImage → s.external[address]? = some byte

/-- The address belongs to an extracted code or read-only data section of the program -/
def InProgram (address : BitVec 64) : Prop := ∃ byte, (address, byte) ∈ Extracted.programImage

/--
The page-table frames `[0x1000, 0x3000)` holding the PML4 and PDPT entries that
`Prelude.IdentityMappedMemory` requires
-/
def pageTables : MemoryRegion := ⟨0x1000, 0x2000⟩

/--
An entry point that takes a variable number of input slices through pointer and length tables and
returns no status: an `extract` entry point, such as `hkdf_sha256_extract`. The other entry points
return a status and write a caller-chosen number of bytes, so they are not `Routine`s; each has its
own entry address and stack budget.
-/
structure Routine where
  /-- The link-time address of the entry point -/
  entryAddress : BitVec 64
  /-- Stack budget in bytes below entry RSP; a caller may provide more -/
  minStackBytes : Nat
  /-- Size of the output, the PRK, in bytes -/
  outputBytes : Nat

/--
`hkdf_sha256_extract`, over `HkdfExtract<Sha256>`. Its stack budget, 1792 bytes, is the
extraction's estimate. The deepest path is the entry's frame (520 bytes), a call to
`GenericHkdfExtract::finalize` (8 + 408), one to `hmac`'s `get_der_key` (8 + 376) and one to
`compress256` (8 + 336), 1664 bytes in all; the estimate adds the 128-byte System V red zone, which
the extractor counts for every function and which this code does not use. The PRK has 32 bytes,
SHA-256's `HashLen`.
-/
def hkdfSha256Extract : Routine where
  entryAddress := Extracted.hkdfSha256ExtractAddress
  minStackBytes := Extracted.hkdfSha256ExtractStackBytes.get (by decide)
  outputBytes := 32

/--
`simple_hkdf_sha256_extract`, over `SimpleHkdfExtract<Sha256>`. Its stack budget, 1392 bytes, is
the extraction's estimate. The deepest path is the entry's frame (536 bytes), a call to `hmac`'s
`get_der_key` (8 + 376) and one to `compress256` (8 + 336), 1264 bytes in all; the estimate adds
the 128-byte red zone, which this code does not use. The PRK has 32 bytes, SHA-256's `HashLen`.
-/
def simpleHkdfSha256Extract : Routine where
  entryAddress := Extracted.simpleHkdfSha256ExtractAddress
  minStackBytes := Extracted.simpleHkdfSha256ExtractStackBytes.get (by decide)
  outputBytes := 32

/--
Stack budget of `hkdf_sha256_expand`, in bytes below entry RSP: 2648 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (376 bytes),
a call to `expand_multi_info` (8 + 536) and one to `compress256` (8 + 336), 1264 bytes, plus the
128-byte red zone, which this code does not use; the estimate is higher because it follows a path
that cannot run, as the module doc says.
-/
def hkdfSha256ExpandMinStackBytes : Nat :=
  Extracted.hkdfSha256ExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha256_expand`, in bytes below entry RSP: 2456 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (440 bytes),
a call to `expand_multi_info` (8 + 568), one to `finalize_into` (8 + 328) and one to `compress256`
(8 + 336), 1696 bytes, plus the 128-byte red zone, which this code does not use; the estimate is
higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha256ExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha256ExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha256_derive_key`, in bytes below entry RSP: 3208 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (408 bytes),
a call to `Kdf::derive_key` (8 + 520), one to `GenericHkdfExtract::finalize` (8 + 408), one to
`hmac`'s `get_der_key` (8 + 376) and one to `compress256` (8 + 336), 2080 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def hkdfSha256DeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha256DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha256_derive_key`, in bytes below entry RSP: 3224 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(488 bytes), a call to `Kdf::derive_key` (8 + 712), one to `expand_multi_info` (8 + 568), one to
`finalize_into` (8 + 328) and one to `compress256` (8 + 336), 2464 bytes, plus the 128-byte red
zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def simpleHkdfSha256DeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha256DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha256_extract_expand`, in bytes below entry RSP: 2680 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (408 bytes),
a call to `GenericHkdf::extract` (8 + 456), one to `GenericHkdfExtract::finalize` (8 + 408), one to
`hmac`'s `get_der_key` (8 + 376) and one to `compress256` (8 + 336), 2016 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def hkdfSha256ExtractExpandMinStackBytes : Nat :=
  Extracted.hkdfSha256ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha256_extract_expand`, in bytes below entry RSP: 2472 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(456 bytes), a call to `GenericHkdf::extract` (8 + 584), one to `hmac`'s `get_der_key` (8 + 376) and
one to `compress256` (8 + 336), 1776 bytes, plus the 128-byte red zone, which this code does not
use; the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha256ExtractExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha256ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha256_new_expand`, in bytes below entry RSP: 2632 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (360 bytes),
a call to `GenericHkdf::extract` (8 + 456), one to `GenericHkdfExtract::finalize` (8 + 408), one to
`hmac`'s `get_der_key` (8 + 376) and one to `compress256` (8 + 336), 1968 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def hkdfSha256NewExpandMinStackBytes : Nat :=
  Extracted.hkdfSha256NewExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha256_new_expand`, in bytes below entry RSP: 2424 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(408 bytes), a call to `GenericHkdf::extract` (8 + 584), one to `hmac`'s `get_der_key` (8 + 376) and
one to `compress256` (8 + 336), 1728 bytes, plus the 128-byte red zone, which this code does not
use; the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha256NewExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha256NewExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha256_finalize_expand`, in bytes below entry RSP: 2888 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(616 bytes), a call to `GenericHkdfExtract::finalize` (8 + 408), one to `hmac`'s `get_der_key`
(8 + 376) and one to `compress256` (8 + 336), 1760 bytes, plus the 128-byte red zone, which this
code does not use; the estimate is higher because it follows a path that cannot run, as the module
doc says.
-/
def hkdfSha256FinalizeExpandMinStackBytes : Nat :=
  Extracted.hkdfSha256FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha256_finalize_expand`, in bytes below entry RSP: 2552 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(536 bytes), a call to `expand_multi_info` (8 + 568), one to `finalize_into` (8 + 328) and one to
`compress256` (8 + 336), 1792 bytes, plus the 128-byte red zone, which this code does not use; the
estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha256FinalizeExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha256FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha256_input_ikm_derive_key`, in bytes below entry RSP: 3288 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(488 bytes), a call to `Kdf::derive_key` (8 + 520), one to `GenericHkdfExtract::finalize` (8 + 408),
one to `hmac`'s `get_der_key` (8 + 376) and one to `compress256` (8 + 336), 2160 bytes, plus the
128-byte red zone, which this code does not use; the estimate is higher because it follows a path
that cannot run, as the module doc says.
-/
def hkdfSha256InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha256InputIkmDeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha256_input_ikm_derive_key`, in bytes below entry RSP: 3256 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(520 bytes), a call to `Kdf::derive_key` (8 + 712), one to `expand_multi_info` (8 + 568), one to
`finalize_into` (8 + 328) and one to `compress256` (8 + 336), 2496 bytes, plus the 128-byte red
zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def simpleHkdfSha256InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha256InputIkmDeriveKeyStackBytes.get (by decide)

/--
`hkdf_sha1_extract`, over `HkdfExtract<Sha1>`. Its stack budget, 1184 bytes, is the extraction's
estimate. The deepest path is the entry's frame (456 bytes), a call to `hmac`'s `get_der_key`
(8 + 376) and one to `sha1`'s `compress` (8 + 208), 1056 bytes in all; the estimate adds the
128-byte System V red zone, which the extractor counts for every function and which this code does
not use. The PRK has 20 bytes, SHA-1's `HashLen`.
-/
def hkdfSha1Extract : Routine where
  entryAddress := Extracted.hkdfSha1ExtractAddress
  minStackBytes := Extracted.hkdfSha1ExtractStackBytes.get (by decide)
  outputBytes := 20

/--
`simple_hkdf_sha1_extract`, over `SimpleHkdfExtract<Sha1>`. Its stack budget, 1248 bytes, is the
extraction's estimate. The deepest path is the entry's frame (520 bytes), a call to `hmac`'s
`get_der_key` (8 + 376) and one to `sha1`'s `compress` (8 + 208), 1120 bytes in all; the estimate
adds the 128-byte red zone, which this code does not use. The PRK has 20 bytes, SHA-1's `HashLen`.
-/
def simpleHkdfSha1Extract : Routine where
  entryAddress := Extracted.simpleHkdfSha1ExtractAddress
  minStackBytes := Extracted.simpleHkdfSha1ExtractStackBytes.get (by decide)
  outputBytes := 20

/--
Stack budget of `hkdf_sha1_expand`, in bytes below entry RSP: 1960 bytes, the extraction's estimate.
A caller may provide more. The deepest path that can run is the entry's frame (312 bytes), a call to
`expand_multi_info` (8 + 520) and one to `sha1`'s `compress` (8 + 208), 1056 bytes, plus the
128-byte red zone, which this code does not use; the estimate is higher because it follows a path
that cannot run, as the module doc says.
-/
def hkdfSha1ExpandMinStackBytes : Nat :=
  Extracted.hkdfSha1ExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha1_expand`, in bytes below entry RSP: 2232 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (424 bytes),
a call to `expand_multi_info` (8 + 520), one to `finalize_into` (8 + 328) and one to `sha1`'s
`compress` (8 + 208), 1504 bytes, plus the 128-byte red zone, which this code does not use; the
estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha1ExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha1ExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha1_derive_key`, in bytes below entry RSP: 2472 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (344 bytes),
a call to `Kdf::derive_key` (8 + 472), one to `expand_multi_info` (8 + 520) and one to `sha1`'s
`compress` (8 + 208), 1568 bytes, plus the 128-byte red zone, which this code does not use; the
estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha1DeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha1DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha1_derive_key`, in bytes below entry RSP: 2952 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(472 bytes), a call to `Kdf::derive_key` (8 + 664), one to `expand_multi_info` (8 + 520), one to
`finalize_into` (8 + 328) and one to `sha1`'s `compress` (8 + 208), 2224 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def simpleHkdfSha1DeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha1DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha1_extract_expand`, in bytes below entry RSP: 1992 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (344 bytes),
a call to `GenericHkdf::extract` (8 + 392), one to `hmac`'s `get_der_key` (8 + 376) and one to
`sha1`'s `compress` (8 + 208), 1344 bytes, plus the 128-byte red zone, which this code does not use;
the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha1ExtractExpandMinStackBytes : Nat :=
  Extracted.hkdfSha1ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha1_extract_expand`, in bytes below entry RSP: 2232 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(424 bytes), a call to `GenericHkdf::extract` (8 + 552), one to `hmac`'s `get_der_key` (8 + 376) and
one to `sha1`'s `compress` (8 + 208), 1584 bytes, plus the 128-byte red zone, which this code does
not use; the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha1ExtractExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha1ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha1_new_expand`, in bytes below entry RSP: 1960 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (312 bytes),
a call to `GenericHkdf::extract` (8 + 392), one to `hmac`'s `get_der_key` (8 + 376) and one to
`sha1`'s `compress` (8 + 208), 1312 bytes, plus the 128-byte red zone, which this code does not use;
the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha1NewExpandMinStackBytes : Nat :=
  Extracted.hkdfSha1NewExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha1_new_expand`, in bytes below entry RSP: 2200 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(392 bytes), a call to `GenericHkdf::extract` (8 + 552), one to `hmac`'s `get_der_key` (8 + 376) and
one to `sha1`'s `compress` (8 + 208), 1552 bytes, plus the 128-byte red zone, which this code does
not use; the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha1NewExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha1NewExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha1_finalize_expand`, in bytes below entry RSP: 2200 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (552 bytes),
a call to `expand_multi_info` (8 + 520) and one to `sha1`'s `compress` (8 + 208), 1296 bytes, plus
the 128-byte red zone, which this code does not use; the estimate is higher because it follows a
path that cannot run, as the module doc says.
-/
def hkdfSha1FinalizeExpandMinStackBytes : Nat :=
  Extracted.hkdfSha1FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha1_finalize_expand`, in bytes below entry RSP: 2328 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(520 bytes), a call to `expand_multi_info` (8 + 520), one to `finalize_into` (8 + 328) and one to
`sha1`'s `compress` (8 + 208), 1600 bytes, plus the 128-byte red zone, which this code does not use;
the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha1FinalizeExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha1FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha1_input_ikm_derive_key`, in bytes below entry RSP: 2568 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(440 bytes), a call to `Kdf::derive_key` (8 + 472), one to `expand_multi_info` (8 + 520) and one to
`sha1`'s `compress` (8 + 208), 1664 bytes, plus the 128-byte red zone, which this code does not use;
the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha1InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha1InputIkmDeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha1_input_ikm_derive_key`, in bytes below entry RSP: 2984 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(504 bytes), a call to `Kdf::derive_key` (8 + 664), one to `expand_multi_info` (8 + 520), one to
`finalize_into` (8 + 328) and one to `sha1`'s `compress` (8 + 208), 2256 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def simpleHkdfSha1InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha1InputIkmDeriveKeyStackBytes.get (by decide)

/--
`hkdf_sha384_extract`, over `HkdfExtract<Sha384>`. Its stack budget, 2976 bytes, is the
extraction's estimate. The deepest path is the entry's frame (920 bytes), a call to
`GenericHkdfExtract::finalize` (8 + 760), one to `hmac`'s `get_der_key` (8 + 728) and one to
`compress512` (8), which jumps to `sha2`'s portable `compress` (416), 2848 bytes in all; the
estimate adds the 128-byte System V red zone, which the extractor counts for every function and
which this code does not use. The PRK has 48 bytes, SHA-384's `HashLen`.
-/
def hkdfSha384Extract : Routine where
  entryAddress := Extracted.hkdfSha384ExtractAddress
  minStackBytes := Extracted.hkdfSha384ExtractStackBytes.get (by decide)
  outputBytes := 48

/--
`simple_hkdf_sha384_extract`, over `SimpleHkdfExtract<Sha384>`. Its stack budget, 2272 bytes, is
the extraction's estimate. The deepest path is the entry's frame (984 bytes), a call to `hmac`'s
`get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable `compress`
(416), 2144 bytes in all; the estimate adds the 128-byte red zone, which this code does not use.
The PRK has 48 bytes, SHA-384's `HashLen`.
-/
def simpleHkdfSha384Extract : Routine where
  entryAddress := Extracted.simpleHkdfSha384ExtractAddress
  minStackBytes := Extracted.simpleHkdfSha384ExtractStackBytes.get (by decide)
  outputBytes := 48

/--
Stack budget of `hkdf_sha384_expand`, in bytes below entry RSP: 4520 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (696 bytes),
a call to `expand_multi_info` (8 + 904) and one to `compress512` (8), which jumps to `sha2`'s
portable `compress` (416), 2032 bytes, plus the 128-byte red zone, which this code does not use; the
estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha384ExpandMinStackBytes : Nat :=
  Extracted.hkdfSha384ExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha384_expand`, in bytes below entry RSP: 4280 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (872 bytes),
a call to `expand_multi_info` (8 + 984), one to `finalize_into` (8 + 600) and one to `compress512`
(8), which jumps to `sha2`'s portable `compress` (416), 2896 bytes, plus the 128-byte red zone,
which this code does not use; the estimate is higher because it follows a path that cannot run, as
the module doc says.
-/
def simpleHkdfSha384ExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha384ExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha384_derive_key`, in bytes below entry RSP: 5576 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (760 bytes),
a call to `Kdf::derive_key` (8 + 984), one to `GenericHkdfExtract::finalize` (8 + 760), one to
`hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable
`compress` (416), 3680 bytes, plus the 128-byte red zone, which this code does not use; the estimate
is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha384DeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha384DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha384_derive_key`, in bytes below entry RSP: 5656 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(920 bytes), a call to `Kdf::derive_key` (8 + 1320), one to `expand_multi_info` (8 + 984), one to
`finalize_into` (8 + 600) and one to `compress512` (8), which jumps to `sha2`'s portable `compress`
(416), 4272 bytes, plus the 128-byte red zone, which this code does not use; the estimate is higher
because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha384DeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha384DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha384_extract_expand`, in bytes below entry RSP: 4552 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (728 bytes),
a call to `GenericHkdf::extract` (8 + 856), one to `GenericHkdfExtract::finalize` (8 + 760), one to
`hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable
`compress` (416), 3520 bytes, plus the 128-byte red zone, which this code does not use; the estimate
is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha384ExtractExpandMinStackBytes : Nat :=
  Extracted.hkdfSha384ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha384_extract_expand`, in bytes below entry RSP: 4232 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(824 bytes), a call to `GenericHkdf::extract` (8 + 1128), one to `hmac`'s `get_der_key` (8 + 728)
and one to `compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3120 bytes, plus
the 128-byte red zone, which this code does not use; the estimate is higher because it follows a
path that cannot run, as the module doc says.
-/
def simpleHkdfSha384ExtractExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha384ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha384_new_expand`, in bytes below entry RSP: 4488 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (664 bytes),
a call to `GenericHkdf::extract` (8 + 856), one to `GenericHkdfExtract::finalize` (8 + 760), one to
`hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable
`compress` (416), 3456 bytes, plus the 128-byte red zone, which this code does not use; the estimate
is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha384NewExpandMinStackBytes : Nat :=
  Extracted.hkdfSha384NewExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha384_new_expand`, in bytes below entry RSP: 4168 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(760 bytes), a call to `GenericHkdf::extract` (8 + 1128), one to `hmac`'s `get_der_key` (8 + 728)
and one to `compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3056 bytes, plus
the 128-byte red zone, which this code does not use; the estimate is higher because it follows a
path that cannot run, as the module doc says.
-/
def simpleHkdfSha384NewExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha384NewExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha384_finalize_expand`, in bytes below entry RSP: 4952 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(1128 bytes), a call to `GenericHkdfExtract::finalize` (8 + 760), one to `hmac`'s `get_der_key`
(8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3056
bytes, plus the 128-byte red zone, which this code does not use; the estimate is higher because it
follows a path that cannot run, as the module doc says.
-/
def hkdfSha384FinalizeExpandMinStackBytes : Nat :=
  Extracted.hkdfSha384FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha384_finalize_expand`, in bytes below entry RSP: 4392 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(984 bytes), a call to `expand_multi_info` (8 + 984), one to `finalize_into` (8 + 600) and one to
`compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3008 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def simpleHkdfSha384FinalizeExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha384FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha384_input_ikm_derive_key`, in bytes below entry RSP: 5704 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(888 bytes), a call to `Kdf::derive_key` (8 + 984), one to `GenericHkdfExtract::finalize` (8 + 760),
one to `hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s
portable `compress` (416), 3808 bytes, plus the 128-byte red zone, which this code does not use; the
estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha384InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha384InputIkmDeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha384_input_ikm_derive_key`, in bytes below entry RSP: 5672 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(936 bytes), a call to `Kdf::derive_key` (8 + 1320), one to `expand_multi_info` (8 + 984), one to
`finalize_into` (8 + 600) and one to `compress512` (8), which jumps to `sha2`'s portable `compress`
(416), 4288 bytes, plus the 128-byte red zone, which this code does not use; the estimate is higher
because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha384InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha384InputIkmDeriveKeyStackBytes.get (by decide)

/--
`hkdf_sha512_extract`, over `HkdfExtract<Sha512>`. Its stack budget, 3024 bytes, is the
extraction's estimate. The deepest path is the entry's frame (952 bytes), a call to
`GenericHkdfExtract::finalize` (8 + 776), one to `hmac`'s `get_der_key` (8 + 728) and one to
`compress512` (8), which jumps to `sha2`'s portable `compress` (416), 2896 bytes in all; the
estimate adds the 128-byte System V red zone, which the extractor counts for every function and
which this code does not use. The PRK has 64 bytes, SHA-512's `HashLen`.
-/
def hkdfSha512Extract : Routine where
  entryAddress := Extracted.hkdfSha512ExtractAddress
  minStackBytes := Extracted.hkdfSha512ExtractStackBytes.get (by decide)
  outputBytes := 64

/--
`simple_hkdf_sha512_extract`, over `SimpleHkdfExtract<Sha512>`. Its stack budget, 2304 bytes, is
the extraction's estimate. The deepest path is the entry's frame (1016 bytes), a call to `hmac`'s
`get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable `compress`
(416), 2176 bytes in all; the estimate adds the 128-byte red zone, which this code does not use.
The PRK has 64 bytes, SHA-512's `HashLen`.
-/
def simpleHkdfSha512Extract : Routine where
  entryAddress := Extracted.simpleHkdfSha512ExtractAddress
  minStackBytes := Extracted.simpleHkdfSha512ExtractStackBytes.get (by decide)
  outputBytes := 64

/--
Stack budget of `hkdf_sha512_expand`, in bytes below entry RSP: 4568 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (696 bytes),
a call to `expand_multi_info` (8 + 920) and one to `compress512` (8), which jumps to `sha2`'s
portable `compress` (416), 2048 bytes, plus the 128-byte red zone, which this code does not use; the
estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha512ExpandMinStackBytes : Nat :=
  Extracted.hkdfSha512ExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha512_expand`, in bytes below entry RSP: 4344 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (872 bytes),
a call to `expand_multi_info` (8 + 1032), one to `finalize_into` (8 + 600) and one to `compress512`
(8), which jumps to `sha2`'s portable `compress` (416), 2944 bytes, plus the 128-byte red zone,
which this code does not use; the estimate is higher because it follows a path that cannot run, as
the module doc says.
-/
def simpleHkdfSha512ExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha512ExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha512_derive_key`, in bytes below entry RSP: 5656 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (776 bytes),
a call to `Kdf::derive_key` (8 + 1000), one to `GenericHkdfExtract::finalize` (8 + 776), one to
`hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable
`compress` (416), 3728 bytes, plus the 128-byte red zone, which this code does not use; the estimate
is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha512DeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha512DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha512_derive_key`, in bytes below entry RSP: 5768 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(936 bytes), a call to `Kdf::derive_key` (8 + 1352), one to `expand_multi_info` (8 + 1032), one to
`finalize_into` (8 + 600) and one to `compress512` (8), which jumps to `sha2`'s portable `compress`
(416), 4368 bytes, plus the 128-byte red zone, which this code does not use; the estimate is higher
because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha512DeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha512DeriveKeyStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha512_extract_expand`, in bytes below entry RSP: 4632 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (760 bytes),
a call to `GenericHkdf::extract` (8 + 872), one to `GenericHkdfExtract::finalize` (8 + 776), one to
`hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable
`compress` (416), 3584 bytes, plus the 128-byte red zone, which this code does not use; the estimate
is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha512ExtractExpandMinStackBytes : Nat :=
  Extracted.hkdfSha512ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha512_extract_expand`, in bytes below entry RSP: 4328 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(856 bytes), a call to `GenericHkdf::extract` (8 + 1144), one to `hmac`'s `get_der_key` (8 + 728)
and one to `compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3168 bytes, plus
the 128-byte red zone, which this code does not use; the estimate is higher because it follows a
path that cannot run, as the module doc says.
-/
def simpleHkdfSha512ExtractExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha512ExtractExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha512_new_expand`, in bytes below entry RSP: 4552 bytes, the extraction's
estimate. A caller may provide more. The deepest path that can run is the entry's frame (680 bytes),
a call to `GenericHkdf::extract` (8 + 872), one to `GenericHkdfExtract::finalize` (8 + 776), one to
`hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable
`compress` (416), 3504 bytes, plus the 128-byte red zone, which this code does not use; the estimate
is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha512NewExpandMinStackBytes : Nat :=
  Extracted.hkdfSha512NewExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha512_new_expand`, in bytes below entry RSP: 4248 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(776 bytes), a call to `GenericHkdf::extract` (8 + 1144), one to `hmac`'s `get_der_key` (8 + 728)
and one to `compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3088 bytes, plus
the 128-byte red zone, which this code does not use; the estimate is higher because it follows a
path that cannot run, as the module doc says.
-/
def simpleHkdfSha512NewExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha512NewExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha512_finalize_expand`, in bytes below entry RSP: 5032 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(1160 bytes), a call to `GenericHkdfExtract::finalize` (8 + 776), one to `hmac`'s `get_der_key`
(8 + 728) and one to `compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3104
bytes, plus the 128-byte red zone, which this code does not use; the estimate is higher because it
follows a path that cannot run, as the module doc says.
-/
def hkdfSha512FinalizeExpandMinStackBytes : Nat :=
  Extracted.hkdfSha512FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha512_finalize_expand`, in bytes below entry RSP: 4488 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(1016 bytes), a call to `expand_multi_info` (8 + 1032), one to `finalize_into` (8 + 600) and one to
`compress512` (8), which jumps to `sha2`'s portable `compress` (416), 3088 bytes, plus the 128-byte
red zone, which this code does not use; the estimate is higher because it follows a path that cannot
run, as the module doc says.
-/
def simpleHkdfSha512FinalizeExpandMinStackBytes : Nat :=
  Extracted.simpleHkdfSha512FinalizeExpandStackBytes.get (by decide)

/--
Stack budget of `hkdf_sha512_input_ikm_derive_key`, in bytes below entry RSP: 5784 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(904 bytes), a call to `Kdf::derive_key` (8 + 1000), one to `GenericHkdfExtract::finalize`
(8 + 776), one to `hmac`'s `get_der_key` (8 + 728) and one to `compress512` (8), which jumps to
`sha2`'s portable `compress` (416), 3856 bytes, plus the 128-byte red zone, which this code does not
use; the estimate is higher because it follows a path that cannot run, as the module doc says.
-/
def hkdfSha512InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.hkdfSha512InputIkmDeriveKeyStackBytes.get (by decide)

/--
Stack budget of `simple_hkdf_sha512_input_ikm_derive_key`, in bytes below entry RSP: 5784 bytes, the
extraction's estimate. A caller may provide more. The deepest path that can run is the entry's frame
(952 bytes), a call to `Kdf::derive_key` (8 + 1352), one to `expand_multi_info` (8 + 1032), one to
`finalize_into` (8 + 600) and one to `compress512` (8), which jumps to `sha2`'s portable `compress`
(416), 4384 bytes, plus the 128-byte red zone, which this code does not use; the estimate is higher
because it follows a path that cannot run, as the module doc says.
-/
def simpleHkdfSha512InputIkmDeriveKeyMinStackBytes : Nat :=
  Extracted.simpleHkdfSha512InputIkmDeriveKeyStackBytes.get (by decide)

/-- The status `expand` returns in EAX for `InvalidPrkLength`, the error of `from_prk` -/
def invalidPrkLengthStatus : BitVec 32 := 1

/-- The status `expand` returns in EAX for `InvalidLength`, the error of `expand_multi_info` -/
def invalidLengthStatus : BitVec 32 := 2

/-- The status `derive_key` returns in EAX for `kdf::Error`, the error of `Kdf::derive_key` -/
def kdfErrorStatus : BitVec 32 := 1

/-- One input slice: its address, and the bytes there -/
structure Input where
  /-- Address of the slice's first byte -/
  address : BitVec 64
  /-- The slice's bytes in address order -/
  bytes : ByteArray

/-- Memory region of the slice's bytes -/
def Input.region (input : Input) : MemoryRegion := ⟨input.address.toNat, input.bytes.size⟩

/-- The bytes of the slices, concatenated in order -/
def concatenation (inputs : Array Input) : ByteArray :=
  inputs.foldl (fun bytes input => bytes ++ input.bytes) ByteArray.empty

/-- The table of `count` 8-byte slice addresses of `extract`, supplied through RDI -/
def pointerTable (s : Machine.RamState) (count : Nat) : MemoryRegion :=
  registerRegion s .rdi (8 * count)

/-- The table of `count` 8-byte slice lengths of `extract`, supplied through RDX -/
def lengthTable (s : Machine.RamState) (count : Nat) : MemoryRegion :=
  registerRegion s .rdx (8 * count)

/-- The 8 bytes of a table's word `i`, at `table.start + 8 * i` -/
def tableEntry (table : MemoryRegion) (i : Nat) : MemoryRegion := ⟨table.start + 8 * i, 8⟩

/--
Validity conditions on a table in memory: it ends below 4 GiB. The conventions' definition also
requires a non-zero start; the extracted code tests no table address for null, so that premise,
which no instruction needs, is left out. A valid call requires it only of a table with at least one
entry, since the code reads no table when the count is 0.
-/
def ValidTable (table : MemoryRegion) : Prop := table.Bounded

instance (table : MemoryRegion) : Decidable (ValidTable table) :=
  inferInstanceAs (Decidable (table.start + table.size < userAddressLimit))

/--
The table of `count` 16-byte `&[u8]` values of `expand`'s info slices, supplied through RDX: word
`2 * i` is slice `i`'s address and word `2 * i + 1` its length
-/
def sliceTable (s : Machine.RamState) (count : Nat) : MemoryRegion :=
  registerRegion s .rdx (16 * count)

/--
The salt of `derive_key`, `new_expand` and `extract_expand`, or the PRK of `expand`, supplied
through RDI
-/
def inputRegion (s : Machine.RamState) (bytes : ByteArray) : MemoryRegion :=
  registerRegion s .rdi bytes.size

/--
The salt of `extract`, `finalize_expand` and `input_ikm_derive_key`, supplied through the System V
RCX argument
-/
def extractSaltRegion (s : Machine.RamState) (salt : ByteArray) : MemoryRegion :=
  registerRegion s .rcx salt.size

/--
The secret of `derive_key`, or the IKM of `new_expand` and `extract_expand`, supplied through the
System V RDX argument
-/
def secretRegion (s : Machine.RamState) (secret : ByteArray) : MemoryRegion :=
  registerRegion s .rdx secret.size

/--
The info of `derive_key`, `new_expand` and `extract_expand`, supplied through the System V R8
argument
-/
def infoRegion (s : Machine.RamState) (info : ByteArray) : MemoryRegion :=
  registerRegion s .r8 info.size

/--
The eight bytes of stack argument `index`, counted from 1: under System V the seventh and later
integer arguments are at RSP + 8, RSP + 16, and so on on entry, above the return slot
-/
def stackArgumentSlot (s : Machine.RamState) (index : Nat) : MemoryRegion :=
  ⟨(s.regValue .rsp).toNat + 8 * index, 8⟩

/--
The little-endian word in stack argument `index`. It is 0 when the slot is not in physical memory,
which a valid call excludes (`ValidStackArguments`).
-/
def stackArgument (s : Machine.RamState) (index : Nat) : BitVec 64 :=
  match Machine.loadBytes s.external (BitVec.ofNat 64 (stackArgumentSlot s index).start) 8 with
  | .ok value => value
  | .error _ => 0

/-- The PRK buffer of an `extract` routine, `routine.outputBytes` bytes supplied through R9 -/
def outputRegion (s : Machine.RamState) (routine : Routine) : MemoryRegion :=
  registerRegion s .r9 routine.outputBytes

/-- The OKM buffer of `expand`, `size` bytes supplied through R8 -/
def expandOutputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion :=
  registerRegion s .r8 size

/--
The `out` buffer of `derive_key`, or the `okm` buffer of `new_expand` and `extract_expand`, `size`
bytes at the address in stack argument 1
-/
def deriveKeyOutputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion :=
  ⟨(stackArgument s 1).toNat, size⟩

/-- The 32-byte PRK buffer of `extract_expand`, at the address in stack argument 3 -/
def extractExpandPrkRegion (s : Machine.RamState) : MemoryRegion :=
  ⟨(stackArgument s 3).toNat, 32⟩

/-- The info of `finalize_expand`, supplied through the System V R9 argument -/
def finalizeExpandInfoRegion (s : Machine.RamState) (info : ByteArray) : MemoryRegion :=
  registerRegion s .r9 info.size

/-- The `okm` buffer of `finalize_expand`, `size` bytes at the address in stack argument 2 -/
def finalizeExpandOutputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion :=
  ⟨(stackArgument s 2).toNat, size⟩

/-- The secret of `input_ikm_derive_key`, supplied through the System V R9 argument -/
def inputIkmDeriveKeySecretRegion (s : Machine.RamState) (secret : ByteArray) : MemoryRegion :=
  registerRegion s .r9 secret.size

/-- The info of `input_ikm_derive_key`, at the address in stack argument 2 -/
def inputIkmDeriveKeyInfoRegion (s : Machine.RamState) (info : ByteArray) : MemoryRegion :=
  ⟨(stackArgument s 2).toNat, info.size⟩

/-- The `out` buffer of `input_ikm_derive_key`, `size` bytes at the address in stack argument 4 -/
def inputIkmDeriveKeyOutputRegion (s : Machine.RamState) (size : Nat) : MemoryRegion :=
  ⟨(stackArgument s 4).toNat, size⟩

/-- Validity conditions on bytes a call reads, in memory -/
def ValidInput (memory : Machine.Ram) (region : MemoryRegion) (bytes : ByteArray) : Prop :=
  region.Bounded ∧
  region.HasBytes memory bytes

/-- Validity conditions on an output buffer in memory -/
def ValidOutput (memory : Machine.Ram) (region : MemoryRegion) : Prop :=
  region.Bounded ∧
  region.Allocated memory

/--
Validity conditions on stack arguments 1 to `count` in memory: 2 for `derive_key` and
`new_expand`, 3 for `extract_expand` and `finalize_expand`, 5 for `input_ikm_derive_key`
-/
def ValidStackArguments (s : Machine.RamState) (count : Nat) : Prop :=
  ∀ index ∈ List.range' 1 count,
    (stackArgumentSlot s index).Bounded ∧
    (stackArgumentSlot s index).Allocated s.external

/--
The writable regions are pairwise disjoint, and each avoids every region in `reads`, the extracted
program, and the page tables. The regions a call only reads may overlap one another.
-/
def MemorySeparation {n : Nat} (writable : Vector MemoryRegion n) (reads : List MemoryRegion) :
    Prop :=
  MemoryRegion.PairwiseDisjoint writable ∧
  ∀ region ∈ writable,
    (∀ read ∈ reads, read.Disjoint region) ∧
    region.Avoids (fun address => InProgram address ∨ pageTables.Contains address.toNat)

/--
The return address in the slot at RSP is below the user address limit and outside the program
image
-/
def ValidReturnAddress (s : Machine.RamState) : Prop :=
  ∃ address, (Stack.returnSlot s).Word64At s.external address ∧
    address.toNat < userAddressLimit ∧
    ¬ InProgram address

/--
Validity conditions for a System V call to the `extract` routine `routine`, with salt `salt` and
IKM slices `ikm`: the table of the slices' addresses, their count and the table of their lengths
are supplied through RDI, RSI and RDX, the salt's address and length through RCX and R8, and the
PRK buffer through R9. The tables are constrained only when there is at least one slice, since
with none the code reads neither. The output buffer may overlap the salt, the tables and the
slices, since the code writes it only after reading them.
-/
structure ValidExtractCall (routine : Routine) (s : Machine.RamState)
    (salt : Option ByteArray) (ikm : Array Input) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = routine.entryAddress
  countArgumentMatchesInputs : (s.regValue .rsi).toNat = ikm.size
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rcx = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .r8).toNat = bytes.size
  pointerTableValid : 0 < ikm.size → ValidTable (pointerTable s ikm.size)
  lengthTableValid : 0 < ikm.size → ValidTable (lengthTable s ikm.size)
  ikmInMemory :
    ∀ i : Fin ikm.size,
      (tableEntry (pointerTable s ikm.size) i).Word64At s.external ikm[i].address ∧
      (tableEntry (lengthTable s ikm.size) i).Word64At s.external
        (BitVec.ofNat 64 ikm[i].bytes.size) ∧
      ValidInput s.external ikm[i].region ikm[i].bytes
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (extractSaltRegion s bytes) bytes
  outputInMemory : ValidOutput s.external (outputRegion s routine)
  stack : Stack.Valid s routine.minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s routine.minStackBytes]
      (pointerTable s ikm.size :: lengthTable s ikm.size :: (ikm.map Input.region).toList ++
        salt.toList.map (extractSaltRegion s))
  outputSeparation :
    MemorySeparation #v[outputRegion s routine, Stack.region s routine.minStackBytes] []
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `hkdf_sha256_expand` or `simple_hkdf_sha256_expand` at
`entryAddress`, with a stack budget of `minStackBytes`, PRK `prk`, info slices `info`, and an output
of `okmLength` bytes: the PRK's address and length are supplied through RDI and RSI, the slice
table and its count through RDX and RCX, and the OKM buffer and its length through R8 and R9. The
PRK is constrained only when `from_prk` accepts its length, at least 32 bytes, SHA-256's
`HashLen`, and the slices and the output buffer only when `expand_multi_info` also accepts
`okmLength`, at most 8160 bytes, `255 * HashLen`, and `okmLength` is at least 1; otherwise the code
does not read them. Even then the table is constrained only when there is at least one slice. The
output buffer may overlap the PRK, which the code reads only before writing any output, but not the
table or the slices.
-/
structure ValidExpandCall (entryAddress : BitVec 64) (minStackBytes : Nat)
    (s : Machine.RamState) (prk : ByteArray) (info : Array Input) (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  prkLengthArgumentMatchesPrk : (s.regValue .rsi).toNat = prk.size
  countArgumentMatchesInputs : (s.regValue .rcx).toNat = info.size
  outputLengthArgumentMatchesLength : (s.regValue .r9).toNat = okmLength
  prkInMemoryIfAccepted : 32 ≤ prk.size → ValidInput s.external (inputRegion s prk) prk
  infoInMemoryIfWritten :
    32 ≤ prk.size → 0 < okmLength → okmLength ≤ 8160 →
      (0 < info.size → ValidTable (sliceTable s info.size)) ∧
      ∀ i : Fin info.size,
        (tableEntry (sliceTable s info.size) (2 * i.val)).Word64At s.external info[i].address ∧
        (tableEntry (sliceTable s info.size) (2 * i.val + 1)).Word64At s.external
          (BitVec.ofNat 64 info[i].bytes.size) ∧
        ValidInput s.external info[i].region info[i].bytes
  outputInMemoryIfWritten :
    32 ≤ prk.size → 0 < okmLength → okmLength ≤ 8160 →
      ValidOutput s.external (expandOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (if 32 ≤ prk.size then [inputRegion s prk] else [])
  separationIfWritten :
    32 ≤ prk.size → 0 < okmLength → okmLength ≤ 8160 →
      MemorySeparation #v[expandOutputRegion s okmLength, Stack.region s minStackBytes]
        (sliceTable s info.size :: (info.map Input.region).toList)
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `hkdf_sha256_derive_key` or
`simple_hkdf_sha256_derive_key` at `entryAddress`, with a stack budget of `minStackBytes`, salt
`salt`, secret `secret`, info `info`, and an output of `okmLength` bytes, and equally for a call to
`hkdf_sha256_new_expand` or `simple_hkdf_sha256_new_expand`, whose IKM is `secret`: the salt's
address and length are supplied through RDI and RSI, the secret's through RDX and RCX, the info's
through R8 and R9, and the output buffer's address and length in stack arguments 1 and 2. The info
and the output buffer are constrained only when `expand_multi_info` accepts `okmLength`, at most
8160 bytes, `255 * HashLen` for SHA-256, and `okmLength` is at least 1; otherwise the code does not
read them. The output buffer may overlap the salt and the secret, which the code reads only before
writing any output, but not the info. The output buffer, the salt, the secret and the info may each
lie over the two stack-argument slots, which the code reads before writing any output and never
writes.
-/
structure ValidDeriveKeyCall (entryAddress : BitVec 64) (minStackBytes : Nat)
    (s : Machine.RamState) (salt : Option ByteArray) (secret info : ByteArray) (okmLength : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rdi = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .rsi).toNat = bytes.size
  secretLengthArgumentMatchesSecret : (s.regValue .rcx).toNat = secret.size
  infoLengthArgumentMatchesInfo : (s.regValue .r9).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 2).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 2
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (inputRegion s bytes) bytes
  secretInMemory : ValidInput s.external (secretRegion s secret) secret
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 → ValidInput s.external (infoRegion s info) info
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      ValidOutput s.external (deriveKeyOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (secretRegion s secret :: salt.toList.map (inputRegion s))
  separationIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      MemorySeparation #v[deriveKeyOutputRegion s okmLength, Stack.region s minStackBytes]
        [infoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `hkdf_sha256_extract_expand` or
`simple_hkdf_sha256_extract_expand` at `entryAddress`, with a stack budget of `minStackBytes`, salt
`salt`, IKM `ikm`, info `info`, and an output of `okmLength` bytes: the salt's address and length
are supplied through RDI and RSI, the IKM's through RDX and RCX, the info's through R8 and R9, the
OKM buffer's address and length in stack arguments 1 and 2, and the 32-byte PRK buffer's address
in stack argument 3. The PRK buffer is always required, since the code writes the PRK before
`expand_multi_info` checks the length. The info and the OKM buffer are constrained only when
`expand_multi_info` accepts `okmLength`, at most 8160 bytes, and `okmLength` is at least 1;
otherwise the code does not read them. The OKM and PRK buffers may overlap the salt and the IKM,
which the code reads only before writing either, but not the info, which `expand_multi_info` reads
after the PRK is written, or each other. Any of these may lie over the three stack-argument slots,
which the code reads on entry and never writes.
-/
structure ValidExtractExpandCall (entryAddress : BitVec 64) (minStackBytes : Nat)
    (s : Machine.RamState) (salt : Option ByteArray) (ikm info : ByteArray) (okmLength : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rdi = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .rsi).toNat = bytes.size
  ikmLengthArgumentMatchesIkm : (s.regValue .rcx).toNat = ikm.size
  infoLengthArgumentMatchesInfo : (s.regValue .r9).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 2).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 3
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (inputRegion s bytes) bytes
  ikmInMemory : ValidInput s.external (secretRegion s ikm) ikm
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 → ValidInput s.external (infoRegion s info) info
  prkOutputInMemory : ValidOutput s.external (extractExpandPrkRegion s)
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      ValidOutput s.external (deriveKeyOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (secretRegion s ikm :: salt.toList.map (inputRegion s))
  prkSeparation : MemorySeparation #v[extractExpandPrkRegion s, Stack.region s minStackBytes] []
  separationIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      MemorySeparation
        #v[deriveKeyOutputRegion s okmLength, extractExpandPrkRegion s,
          Stack.region s minStackBytes]
        [infoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `hkdf_sha256_finalize_expand` or
`simple_hkdf_sha256_finalize_expand` at `entryAddress`, with a stack budget of `minStackBytes`, salt
`salt`, IKM slices `ikm`, info `info`, and an output of `okmLength` bytes: the IKM tables and their
count are supplied through RDI, RSI and RDX, as for `extract`, the salt's address and length
through RCX and R8, the info's address through R9 and its length in stack argument 1, and the OKM
buffer's address and length in stack arguments 2 and 3. The tables are constrained only when there
is at least one slice. The info and the OKM buffer are constrained only when `expand_multi_info`
accepts `okmLength`, at most 8160 bytes, and `okmLength` is at least 1; otherwise the code does not
read them. The OKM buffer may overlap the salt, the tables and the slices, which the code reads only
before writing any output, but not the info. Any of these may lie over the three stack-argument
slots, which the code reads before writing outside the stack region and never writes.
-/
structure ValidFinalizeExpandCall (entryAddress : BitVec 64) (minStackBytes : Nat)
    (s : Machine.RamState) (salt : Option ByteArray) (ikm : Array Input) (info : ByteArray)
    (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  countArgumentMatchesInputs : (s.regValue .rsi).toNat = ikm.size
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rcx = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .r8).toNat = bytes.size
  infoLengthArgumentMatchesInfo : (stackArgument s 1).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 3).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 3
  pointerTableValid : 0 < ikm.size → ValidTable (pointerTable s ikm.size)
  lengthTableValid : 0 < ikm.size → ValidTable (lengthTable s ikm.size)
  ikmInMemory :
    ∀ i : Fin ikm.size,
      (tableEntry (pointerTable s ikm.size) i).Word64At s.external ikm[i].address ∧
      (tableEntry (lengthTable s ikm.size) i).Word64At s.external
        (BitVec.ofNat 64 ikm[i].bytes.size) ∧
      ValidInput s.external ikm[i].region ikm[i].bytes
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (extractSaltRegion s bytes) bytes
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      ValidInput s.external (finalizeExpandInfoRegion s info) info
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      ValidOutput s.external (finalizeExpandOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (pointerTable s ikm.size :: lengthTable s ikm.size :: (ikm.map Input.region).toList ++
        salt.toList.map (extractSaltRegion s))
  separationIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      MemorySeparation
        #v[finalizeExpandOutputRegion s okmLength, Stack.region s minStackBytes]
        [finalizeExpandInfoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to `hkdf_sha256_input_ikm_derive_key` or
`simple_hkdf_sha256_input_ikm_derive_key` at `entryAddress`, with a stack budget of
`minStackBytes`, salt `salt`, IKM slices `ikm`, secret `secret`, info `info`, and an output of
`okmLength` bytes: the IKM tables and their count are supplied through RDI, RSI and RDX, as for
`extract`, the salt's address and length through RCX and R8, the secret's address through R9 and
its length in stack argument 1, the info's address and length in stack arguments 2 and 3, and the
output buffer's address and length in stack arguments 4 and 5. The tables are constrained only when
there is at least one slice. The info and the output buffer are constrained only when
`expand_multi_info` accepts `okmLength`, at most 8160 bytes, and `okmLength` is at least 1;
otherwise the code does not read them. The output buffer may overlap the salt, the tables, the
slices and the secret, which the code reads only before writing any output, but not the info. Any
of these may lie over the five stack-argument slots, which the code reads before writing outside
the stack region and never writes.
-/
structure ValidInputIkmDeriveKeyCall (entryAddress : BitVec 64) (minStackBytes : Nat)
    (s : Machine.RamState) (salt : Option ByteArray) (ikm : Array Input) (secret info : ByteArray)
    (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  countArgumentMatchesInputs : (s.regValue .rsi).toNat = ikm.size
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rcx = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .r8).toNat = bytes.size
  secretLengthArgumentMatchesSecret : (stackArgument s 1).toNat = secret.size
  infoLengthArgumentMatchesInfo : (stackArgument s 3).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 5).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 5
  pointerTableValid : 0 < ikm.size → ValidTable (pointerTable s ikm.size)
  lengthTableValid : 0 < ikm.size → ValidTable (lengthTable s ikm.size)
  ikmInMemory :
    ∀ i : Fin ikm.size,
      (tableEntry (pointerTable s ikm.size) i).Word64At s.external ikm[i].address ∧
      (tableEntry (lengthTable s ikm.size) i).Word64At s.external
        (BitVec.ofNat 64 ikm[i].bytes.size) ∧
      ValidInput s.external ikm[i].region ikm[i].bytes
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (extractSaltRegion s bytes) bytes
  secretInMemory : ValidInput s.external (inputIkmDeriveKeySecretRegion s secret) secret
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      ValidInput s.external (inputIkmDeriveKeyInfoRegion s info) info
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      ValidOutput s.external (inputIkmDeriveKeyOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (pointerTable s ikm.size :: lengthTable s ikm.size :: (ikm.map Input.region).toList ++
        salt.toList.map (extractSaltRegion s) ++ [inputIkmDeriveKeySecretRegion s secret])
  separationIfWritten :
    0 < okmLength → okmLength ≤ 8160 →
      MemorySeparation
        #v[inputIkmDeriveKeyOutputRegion s okmLength, Stack.region s minStackBytes]
        [inputIkmDeriveKeyInfoRegion s info]
  returnAddress : ValidReturnAddress s

/--
The PRK buffer of `extract_expand` over the hash `H`, `H.hashLen` bytes at the address in stack
argument 3. The SHA-256 entry points keep `extractExpandPrkRegion`, which is this region at
`HashLen` 32.
-/
def genericExtractExpandPrkRegion (H : Standards.RFC.HKDF.Hash) (s : Machine.RamState) :
    MemoryRegion :=
  ⟨(stackArgument s 3).toNat, H.hashLen⟩

/--
Validity conditions for a System V call to the `expand` entry point over the hash `H` at SHA-1,
SHA-384 or SHA-512, such as `hkdf_sha1_expand` or `simple_hkdf_sha512_expand`, at `entryAddress`,
with a stack budget of `minStackBytes`, PRK `prk`, info slices `info`, and an output of `okmLength`
bytes. These are the conditions of `ValidExpandCall` with `H`'s `HashLen` (20, 48 or 64 bytes) in
place of SHA-256's 32 and `255 * HashLen` (5100, 12240 or 16320 bytes) in place of 8160: the SHA-256
entry points keep `ValidExpandCall`, which is this structure at `HashLen` 32, separate as it was
reviewed. The PRK's address and length are supplied through RDI and RSI, the slice table and its
count through RDX and RCX, and the OKM buffer and its length through R8 and R9. The PRK is
constrained only when `from_prk` accepts its length, at least `HashLen` bytes, and the slices and
the output buffer only when `expand_multi_info` also accepts `okmLength`, at most `255 * HashLen`
bytes, and `okmLength` is at least 1; otherwise the code does not read them. Even then the table is
constrained only when there is at least one slice. The output buffer may overlap the PRK, which the
code reads only before writing any output, but not the table or the slices.
-/
structure ValidGenericExpandCall (H : Standards.RFC.HKDF.Hash) (entryAddress : BitVec 64)
    (minStackBytes : Nat) (s : Machine.RamState) (prk : ByteArray) (info : Array Input)
    (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  prkLengthArgumentMatchesPrk : (s.regValue .rsi).toNat = prk.size
  countArgumentMatchesInputs : (s.regValue .rcx).toNat = info.size
  outputLengthArgumentMatchesLength : (s.regValue .r9).toNat = okmLength
  prkInMemoryIfAccepted : H.hashLen ≤ prk.size → ValidInput s.external (inputRegion s prk) prk
  infoInMemoryIfWritten :
    H.hashLen ≤ prk.size → 0 < okmLength → okmLength ≤ 255 * H.hashLen →
      (0 < info.size → ValidTable (sliceTable s info.size)) ∧
      ∀ i : Fin info.size,
        (tableEntry (sliceTable s info.size) (2 * i.val)).Word64At s.external info[i].address ∧
        (tableEntry (sliceTable s info.size) (2 * i.val + 1)).Word64At s.external
          (BitVec.ofNat 64 info[i].bytes.size) ∧
        ValidInput s.external info[i].region info[i].bytes
  outputInMemoryIfWritten :
    H.hashLen ≤ prk.size → 0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidOutput s.external (expandOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (if H.hashLen ≤ prk.size then [inputRegion s prk] else [])
  separationIfWritten :
    H.hashLen ≤ prk.size → 0 < okmLength → okmLength ≤ 255 * H.hashLen →
      MemorySeparation #v[expandOutputRegion s okmLength, Stack.region s minStackBytes]
        (sliceTable s info.size :: (info.map Input.region).toList)
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to the `derive_key` entry point over the hash `H` at
SHA-1, SHA-384 or SHA-512, such as `hkdf_sha1_derive_key`, at `entryAddress`, with a stack budget
of `minStackBytes`, salt `salt`, secret `secret`, info `info`, and an output of `okmLength` bytes,
and equally for a call to the `new_expand` entry point over `H`, whose IKM is `secret`. These are
the conditions of `ValidDeriveKeyCall` with `255 * HashLen` (5100, 12240 or 16320 bytes) in place
of SHA-256's 8160: the SHA-256 entry points keep `ValidDeriveKeyCall`, which is this structure at
`HashLen` 32, separate as it was reviewed. The salt's address and length are supplied through RDI
and RSI, the secret's through RDX and RCX, the info's through R8 and R9, and the output buffer's
address and length in stack arguments 1 and 2. The info and the output buffer are constrained only
when `expand_multi_info` accepts `okmLength`, at most `255 * HashLen` bytes, and `okmLength` is at
least 1; otherwise the code does not read them. The output buffer may overlap the salt and the
secret, which the code reads only before writing any output, but not the info. The output buffer,
the salt, the secret and the info may each lie over the two stack-argument slots, which the code
reads before writing any output and never writes.
-/
structure ValidGenericDeriveKeyCall (H : Standards.RFC.HKDF.Hash) (entryAddress : BitVec 64)
    (minStackBytes : Nat) (s : Machine.RamState) (salt : Option ByteArray) (secret info : ByteArray)
    (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rdi = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .rsi).toNat = bytes.size
  secretLengthArgumentMatchesSecret : (s.regValue .rcx).toNat = secret.size
  infoLengthArgumentMatchesInfo : (s.regValue .r9).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 2).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 2
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (inputRegion s bytes) bytes
  secretInMemory : ValidInput s.external (secretRegion s secret) secret
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidInput s.external (infoRegion s info) info
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidOutput s.external (deriveKeyOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (secretRegion s secret :: salt.toList.map (inputRegion s))
  separationIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      MemorySeparation #v[deriveKeyOutputRegion s okmLength, Stack.region s minStackBytes]
        [infoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to the `extract_expand` entry point over the hash `H` at
SHA-1, SHA-384 or SHA-512, such as `hkdf_sha1_extract_expand`, at `entryAddress`, with a stack
budget of `minStackBytes`, salt `salt`, IKM `ikm`, info `info`, and an output of `okmLength` bytes.
These are the conditions of `ValidExtractExpandCall` with a PRK buffer of `H`'s `HashLen` (20, 48
or 64 bytes) in place of SHA-256's 32 and `255 * HashLen` (5100, 12240 or 16320 bytes) in place of
8160: the SHA-256 entry points keep `ValidExtractExpandCall`, which is this structure at `HashLen`
32, separate as it was reviewed. The salt's address and length are supplied through RDI and RSI,
the IKM's through RDX and RCX, the info's through R8 and R9, the OKM buffer's address and length in
stack arguments 1 and 2, and the PRK buffer's address in stack argument 3. The PRK buffer is always
required, since the code writes the PRK before `expand_multi_info` checks the length. The info and
the OKM buffer are constrained only when `expand_multi_info` accepts `okmLength`, at most
`255 * HashLen` bytes, and `okmLength` is at least 1; otherwise the code does not read them. The
OKM and PRK buffers may overlap the salt and the IKM, which the code reads only before writing
either, but not the info, which `expand_multi_info` reads after the PRK is written, or each other.
Any of these may lie over the three stack-argument slots, which the code reads on entry and never
writes.
-/
structure ValidGenericExtractExpandCall (H : Standards.RFC.HKDF.Hash) (entryAddress : BitVec 64)
    (minStackBytes : Nat) (s : Machine.RamState) (salt : Option ByteArray) (ikm info : ByteArray)
    (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rdi = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .rsi).toNat = bytes.size
  ikmLengthArgumentMatchesIkm : (s.regValue .rcx).toNat = ikm.size
  infoLengthArgumentMatchesInfo : (s.regValue .r9).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 2).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 3
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (inputRegion s bytes) bytes
  ikmInMemory : ValidInput s.external (secretRegion s ikm) ikm
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidInput s.external (infoRegion s info) info
  prkOutputInMemory : ValidOutput s.external (genericExtractExpandPrkRegion H s)
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidOutput s.external (deriveKeyOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (secretRegion s ikm :: salt.toList.map (inputRegion s))
  prkSeparation :
    MemorySeparation #v[genericExtractExpandPrkRegion H s, Stack.region s minStackBytes] []
  separationIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      MemorySeparation
        #v[deriveKeyOutputRegion s okmLength, genericExtractExpandPrkRegion H s,
          Stack.region s minStackBytes]
        [infoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to the `finalize_expand` entry point over the hash `H` at
SHA-1, SHA-384 or SHA-512, such as `hkdf_sha1_finalize_expand`, at `entryAddress`, with a stack
budget of `minStackBytes`, salt `salt`, IKM slices `ikm`, info `info`, and an output of `okmLength`
bytes. These are the conditions of `ValidFinalizeExpandCall` with `255 * HashLen` (5100, 12240 or
16320 bytes) in place of SHA-256's 8160: the SHA-256 entry points keep `ValidFinalizeExpandCall`,
which is this structure at `HashLen` 32, separate as it was reviewed. The IKM tables and their count
are supplied through RDI, RSI and RDX, as for `extract`, the salt's address and length through RCX
and R8, the info's address through R9 and its length in stack argument 1, and the OKM buffer's
address and length in stack arguments 2 and 3. The tables are constrained only when there is at
least one slice. The info and the OKM buffer are constrained only when `expand_multi_info` accepts
`okmLength`, at most `255 * HashLen` bytes, and `okmLength` is at least 1; otherwise the code does
not read them. The OKM buffer may overlap the salt, the tables and the slices, which the code reads
only before writing any output, but not the info. Any of these may lie over the three
stack-argument slots, which the code reads before writing outside the stack region and never
writes.
-/
structure ValidGenericFinalizeExpandCall (H : Standards.RFC.HKDF.Hash) (entryAddress : BitVec 64)
    (minStackBytes : Nat) (s : Machine.RamState) (salt : Option ByteArray) (ikm : Array Input)
    (info : ByteArray) (okmLength : Nat) : Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  countArgumentMatchesInputs : (s.regValue .rsi).toNat = ikm.size
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rcx = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .r8).toNat = bytes.size
  infoLengthArgumentMatchesInfo : (stackArgument s 1).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 3).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 3
  pointerTableValid : 0 < ikm.size → ValidTable (pointerTable s ikm.size)
  lengthTableValid : 0 < ikm.size → ValidTable (lengthTable s ikm.size)
  ikmInMemory :
    ∀ i : Fin ikm.size,
      (tableEntry (pointerTable s ikm.size) i).Word64At s.external ikm[i].address ∧
      (tableEntry (lengthTable s ikm.size) i).Word64At s.external
        (BitVec.ofNat 64 ikm[i].bytes.size) ∧
      ValidInput s.external ikm[i].region ikm[i].bytes
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (extractSaltRegion s bytes) bytes
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidInput s.external (finalizeExpandInfoRegion s info) info
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidOutput s.external (finalizeExpandOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (pointerTable s ikm.size :: lengthTable s ikm.size :: (ikm.map Input.region).toList ++
        salt.toList.map (extractSaltRegion s))
  separationIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      MemorySeparation
        #v[finalizeExpandOutputRegion s okmLength, Stack.region s minStackBytes]
        [finalizeExpandInfoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Validity conditions for a System V call to the `input_ikm_derive_key` entry point over the hash `H`
at SHA-1, SHA-384 or SHA-512, such as `hkdf_sha1_input_ikm_derive_key`, at `entryAddress`, with a
stack budget of `minStackBytes`, salt `salt`, IKM slices `ikm`, secret `secret`, info `info`, and an
output of `okmLength` bytes. These are the conditions of `ValidInputIkmDeriveKeyCall` with
`255 * HashLen` (5100, 12240 or 16320 bytes) in place of SHA-256's 8160: the SHA-256 entry points
keep `ValidInputIkmDeriveKeyCall`, which is this structure at `HashLen` 32, separate as it was
reviewed. The IKM tables and their count are supplied through RDI, RSI and RDX, as for `extract`,
the salt's address and length through RCX and R8, the secret's address through R9 and its length in
stack argument 1, the info's address and length in stack arguments 2 and 3, and the output buffer's
address and length in stack arguments 4 and 5. The tables are constrained only when there is at
least one slice. The info and the output buffer are constrained only when `expand_multi_info`
accepts `okmLength`, at most `255 * HashLen` bytes, and `okmLength` is at least 1; otherwise the
code does not read them. The output buffer may overlap the salt, the tables, the slices and the
secret, which the code reads only before writing any output, but not the info. Any of these may lie
over the five stack-argument slots, which the code reads before writing outside the stack region
and never writes.
-/
structure ValidGenericInputIkmDeriveKeyCall (H : Standards.RFC.HKDF.Hash)
    (entryAddress : BitVec 64) (minStackBytes : Nat) (s : Machine.RamState)
    (salt : Option ByteArray) (ikm : Array Input) (secret info : ByteArray) (okmLength : Nat) :
    Prop where
  directionFlagUnset : DirectionFlagUnset s
  programLoaded : ProgramLoaded s
  entry : s.RIP = entryAddress
  countArgumentMatchesInputs : (s.regValue .rsi).toNat = ikm.size
  saltPointerArgumentIsNullIffNoSalt : s.regValue .rcx = 0 ↔ salt = none
  saltLengthArgumentMatchesSalt : ∀ bytes ∈ salt, (s.regValue .r8).toNat = bytes.size
  secretLengthArgumentMatchesSecret : (stackArgument s 1).toNat = secret.size
  infoLengthArgumentMatchesInfo : (stackArgument s 3).toNat = info.size
  outputLengthArgumentMatchesLength : (stackArgument s 5).toNat = okmLength
  stackArgumentsInMemory : ValidStackArguments s 5
  pointerTableValid : 0 < ikm.size → ValidTable (pointerTable s ikm.size)
  lengthTableValid : 0 < ikm.size → ValidTable (lengthTable s ikm.size)
  ikmInMemory :
    ∀ i : Fin ikm.size,
      (tableEntry (pointerTable s ikm.size) i).Word64At s.external ikm[i].address ∧
      (tableEntry (lengthTable s ikm.size) i).Word64At s.external
        (BitVec.ofNat 64 ikm[i].bytes.size) ∧
      ValidInput s.external ikm[i].region ikm[i].bytes
  saltInMemory : ∀ bytes ∈ salt, ValidInput s.external (extractSaltRegion s bytes) bytes
  secretInMemory : ValidInput s.external (inputIkmDeriveKeySecretRegion s secret) secret
  infoInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidInput s.external (inputIkmDeriveKeyInfoRegion s info) info
  outputInMemoryIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      ValidOutput s.external (inputIkmDeriveKeyOutputRegion s okmLength)
  stack : Stack.Valid s minStackBytes
  stackSeparation :
    MemorySeparation #v[Stack.region s minStackBytes]
      (pointerTable s ikm.size :: lengthTable s ikm.size :: (ikm.map Input.region).toList ++
        salt.toList.map (extractSaltRegion s) ++ [inputIkmDeriveKeySecretRegion s secret])
  separationIfWritten :
    0 < okmLength → okmLength ≤ 255 * H.hashLen →
      MemorySeparation
        #v[inputIkmDeriveKeyOutputRegion s okmLength, Stack.region s minStackBytes]
        [inputIkmDeriveKeyInfoRegion s info]
  returnAddress : ValidReturnAddress s

/--
Reads the bytes of `output` from `memory` in address order. Returns an unmapped-memory fault at
the first missing byte.
-/
def readOutput (output : MemoryRegion) (memory : Machine.Ram) : Except Machine.Fault ByteArray :=
  ByteArray.mk <$> (Array.range output.size).mapM fun i =>
    let address := BitVec.ofNat 64 (output.start + i)
    match memory[address]? with
    | some byte => .ok byte
    | none => .error (.unmappedMemory address)

/--
The System V callee-saved general-purpose registers other than RSP, namely RBX, RBP and R12–R15,
retain their entry values. RSP is fixed by the return boundary of `Prelude.UniqueExecution`; the
x87 control word and the MXCSR control bits, also callee-saved, are not covered.
-/
def CalleeSavedRegistersUnchanged (initial final : Machine.RamState) : Prop :=
  ∀ register ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
    final.regValue register = initial.regValue register

end Hkdf.Spec.Program
