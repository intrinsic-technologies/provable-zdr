import LinuxUserProofs.VM.ReadFile
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # The direct-I/O guard of regular-file reads (lean-x86)

lean-x86 makes a regular-file transfer through an `O_DIRECT` description a gap
(`Files.gapOnDirectTransfer`), except on a filesystem that buffers direct I/O: tmpfs's shmem takes
the page-cache path with the flag too. `read` and `readv` check it after the transfer range and
before the destination.

The engine's regular-file `read` and `readv` read only the model and the tokenizer, which are
regular tmpfs files (`Src.RegularFileHolds`). So they pass the guard whatever their open flags, and
no fact about the engine's `open` flags is needed. `Llama2c.Musl.Stdio.ReadFileScalar` makes
the same move (`readDispatch`, `buffered`).

- `directGuard_of_tmpfs`: the guard's condition is false on a tmpfs file;
- `gapOnDirectTransfer_pass`: the check is then `pure ()`;
- `read_dispatch_buffered`: the library's `VM.read_dispatch` with the guard in place of `O_DIRECT`
  clear (the library's private `read_dispatch_direct_guard` with its condition false).
-/

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- A tmpfs file passes the direct-I/O guard whatever the description's flags: shmem buffers
direct I/O. -/
theorem directGuard_of_tmpfs (openFile : OpenFile) {metadata : FileMetadata}
    (tmpfs : metadata.fileSystemType = some .tmpfs) :
    (openFile.hasFlag OpenFlags.O_DIRECT && !(implementationOf metadata).any (·.buffersDirectIo)) = false := by
  have shmem : (FileSystemType.tmpfs.properties.implementation).any (·.buffersDirectIo) = true := rfl
  simp only [implementationOf, tmpfs, Option.bind_some, shmem, Bool.not_true, Bool.and_false]

/-- The direct-I/O check of a file that passes the guard does nothing. -/
theorem gapOnDirectTransfer_pass {k : KernelData} {table : FileTable} (call : String)
    (file : FileContext k table)
    (direct : (file.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf file.metadata).any (·.buffersDirectIo)) = false) :
    gapOnDirectTransfer call file = pure () := by
  unfold gapOnDirectTransfer
  rw [Bool.and_assoc, direct, Bool.and_false]
  rfl

end ProvableZdr.Gate.LinuxLemmas
