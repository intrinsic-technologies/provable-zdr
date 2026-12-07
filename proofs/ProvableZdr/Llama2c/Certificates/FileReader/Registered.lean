import ProvableZdr.Llama2c.Certificates.FileReader.Closure
import ProvableZdr.Llama2c.Certificates.FileReader.Reuse
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.AioClose
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fdopen
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fmodeflags
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.FseekoUnlocked
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.FtelloUnlocked
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.OflAdd
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.StdioClose
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchrnul
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.SyscallCp
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.SyscallCpC
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.UnlistLockedFile
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Close
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fclose
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fopen
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fread
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fseek
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Ftell
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Open
import ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchr

/-! Complete unified registration of the 52-function (832-block) file-reader
    union closure (`fopen`, `fread`, `fseek`, `ftell`, `fclose`, `open`, `close`,
    `__mmap`, `__munmap`, and all transitive callees) directly against
    `ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor` and `ProvableZdr.Llama2c.Musl.Stdio.Interior.ClosureNames`:

    - 18 allocator functions (475 blocks) reused via `CallsClosed` restriction
      from `ImageLayout.allocatorRegistered` (no regeneration);
    - 15 `chat` functions (165 blocks) reused via `CallsClosed` restriction
      from `ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.*` (no regeneration);
    - 19 newly registered file-reader functions (192 blocks) in `ProvableZdr.Llama2c.Certificates.FileReader.Symbols.*`.

    Exports:
    - `fileRegistered_all : ∀ f ∈ fileClosureNames, Interior.RegisteredFor fileDepth fileMaxDepth fileMember f`
    - `fileClosure : Interior.ClosureNames`
-/

namespace ProvableZdr.Llama2c.Certificates.FileReader.Registered

open X86Proofs.VM
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure
open ProvableZdr.Llama2c.Certificates.FileReader.Reuse

/-- The 19 functions in `fileClosureNames` newly registered in `ProvableZdr.Llama2c.Certificates.FileReader.Symbols.*`. -/
def fileNewNames : List Sym := [
  "__aio_close",
  "__fdopen",
  "__fmodeflags",
  "__fseeko_unlocked",
  "__ftello_unlocked",
  "__ofl_add",
  "__stdio_close",
  "__strchrnul",
  "__syscall_cp",
  "__syscall_cp_c",
  "__unlist_locked_file",
  "close",
  "fclose",
  "fopen",
  "fread",
  "fseek",
  "ftell",
  "open",
  "strchr"
]

theorem fileNewNames_length : fileNewNames.length = 19 := rfl

/-- All 19 newly registered file-reader functions have framework `RegisteredFor`
    evidence under `fileDepth`, `fileMaxDepth`, and `fileMember`. -/
theorem fileNew_registered :
    ∀ f ∈ fileNewNames, RegisteredFor fileDepth fileMaxDepth fileMember f := by
  intro f hf
  simp only [fileNewNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.AioClose.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fdopen.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fmodeflags.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.FseekoUnlocked.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.FtelloUnlocked.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.OflAdd.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.StdioClose.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchrnul.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.SyscallCp.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.SyscallCpC.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.UnlistLockedFile.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Close.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fclose.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fopen.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fread.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fseek.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Ftell.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Open.registered
  · exact ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Strchr.registered

/-- **52 / 52 complete file-reader closure registration (832 / 832 blocks):**
    every member of `fileClosureNames` has framework `Interior.RegisteredFor`
    evidence under `fileDepth`, `fileMaxDepth` (`248`), and `fileMember`. -/
theorem fileRegistered_all :
    ∀ f ∈ fileClosureNames, RegisteredFor fileDepth fileMaxDepth fileMember f := by
  intro f hmem
  have hcover : fileClosureNames.all (fun g =>
      decide (g ∈ fileAllocatorNames ∨ g ∈ fileChatNames ∨ g ∈ fileNewNames)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hcover f hmem) with hA | hC | hN
  · exact allocatorReused_registered f hA
  · exact chatReused_registered f hC
  · exact fileNew_registered f hN

/-- Ready-to-use `Interior.ClosureNames` record for the 52-function file-reader
    union closure (`fileMaxDepth = 248`, unrestricted reachability, no dead-RSP
    neutral or epilogue blocks). Pair with any `ClosureCertificate` covering
    `fileMember` to construct an `Interior.Closure`. -/
noncomputable def fileClosure : ClosureNames where
  names := fileClosureNames
  member := fileMember
  names_mem _ := Iff.rfl
  depthAt := fileDepth
  maxDepth := fileMaxDepth
  maxDepthImage := fileMaxDepth_image
  registered := fileRegistered_all

end ProvableZdr.Llama2c.Certificates.FileReader.Registered
