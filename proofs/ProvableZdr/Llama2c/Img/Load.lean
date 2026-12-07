/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.LoadChunks
import Prelude.Bytes.Include
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def elfBytes : Prelude.Bytes.Chunked := include_chunked_bytes "../../../program/runq.elf"

/-- The file passes what the loader asks of it alone (`ExecutableLoadable`): a file that fails it
has no state the loader gives it (`not_loadedWith_of_fileLoadable`), so `M.Launch` would hold of none. -/
theorem fileLoadable : LinuxUserProofs.VM.FileLoadable elfBytes = true := by
  decide +kernel

/-- The kernel's check of the file, its headers read once and its bytes 8 KiB at a time: the loader
maps the code executable from it, and its entry point is the entry function's. -/
theorem fileLoaded : LinuxUserProofs.VM.SectionsLoaded elfBytes sections 0x40141e = true := by
  decide +kernel

/-- The loader maps the code executable from the file. -/
theorem codeLoaded : LinuxUserProofs.VM.CodeLoaded elfBytes code = true :=
  (LinuxUserProofs.VM.loaded_of_sections fileLoaded).1

/-- The file's entry point, at no load bias. -/
theorem entryOf : LinuxUserProofs.VM.EntryOf elfBytes 0x40141e = true :=
  (LinuxUserProofs.VM.loaded_of_sections fileLoaded).2

end ProvableZdr.Llama2c.Img
