import ProvableZdr.Llama2c.Basic.Release

/-! # The release ELF is static

`program/runq.elf` has no `PT_INTERP` header, so the loader opens no interpreter for it
(lean-x86): `load_ok_eq_build` and the loader lemmas stated for `build … none` apply. -/

namespace ProvableZdr.Llama2c

open LinuxUser.Loader
open LinuxUserPrelude (readExecutable)

private theorem headerNone :
    (match readExecutable elfBytes with
      | .ok p => p.interpreterHeader.isNone
      | .error _ => false) = true := by
  decide +kernel

/-- The release ELF has no interpreter header. -/
theorem elf_static {p : Executable} (read : readExecutable elfBytes = .ok p) :
    p.interpreterHeader = none := by
  have h := headerNone
  rw [read] at h
  exact Option.isNone_iff_eq_none.mp h

end ProvableZdr.Llama2c
