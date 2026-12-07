import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.WriteSN
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.OpenSN
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFresh
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows

/-! The footprint allows rows 1, 2, 9 and 20 to change files. These finer catalog
rows preserve inode data for non-file writes, non-creating and non-truncating
opens, and private mmaps of whole files. Each result also preserves the page
seal and absence of KVM objects for the subsequent driver sweep. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Retry

theorem inodeFrame_write {handler : Handler} (row : catalog.lookup 1 = some handler)
    (raw : RawArguments) {ctx last : Context} {out}
    (run : (handler raw).run ctx = .ok (out, last)) (fd : NoFileFd (raw.arg1.setWidth 32).toNat ctx.kernel) :
    FileEffect ctx.kernel last.kernel := by
  obtain rfl := Option.some.inj (row.symm.trans (rfl : catalog.lookup 1 = some _))
  exact fileEffect_of_sn (sn_growingOf (NoFileFd (raw.arg1.setWidth 32).toNat)
    (fun _ id start count perms kind j => j.grow id start count perms kind)
    (fun j body => sn_writeNoFile (Files.Write.Arguments.decode raw) j body) fd run)

theorem inodeFrame_writev {handler : Handler} (row : catalog.lookup 20 = some handler)
    (raw : RawArguments) {ctx last : Context} {out}
    (run : (handler raw).run ctx = .ok (out, last)) (fd : NoFileFd (raw.arg1.setWidth 32).toNat ctx.kernel) :
    FileEffect ctx.kernel last.kernel := by
  obtain rfl := Option.some.inj (row.symm.trans (rfl : catalog.lookup 20 = some _))
  exact fileEffect_of_sn (sn_growingOf (NoFileFd (raw.arg1.setWidth 32).toNat)
    (fun _ id start count perms kind j => j.grow id start count perms kind)
    (fun j body => sn_writevNoFile (Files.Writev.Arguments.decode raw) j body) fd run)

theorem inodeFrame_open {handler : Handler} (row : catalog.lookup 2 = some handler)
    (raw : RawArguments) {ctx last : Context} {out} (run : (handler raw).run ctx = .ok (out, last))
    (nc : (Files.Open.Arguments.decode raw).toRequest.creates = false)
    (nt : (Files.Open.Arguments.decode raw).toRequest.flags &&& Files.OpenFlags.O_TRUNC = 0)
    (dev : NoKvmDevice ctx.kernel) : FileEffect ctx.kernel last.kernel := by
  obtain rfl := Option.some.inj (row.symm.trans (rfl : catalog.lookup 2 = some _))
  exact fileEffect_of_sn ((snd_openRow raw nc nt run) dev).1

theorem inodeFrame_mmap {handler : Handler} (row : catalog.lookup 9 = some handler)
    (raw : RawArguments) {ctx last : Context} {out} (run : (handler raw).run ctx = .ok (out, last))
    (priv : MmapPrivate raw) (whole : AllWhole ctx.kernel) (dev : NoKvmDevice ctx.kernel) :
    FileEffect ctx.kernel last.kernel := by
  intro sealed free
  obtain ⟨sealed', free'⟩ := sealedFileRows 9 handler row (by decide) raw (fun _ => priv) run sealed free dev
  obtain rfl := Option.some.inj (row.symm.trans (rfl : catalog.lookup 9 = some _))
  exact ⟨((mk_mmapRow raw run) free whole).inodeFrame sealed, sealed', free'⟩

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
