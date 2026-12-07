import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Llama2c.Musl.Stdio.LibrarySites
import ProvableZdr.Llama2c.Musl.Stdio.LibraryWalk
import ProvableZdr.Llama2c.Musl.Stdio.LibraryLocal
import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Certificates.FileReader.Restrict

/-! The fread and checkpoint-library side of the generic stdio interior.

The linked-library certificate (`CheckpointLibraryPC.certificate`, 38 functions)
covers the complete checkpoint library closure (`fread`, `fseek`, `ftell`,
`fclose`, `open`, `__mmap`, `__munmap`, `free`, and their transitive callees).
This module restricts the 52-function `fileRegistered_all` registration onto
that 38-function closure, exposes `checkpointLibraryClosure : Interior.Closure`,
keeps `freadClosure` updated for the generalized `Interior` framework, and
supplies `noPublicAt` and `noEntryFromSiteFacts`.
-/

namespace ProvableZdr.Llama2c.Musl.Stdio.FreadInterior

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete
open ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure (fileClosureNames fileDepth fileMaxDepth fileMaxDepth_image)
open ProvableZdr.Llama2c.Certificates.FileReader.Registered (fileRegistered_all)
open ProvableZdr.Llama2c.Certificates.FileReader.Restrict

/-- Direct members reached by the timer-aware fread implementation. -/
def freadNames : List Sym :=
  ["fread", "__stdio_read", "__toread", "string_read", "memchr", "memcpy"]

def freadMember (f : Sym) : Prop := f ∈ freadNames

/-- The existing linked-library certificate is the PC certificate for fread and
    the full checkpoint library closure. -/
abbrev freadCertificate : ClosureCertificate := ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.certificate

theorem freadMember_fread : freadMember "fread" := by
  simp [freadMember, freadNames]

theorem freadCertificate_fread : freadCertificate.Member "fread" := by
  change 0 < ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.count "fread"
  decide

/-- The generic registry obligation for the fread closure under `fileDepth` and
    `fileMaxDepth`. -/
abbrev FreadRegistered :=
  ∀ f, freadMember f → Interior.RegisteredFor fileDepth fileMaxDepth freadMember f

/-- A checked fread closure packages the generic registration certificates with
    the linked PC certificate and its member correspondence. -/
noncomputable def freadClosure (registered : FreadRegistered) : Interior.Closure where
  names :=
    { names := freadNames
      member := freadMember
      names_mem := by intro f; rfl
      depthAt := fileDepth
      maxDepth := fileMaxDepth
      maxDepthImage := fileMaxDepth_image
      registered := registered }
  certificate := freadCertificate
  certificateMember := by
    intro f member
    change 0 < ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.count f
    simp only [freadMember, freadNames, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The 38 linked functions certified by `CheckpointLibraryPC.certificate`
    (`fread`, `fseek`, `ftell`, `fclose`, `open`, `__mmap`, `__munmap`, `free`,
    and all transitive callees). -/
def checkpointLibraryNames : List Sym := [
  "__aio_close",
  "__errno_location",
  "__fseeko_unlocked",
  "__ftello_unlocked",
  "__libc_free",
  "__lock",
  "__lockfile",
  "__lseek",
  "__mmap",
  "__munmap",
  "__ofl_lock",
  "__ofl_unlock",
  "__stdio_close",
  "__stdio_read",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__syscall_cp",
  "__syscall_cp_c",
  "__syscall_ret",
  "__toread",
  "__unlist_locked_file",
  "__unlock",
  "__unlockfile",
  "__vm_wait",
  "fclose",
  "fflush",
  "fread",
  "free",
  "fseek",
  "ftell",
  "get_meta",
  "memchr",
  "memcpy",
  "nontrivial_free",
  "open",
  "sn_write",
  "string_read"
]

def checkpointLibraryMember (f : Sym) : Prop := f ∈ checkpointLibraryNames

theorem checkpointLibraryNames_length : checkpointLibraryNames.length = 38 := rfl

theorem checkpointLibraryMember_iff (f : Sym) :
    checkpointLibraryMember f ↔ freadCertificate.Member f := by
  change f ∈ checkpointLibraryNames ↔ 0 < ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.count f
  unfold ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.count
  split <;> simp_all [checkpointLibraryNames]

theorem checkpointLibraryNames_subset_file :
    ∀ f ∈ checkpointLibraryNames, f ∈ fileClosureNames := by
  have h : checkpointLibraryNames.all (fun f => decide (f ∈ fileClosureNames)) = true := by
    decide +kernel
  intro f hf
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

private def inCheckpointLibrary (g : Sym) : Bool :=
  0 < ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.count g

private theorem inCheckpointLibrary_sound (g : Sym) (h : inCheckpointLibrary g = true) :
    checkpointLibraryMember g :=
  (checkpointLibraryMember_iff g).mpr (of_decide_eq_true h)

local macro "restrict_ckpt_sym" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
  (refine registeredFor_restrict (Nat.le_refl _) (fun _ => rfl)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       inCheckpointLibrary_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) inCheckpointLibrary $nb = true))
     (fileRegistered_all $sym (by decide +kernel))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
/-- Every function in the 38-function checkpoint library closure has framework
    `Interior.RegisteredFor` evidence, obtained by restricting the 52-function
    `fileRegistered_all` certificate onto `checkpointLibraryNames`. -/
theorem checkpointLibraryRegistered :
    ∀ f, checkpointLibraryMember f →
      Interior.RegisteredFor fileDepth fileMaxDepth checkpointLibraryMember f := by
  intro f hf
  simp only [checkpointLibraryMember, checkpointLibraryNames, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · restrict_ckpt_sym "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past 1
  · restrict_ckpt_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · restrict_ckpt_sym "__fseeko_unlocked" Fn.__fseeko_unlocked.fn place___fseeko_unlocked Fn.__fseeko_unlocked.blocks_past 14
  · restrict_ckpt_sym "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked Fn.__ftello_unlocked.blocks_past 10
  · restrict_ckpt_sym "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past 39
  · restrict_ckpt_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past 20
  · restrict_ckpt_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past 15
  · restrict_ckpt_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past 3
  · restrict_ckpt_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past 16
  · restrict_ckpt_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past 5
  · restrict_ckpt_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past 2
  · restrict_ckpt_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past 1
  · restrict_ckpt_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past 5
  · restrict_ckpt_sym "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past 15
  · restrict_ckpt_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past 1
  · restrict_ckpt_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past 17
  · restrict_ckpt_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past 7
  · restrict_ckpt_sym "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp Fn.__syscall_cp.blocks_past 1
  · restrict_ckpt_sym "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c Fn.__syscall_cp_c.blocks_past 3
  · restrict_ckpt_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · restrict_ckpt_sym "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past 6
  · restrict_ckpt_sym "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.blocks_past 1
  · restrict_ckpt_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past 9
  · restrict_ckpt_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past 8
  · restrict_ckpt_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past 1
  · restrict_ckpt_sym "fclose" Fn.fclose.fn place_fclose Fn.fclose.blocks_past 24
  · restrict_ckpt_sym "fflush" Fn.fflush.fn place_fflush Fn.fflush.blocks_past 40
  · restrict_ckpt_sym "fread" Fn.fread.fn place_fread Fn.fread.blocks_past 22
  · restrict_ckpt_sym "free" Fn.free.fn place_free Fn.free.blocks_past 1
  · restrict_ckpt_sym "fseek" Fn.fseek.fn place_fseek Fn.fseek.blocks_past 7
  · restrict_ckpt_sym "ftell" Fn.ftell.fn place_ftell Fn.ftell.blocks_past 7
  · restrict_ckpt_sym "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past 28
  · restrict_ckpt_sym "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past 24
  · restrict_ckpt_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past 8
  · restrict_ckpt_sym "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past 68
  · restrict_ckpt_sym "open" Fn.open_.fn place_open_ Fn.open_.blocks_past 10
  · restrict_ckpt_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past 8
  · restrict_ckpt_sym "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past 6

/-- Complete checked `Interior.Closure` for the 38-function checkpoint
    library surface (`fread`, `fseek`, `ftell`, `fclose`, `open`, `__mmap`,
    `__munmap`, `free`, and all transitive callees). -/
noncomputable def checkpointLibraryClosure : Interior.Closure where
  names :=
    { names := checkpointLibraryNames
      member := checkpointLibraryMember
      names_mem := fun _ => Iff.rfl
      depthAt := fileDepth
      maxDepth := fileMaxDepth
      maxDepthImage := fileMaxDepth_image
      registered := checkpointLibraryRegistered }
  certificate := freadCertificate
  certificateMember := fun f hf => (checkpointLibraryMember_iff f).mp hf

/-- The certificate's ordinary PC classification excludes public malloc and
    calloc entries at a reached library prefix.  A caller supplies the free
    entry exclusion when the surrounding row needs the full NoEntry fact. -/
theorem noPublicAt
    {l : Launch} {ds : List Decision} {stack : List (Frame KernelData)}
    {x : State image} (loc : ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.certificate.Location l.tid stack x)
    (same : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (freePC : (atPrefix l ds).RIP ≠ 0x406127) :
    ¬CallLegs.OrdinaryTravel.HeapEntry l ds := by
  have absent :
      (atPrefix l ds).RIP ≠ 0x40639d ∧
      (atPrefix l ds).RIP ≠ 0x406040 ∧
      (atPrefix l ds).RIP ≠ 0x406127 := by
    rw [same]
    rw [same] at freePC
    cases loc with
    | user run inside =>
        exact ⟨(ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.certificate.runningPC ag run inside.fn).1,
          (ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC.certificate.runningPC ag run inside.fn).2.1,
          freePC⟩
    | pending _ _ _ rip =>
        rw [rip]
        decide
  rintro ⟨pc, n, atPc, request⟩
  rw [← atPc.rip] at request
  change publicRequest _ (atPrefix l ds).RIP = some n at request
  unfold publicRequest at request
  rw [ite_eq_right absent.1, ite_eq_right absent.2.1, ite_eq_right absent.2.2] at request
  contradiction

/-- Convert per-prefix site facts and the certificate's no-public-entry fact
    into the `NoEntry` predicate consumed by the fread handoff. -/
theorem noEntryFromSiteFacts
    {l : Launch} {before after : List Decision}
    (_sites : ∀ ds, before <+: ds → ds <+: after → ds.length < after.length →
      SiteFacts l ds)
    (noPublic : ∀ ds, before <+: ds → ds <+: after → ds.length < after.length →
      ¬CallLegs.OrdinaryTravel.HeapEntry l ds) :
    CallLegs.OrdinaryTravel.NoEntry l before after := by
  intro ds beforeDs dsAfter strict
  exact noPublic ds beforeDs dsAfter strict

end ProvableZdr.Llama2c.Musl.Stdio.FreadInterior
