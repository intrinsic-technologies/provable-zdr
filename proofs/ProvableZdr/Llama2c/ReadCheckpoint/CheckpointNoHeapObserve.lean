import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode

/-! # Instruction observations inside the non-heap checkpoint closure

Every instruction of the 25 functions in `checkpointNoHeapClosure` decodes to
an allowed form at an ordinary site, so every `.run` decision taken while one
of them runs is `Observed`. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve

open X86 X86Proofs X86Proofs.CFG X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Mallocng.ScratchDepth.Interior ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

/-- The decode table and ordinary-site check of one linked function. -/
def Checked (e : Entry KernelData) : Prop :=
  table e = true ∧
    (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all
      (fun k => requirement (e.place.base + BitVec.ofNat 64 k) == .ordinary) = true

/-- A `.run` decision taken while a checked function runs is observed. -/
theorem runObserved {l : Launch} {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {e : Entry KernelData}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (found : image.entry t.fn = some e) (ok : Checked e) (i : StepInputs) :
    Observed l x.machine (.run i) := by
  obtain ⟨e', found', pc⟩ := (running_relation ag run).boundary.rip
  cases Option.some.inj (found'.symm.trans found)
  have offset := List.mem_cons.mpr (ProvableZdr.Linux.Decode.get_mem_vals e.fn.code.offsets
    (e.fn.code.firsts.get t.label + t.index))
  have check : checkedPC x.machine.RIP = true := by
    rw [pc]; exact List.all_eq_true.mp ok.1 _ offset
  have kind : requirement x.machine.RIP = .ordinary := by
    rw [pc]; exact beq_iff_eq.mp (List.all_eq_true.mp ok.2 _ offset)
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  refine ⟨by simp [Composition.callAt], ?_⟩
  intro q hq
  simp only [Composition.decodeAt, List.mem_singleton] at hq
  subst q
  exact decoded rfl (fetch ag run bounds.1 bounds.2) check (by rw [kind]; trivial)


private theorem okerrno_location : Checked ⟨Fn.__errno_location.fn, place___errno_location⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okfseeko_unlocked : Checked ⟨Fn.__fseeko_unlocked.fn, place___fseeko_unlocked⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okftello_unlocked : Checked ⟨Fn.__ftello_unlocked.fn, place___ftello_unlocked⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem oklseek : Checked ⟨Fn.__lseek.fn, place___lseek⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okmmap : Checked ⟨Fn.__mmap.fn, place___mmap⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okmunmap : Checked ⟨Fn.__munmap.fn, place___munmap⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okstdio_read : Checked ⟨Fn.__stdio_read.fn, place___stdio_read⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okstdio_seek : Checked ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okstdio_write : Checked ⟨Fn.__stdio_write.fn, place___stdio_write⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okstdout_write : Checked ⟨Fn.__stdout_write.fn, place___stdout_write⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem oksyscall_cp : Checked ⟨Fn.__syscall_cp.fn, place___syscall_cp⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem oksyscall_cp_c : Checked ⟨Fn.__syscall_cp_c.fn, place___syscall_cp_c⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem oksyscall_ret : Checked ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem oktoread : Checked ⟨Fn.__toread.fn, place___toread⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okvm_wait : Checked ⟨Fn.__vm_wait.fn, place___vm_wait⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okfread : Checked ⟨Fn.fread.fn, place_fread⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okfseek : Checked ⟨Fn.fseek.fn, place_fseek⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okftell : Checked ⟨Fn.ftell.fn, place_ftell⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okmemchr : Checked ⟨Fn.memchr.fn, place_memchr⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okmemcpy : Checked ⟨Fn.memcpy.fn, place_memcpy⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okopen_ : Checked ⟨Fn.open_.fn, place_open_⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem oksn_write : Checked ⟨Fn.sn_write.fn, place_sn_write⟩ :=
  ⟨by check_decodes, by decide +kernel⟩
private theorem okstring_read : Checked ⟨Fn.string_read.fn, place_string_read⟩ :=
  ⟨by check_decodes, by decide +kernel⟩

/-- Every linked member of the non-heap closure is checked. -/
theorem checkedOf {f : Sym} {e : Entry KernelData} (member : 0 < checkpointNoHeapCount f)
    (found : image.entry f = some e) (unlocked : f ≠ "__lockfile" ∧ f ≠ "__unlockfile") :
    Checked e := by
  unfold checkpointNoHeapCount at member
  split at member
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩))
    exact okerrno_location
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__fseeko_unlocked" = some ⟨Fn.__fseeko_unlocked.fn, place___fseeko_unlocked⟩))
    exact okfseeko_unlocked
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__ftello_unlocked" = some ⟨Fn.__ftello_unlocked.fn, place___ftello_unlocked⟩))
    exact okftello_unlocked
  · exact absurd rfl unlocked.1
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__lseek" = some ⟨Fn.__lseek.fn, place___lseek⟩))
    exact oklseek
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__mmap" = some ⟨Fn.__mmap.fn, place___mmap⟩))
    exact okmmap
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__munmap" = some ⟨Fn.__munmap.fn, place___munmap⟩))
    exact okmunmap
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__stdio_read" = some ⟨Fn.__stdio_read.fn, place___stdio_read⟩))
    exact okstdio_read
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__stdio_seek" = some ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩))
    exact okstdio_seek
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn, place___stdio_write⟩))
    exact okstdio_write
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__stdout_write" = some ⟨Fn.__stdout_write.fn, place___stdout_write⟩))
    exact okstdout_write
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__syscall_cp" = some ⟨Fn.__syscall_cp.fn, place___syscall_cp⟩))
    exact oksyscall_cp
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__syscall_cp_c" = some ⟨Fn.__syscall_cp_c.fn, place___syscall_cp_c⟩))
    exact oksyscall_cp_c
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩))
    exact oksyscall_ret
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__toread" = some ⟨Fn.__toread.fn, place___toread⟩))
    exact oktoread
  · exact absurd rfl unlocked.2
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "__vm_wait" = some ⟨Fn.__vm_wait.fn, place___vm_wait⟩))
    exact okvm_wait
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "fread" = some ⟨Fn.fread.fn, place_fread⟩))
    exact okfread
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "fseek" = some ⟨Fn.fseek.fn, place_fseek⟩))
    exact okfseek
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "ftell" = some ⟨Fn.ftell.fn, place_ftell⟩))
    exact okftell
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "memchr" = some ⟨Fn.memchr.fn, place_memchr⟩))
    exact okmemchr
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "memcpy" = some ⟨Fn.memcpy.fn, place_memcpy⟩))
    exact okmemcpy
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "open" = some ⟨Fn.open_.fn, place_open_⟩))
    exact okopen_
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "sn_write" = some ⟨Fn.sn_write.fn, place_sn_write⟩))
    exact oksn_write
  · cases Option.some.inj (found.symm.trans (rfl : image.entry "string_read" = some ⟨Fn.string_read.fn, place_string_read⟩))
    exact okstring_read
  · contradiction

/-- Every `.run` decision taken while a member of the non-heap closure other than
    `__lockfile` / `__unlockfile` runs is observed. Those two contain locked
    atomics and an FS-relative load; the reader never enters them because its
    FILE has `lock = -1`, which is established separately. -/
theorem checkpointNoHeapRunObserved {l : Launch} {x : LinuxUserProofs.VM.State image} {t : Thread KernelData}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (member : checkpointNoHeapCertificate.Member t.fn)
    (unlocked : t.fn ≠ "__lockfile" ∧ t.fn ≠ "__unlockfile") (i : StepInputs) :
    Observed l x.machine (.run i) := by
  obtain ⟨e, found, _⟩ := (running_relation ag run).boundary.rip
  exact runObserved ag run found (checkedOf member found unlocked) i

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
