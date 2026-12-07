import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalRead
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalSeek
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalClose
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalFlush
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalWrite
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpen
import ProvableZdr.Llama2c.Musl.Stdio.LibraryWalk

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior Img Lean
open CheckpointLibraryPC (certificate)

private abbrev LocalEntry (e : Entry KernelData) := ∀ b body, e.func.blocks b = some body → ExpiryLocal code body

private theorem linked {f e linkedEntry} (found : image.entry f = some e)
    (atImage : image.entry f = some linkedEntry) (checked : LocalEntry linkedEntry) : LocalEntry e :=
  Option.some.inj (atImage.symm.trans found) ▸ checked

macro "checkpoint_local_case " f:ident found:ident sym:str ns:ident : tactic => do
  let fn := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ ns.getId ++ `fn)
  let placement := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ ns.getId.toString))
  let blocks := mkIdent (`ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality ++ ns.getId ++ `blocks)
  `(tactic|
    (by_cases name : $f = $sym
     · subst $f
       exact linked (linkedEntry := ⟨$fn,$placement⟩) $found
         (Image.ofList_entry (code := code) namesNodup
           (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl) $blocks))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem registered (f : Sym) (e : Entry KernelData) (member : certificate.Member f)
    (found : image.entry f = some e) : LocalEntry e := by
  by_cases alloc : f ∈ allocatorNames
  · exact (allocatorRegistered _ alloc).locality e found
  checkpoint_local_case f found "fread" fread
  checkpoint_local_case f found "__stdio_read" __stdio_read
  checkpoint_local_case f found "__toread" __toread
  checkpoint_local_case f found "string_read" string_read
  checkpoint_local_case f found "fseek" fseek
  checkpoint_local_case f found "ftell" ftell
  checkpoint_local_case f found "__fseeko_unlocked" __fseeko_unlocked
  checkpoint_local_case f found "__ftello_unlocked" __ftello_unlocked
  checkpoint_local_case f found "__lseek" __lseek
  checkpoint_local_case f found "__stdio_seek" __stdio_seek
  checkpoint_local_case f found "fclose" fclose
  checkpoint_local_case f found "__stdio_close" __stdio_close
  checkpoint_local_case f found "__aio_close" __aio_close
  checkpoint_local_case f found "__ofl_lock" __ofl_lock
  checkpoint_local_case f found "__ofl_unlock" __ofl_unlock
  checkpoint_local_case f found "__unlist_locked_file" __unlist_locked_file
  checkpoint_local_case f found "fflush" fflush
  checkpoint_local_case f found "__unlockfile" __unlockfile
  checkpoint_local_case f found "__lockfile" __lockfile
  checkpoint_local_case f found "__stdio_write" __stdio_write
  checkpoint_local_case f found "__stdout_write" __stdout_write
  checkpoint_local_case f found "sn_write" sn_write
  checkpoint_local_case f found "memchr" memchr
  checkpoint_local_case f found "open" open_
  checkpoint_local_case f found "__syscall_cp" __syscall_cp
  checkpoint_local_case f found "__syscall_cp_c" __syscall_cp_c
  exfalso
  simp only [allocatorNames,List.mem_cons,List.not_mem_nil,or_false,not_or] at alloc
  change 0 < CheckpointLibraryPC.count f at member
  simp_all [CheckpointLibraryPC.count]

/-- Every reached cursor of the checked reader library commutes with timer expiry,
    including the residual instructions before a nested return. -/
theorem localCursors : LocalCursors := by
  intro t root s atCursor member
  obtain ⟨e,found,⟨body,block⟩,is,_,pos,bodyEq,_⟩ := atCursor
  have whole := registered t.fn e member found t.label body block
  rw [← ((instrs.fn t.fn e found).block _ _ block).block] at whole
  have tail := residual_local whole t.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
