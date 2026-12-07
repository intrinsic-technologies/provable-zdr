import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointBlockEdges

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser Img Lean

private def helper : Sym → Bool
  | "__ofl_add" | "__strchrnul" | "strchr" | "strlen" | "memset" => true
  | _ => false

def readerRegion : Region where
  root := "read_checkpoint"
  callee f := 0 < CheckpointLibraryPC.count f || helper f || f == "memory_map_weights"
  block f b :=
    if f = "__fdopen" then 3 ≤ b
    else if f = "fopen" then 11 ≤ b
    else if f = "read_checkpoint" then 1 ≤ b
    else 0 < CheckpointLibraryPC.count f || helper f || f == "memory_map_weights"

/-- Stop before executing a diagnostic, the reader epilogue, or the mapper.
    The short-read path reaches b24 before its call to exit. -/
def frontier (f : Sym) (b : Nat) : Bool :=
  f == "memory_map_weights" || (f == "read_checkpoint" && 22 ≤ b)

theorem readerRegion_other {f b} (member : readerRegion.block f b = true)
    (active : frontier f b = false) (library : ¬ CheckpointLibraryPC.certificate.Member f) :
    f ∈ ["__fdopen","fopen","read_checkpoint","__ofl_add","__strchrnul","strchr","strlen","memset"] := by
  apply Classical.byContradiction
  intro absent
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  obtain ⟨a,b',c,d,e,h,i,j⟩ := absent
  change ¬ 0 < CheckpointLibraryPC.count f at library
  by_cases mapper : f = "memory_map_weights"
  · simp [frontier,mapper] at active
  · simp [readerRegion,helper,a,b',c,library,mapper] at member

private abbrev Checked (f : Sym) (e : Entry KernelData) : Prop :=
  ∀ b body, readerRegion.block f b = true → frontier f b = false → e.func.blocks b = some body →
    readerRegion.edges f body = true

private theorem checked {f e} {n : Nat} (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (table : ∀ i : Fin n, (!readerRegion.block f i || frontier f i ||
        (e.func.blocks i).any (readerRegion.edges f)) = true) : Checked f e := by
  intro b body member active found
  have small : b < n := Nat.lt_of_not_ge (fun large => by rw [past b large] at found; contradiction)
  simpa only [member,active,found,Option.any_some,Bool.not_true,Bool.false_or] using table ⟨b,small⟩

private theorem linked {f e actual} (found : image.entry f = some e)
    (inImage : image.entry f = some actual) (ok : Checked f actual) : Checked f e :=
  Option.some.inj (inImage.symm.trans found) ▸ ok

macro "checkpoint_edges " name:str ns:ident : command => do
  let sym := ns.getId
  let fn := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ `fn)
  let past := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ `blocks_past)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ sym.toString))
  let thm := mkIdent (Name.mkSimple ("edges_" ++ sym.toString))
  `(private theorem $thm : Checked $name ⟨$fn,$place⟩ :=
      checked ($past _) (by decide +kernel))

macro "checkpoint_graph_case " f:ident found:ident name:str ns:ident : tactic => do
  let thm := mkIdent (Name.mkSimple ("edges_" ++ ns.getId.toString))
  `(tactic|
    (by_cases eqn : $f = $name
     · subst $f
       exact linked $found (Image.ofList_entry (code := code) namesNodup
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $name)) rfl) $thm))

set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

checkpoint_edges "__aio_close" __aio_close
checkpoint_edges "__errno_location" __errno_location
checkpoint_edges "__fseeko_unlocked" __fseeko_unlocked
checkpoint_edges "__ftello_unlocked" __ftello_unlocked
checkpoint_edges "__libc_free" __libc_free
checkpoint_edges "__lock" __lock
checkpoint_edges "__lockfile" __lockfile
checkpoint_edges "__lseek" __lseek
checkpoint_edges "__mmap" __mmap
checkpoint_edges "__munmap" __munmap
checkpoint_edges "__ofl_lock" __ofl_lock
checkpoint_edges "__ofl_unlock" __ofl_unlock
checkpoint_edges "__stdio_close" __stdio_close
checkpoint_edges "__stdio_read" __stdio_read
checkpoint_edges "__stdio_seek" __stdio_seek
checkpoint_edges "__stdio_write" __stdio_write
checkpoint_edges "__stdout_write" __stdout_write
checkpoint_edges "__syscall_cp" __syscall_cp
checkpoint_edges "__syscall_cp_c" __syscall_cp_c
checkpoint_edges "__syscall_ret" __syscall_ret
checkpoint_edges "__toread" __toread
checkpoint_edges "__unlist_locked_file" __unlist_locked_file
checkpoint_edges "__unlock" __unlock
checkpoint_edges "__unlockfile" __unlockfile
checkpoint_edges "__vm_wait" __vm_wait
checkpoint_edges "fclose" fclose
checkpoint_edges "fflush" fflush
checkpoint_edges "fread" fread
checkpoint_edges "free" free
checkpoint_edges "fseek" fseek
checkpoint_edges "ftell" ftell
checkpoint_edges "get_meta" get_meta
checkpoint_edges "memchr" memchr
checkpoint_edges "memcpy" memcpy
checkpoint_edges "nontrivial_free" nontrivial_free
checkpoint_edges "open" open_
checkpoint_edges "sn_write" sn_write
checkpoint_edges "string_read" string_read
checkpoint_edges "__ofl_add" __ofl_add
checkpoint_edges "__strchrnul" __strchrnul
checkpoint_edges "strchr" strchr
checkpoint_edges "strlen" strlen
checkpoint_edges "memset" memset
checkpoint_edges "__fdopen" __fdopen
checkpoint_edges "fopen" fopen
checkpoint_edges "read_checkpoint" read_checkpoint

private theorem registered {f e} (found : image.entry f = some e) : Checked f e := by
  checkpoint_graph_case f found "__aio_close" __aio_close
  checkpoint_graph_case f found "__errno_location" __errno_location
  checkpoint_graph_case f found "__fseeko_unlocked" __fseeko_unlocked
  checkpoint_graph_case f found "__ftello_unlocked" __ftello_unlocked
  checkpoint_graph_case f found "__libc_free" __libc_free
  checkpoint_graph_case f found "__lock" __lock
  checkpoint_graph_case f found "__lockfile" __lockfile
  checkpoint_graph_case f found "__lseek" __lseek
  checkpoint_graph_case f found "__mmap" __mmap
  checkpoint_graph_case f found "__munmap" __munmap
  checkpoint_graph_case f found "__ofl_lock" __ofl_lock
  checkpoint_graph_case f found "__ofl_unlock" __ofl_unlock
  checkpoint_graph_case f found "__stdio_close" __stdio_close
  checkpoint_graph_case f found "__stdio_read" __stdio_read
  checkpoint_graph_case f found "__stdio_seek" __stdio_seek
  checkpoint_graph_case f found "__stdio_write" __stdio_write
  checkpoint_graph_case f found "__stdout_write" __stdout_write
  checkpoint_graph_case f found "__syscall_cp" __syscall_cp
  checkpoint_graph_case f found "__syscall_cp_c" __syscall_cp_c
  checkpoint_graph_case f found "__syscall_ret" __syscall_ret
  checkpoint_graph_case f found "__toread" __toread
  checkpoint_graph_case f found "__unlist_locked_file" __unlist_locked_file
  checkpoint_graph_case f found "__unlock" __unlock
  checkpoint_graph_case f found "__unlockfile" __unlockfile
  checkpoint_graph_case f found "__vm_wait" __vm_wait
  checkpoint_graph_case f found "fclose" fclose
  checkpoint_graph_case f found "fflush" fflush
  checkpoint_graph_case f found "fread" fread
  checkpoint_graph_case f found "free" free
  checkpoint_graph_case f found "fseek" fseek
  checkpoint_graph_case f found "ftell" ftell
  checkpoint_graph_case f found "get_meta" get_meta
  checkpoint_graph_case f found "memchr" memchr
  checkpoint_graph_case f found "memcpy" memcpy
  checkpoint_graph_case f found "nontrivial_free" nontrivial_free
  checkpoint_graph_case f found "open" open_
  checkpoint_graph_case f found "sn_write" sn_write
  checkpoint_graph_case f found "string_read" string_read
  checkpoint_graph_case f found "__ofl_add" __ofl_add
  checkpoint_graph_case f found "__strchrnul" __strchrnul
  checkpoint_graph_case f found "strchr" strchr
  checkpoint_graph_case f found "strlen" strlen
  checkpoint_graph_case f found "memset" memset
  checkpoint_graph_case f found "__fdopen" __fdopen
  checkpoint_graph_case f found "fopen" fopen
  checkpoint_graph_case f found "read_checkpoint" read_checkpoint
  intro b body allowed active _
  simp_all [readerRegion,frontier,CheckpointLibraryPC.count,helper]

def readerGraph : Graph readerRegion where
  stop := frontier
  entry := by
    intro f F yes _
    by_cases fdopen : f = "__fdopen"
    · subst f; contradiction
    by_cases fopen : f = "fopen"
    · subst f; contradiction
    by_cases reader : f = "read_checkpoint"
    · subst f; contradiction
    simpa only [readerRegion,ite_eq_right fdopen,ite_eq_right fopen,ite_eq_right reader] using yes
  edges := fun _ _ _ _ mem active found body => registered found _ _ mem active body

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
