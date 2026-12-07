import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
import Lean.Elab.Command
import Lean.Elab.Tactic

/-! # File-page frame of the non-heap checkpoint closure

Every lifted block of the 25 functions in `checkpointNoHeapClosure` keeps the
file system's bytes and the separation of writable pages from file pages
(`BuildTokenizerSampler.ClosureWrites`). Used by the per-call `stepInv` obligations for
instruction steps. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites

open X86Proofs.VM LinuxUser
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUserProofs
open Lean Elab Tactic Command

/-- An indirect `call [am]` writes only its return address, below RSP. -/
theorem callMemKeeps {p am rs} :
    OpKeeps (.exec p (ForAllInputs (DataCallMemPre p am))
      (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) rs) := by
  intro args m v k ev start files
  rw [exec_callMem_kernel_ptr] at ev
  split at ev
  · rename_i h
    cases ev
    exact files.store h.1.1
  · cases ev

/-- An indirect `call reg` writes only its return address, below RSP. -/
theorem callRegKeeps {p target ret rs} :
    OpKeeps (.exec p (ForAllInputs (DataCallPre p target)) (callEffect target ret) rs) := by
  intro args m v k ev start files
  rw [exec_callReg_kernel] at ev
  split at ev
  · rename_i h
    cases ev
    exact files.store h.1
  · cases ev

/-- `check_file_write`, extended with indirect calls through memory or a register. -/
elab "check_file_write_cm" : tactic => do
  let goal ← getMainTarget
  let op := goal.getAppArgs.back!
  if op.isAppOf ``OpOn.exec then
    let args := op.getAppArgs
    let pre := args[args.size - 3]!
    if (pre.find? (·.isConstOf ``DataCallMemPre)).isSome then
      evalTactic (← `(tactic| exact callMemKeeps))
      return
    if (pre.find? (·.isConstOf ``DataCallPre)).isSome then
      evalTactic (← `(tactic| exact callRegKeeps))
      return
  evalTactic (← `(tactic| check_file_write))

macro "check_file_body_cm" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [cutBlock,BodyKeeps,and_true]
   repeat' apply And.intro
   all_goals first | exact True.intro | check_file_write_cm))

/-- `certify_file_blocks` with `check_file_body_cm` for each block. -/
elab "certify_file_blocks_cm " symbol:ident count:num " as " result:ident : command => do
  let name := symbol.getId
  let path := `ProvableZdr.Llama2c.Img.Fn ++ name
  let ir := mkIdent (path ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ name.toString))
  let theoremName := fun (i : Nat) => mkIdent <| result.getId.appendAfter ("_b" ++ toString i)
  for i in [:count.getNat] do
    let b := mkIdent (path ++ Name.mkSimple ("b" ++ toString i))
    let h := theoremName i
    elabCommand (← `(private theorem $h (π : Placement) : BodyKeeps ($b π) := by check_file_body_cm $b))
  let rec tree (fuel index stride : Nat) : CommandElabM Term := do
    if index ≥ count.getNat then return ← `(tableNil)
    match fuel with
    | 0 => throwError "inconsistent block count"
    | n+1 =>
      let h := theoremName index
      let left ← tree n (index+stride) (2*stride)
      let right ← tree n (index+2*stride) (2*stride)
      `(tableNode _ _ _ ($h $place) $left $right)
  let proof ← tree (count.getNat+1) 0 1
  elabCommand (← `(theorem $result : ∀ b body, ($ir $place).blocks b = some body → BodyKeeps body :=
    $proof))

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

certify_file_blocks_cm __fseeko_unlocked 14 as wfseeko_unlocked
certify_file_blocks_cm __ftello_unlocked 10 as wftello_unlocked
certify_file_blocks __lockfile 15 as wlockfile
certify_file_blocks __lseek 3 as wlseek
certify_file_blocks __mmap 16 as wmmap
certify_file_blocks __stdio_read 15 as wstdio_read
certify_file_blocks __stdio_seek 1 as wstdio_seek
certify_file_blocks __stdio_write 17 as wstdio_write
certify_file_blocks __stdout_write 7 as wstdout_write
certify_file_blocks __syscall_cp 1 as wsyscall_cp
certify_file_blocks __syscall_cp_c 3 as wsyscall_cp_c
certify_file_blocks_cm __toread 6 as wtoread
certify_file_blocks __unlockfile 8 as wunlockfile
certify_file_blocks_cm fread 22 as wfread
certify_file_blocks fseek 7 as wfseek
certify_file_blocks ftell 7 as wftell
certify_file_blocks memchr 24 as wmemchr
certify_file_blocks memcpy 8 as wmemcpy
certify_file_blocks open_ 10 as wopen_
certify_file_blocks sn_write 8 as wsn_write
certify_file_blocks string_read 6 as wstring_read

theorem checkpointNoHeapWrites : ClosureWrites checkpointNoHeapCertificate := by
  intro f e member found
  change 0 < checkpointNoHeapCount f at member
  unfold checkpointNoHeapCount at member
  split at member
  · exact sharedWrites (by decide) found
  · registered_write found "__fseeko_unlocked" Fn.__fseeko_unlocked.fn place___fseeko_unlocked wfseeko_unlocked
  · registered_write found "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked wftello_unlocked
  · registered_write found "__lockfile" Fn.__lockfile.fn place___lockfile wlockfile
  · registered_write found "__lseek" Fn.__lseek.fn place___lseek wlseek
  · registered_write found "__mmap" Fn.__mmap.fn place___mmap wmmap
  · exact sharedWrites (by decide) found
  · registered_write found "__stdio_read" Fn.__stdio_read.fn place___stdio_read wstdio_read
  · registered_write found "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek wstdio_seek
  · registered_write found "__stdio_write" Fn.__stdio_write.fn place___stdio_write wstdio_write
  · registered_write found "__stdout_write" Fn.__stdout_write.fn place___stdout_write wstdout_write
  · registered_write found "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp wsyscall_cp
  · registered_write found "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c wsyscall_cp_c
  · exact sharedWrites (by decide) found
  · registered_write found "__toread" Fn.__toread.fn place___toread wtoread
  · registered_write found "__unlockfile" Fn.__unlockfile.fn place___unlockfile wunlockfile
  · exact sharedWrites (by decide) found
  · registered_write found "fread" Fn.fread.fn place_fread wfread
  · registered_write found "fseek" Fn.fseek.fn place_fseek wfseek
  · registered_write found "ftell" Fn.ftell.fn place_ftell wftell
  · registered_write found "memchr" Fn.memchr.fn place_memchr wmemchr
  · registered_write found "memcpy" Fn.memcpy.fn place_memcpy wmemcpy
  · registered_write found "open" Fn.open_.fn place_open_ wopen_
  · registered_write found "sn_write" Fn.sn_write.fn place_sn_write wsn_write
  · registered_write found "string_read" Fn.string_read.fn place_string_read wstring_read
  · contradiction

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
