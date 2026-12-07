import ProvableZdr.Llama2c.Main.Cleanup.StdinSeek
import ProvableZdr.Llama2c.Pipe.Site
import ProvableZdr.Llama2c.Pipe.Dispatch
import LinuxUserProofs.VM.SyscallCommon

namespace ProvableZdr.Llama2c.Main.Cleanup

open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

/-- Run the VFS pipe branch of lseek. No choice, offset update, buffer transfer
or other kernel write occurs for any signed displacement. -/
theorem stdinSeekBody {s : KernelState} {tid : Tid} {source : PipeId}
    (current : s.external.current = some tid)
    (input : descriptorFile? s tid 0 = some (pipeFile source 0))
    (a : RawArguments) (fd : a.arg1 = 0) (mode : a.arg3 = SEEK_CUR)
    (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    let ctx : Context := ⟨s.external,answers,[],growths,cpu⟩
    (Lseek.execute (Lseek.Arguments.decode a)).run ctx = .ok (Errno.ESPIPE.result,ctx) := by
  intro ctx
  obtain ⟨table,selected,d,number,opened⟩ := Pipe.resolve_fd current input
  have descriptor : (a.arg1.setWidth 32).toNat = d.descriptor := by rw [fd,number]; rfl
  have found := descriptorContext_run s.external table d.descriptor d.entry d.openFile ctx
    d.descriptorPresent d.openFilePresent
  have route : FileOperations.llseekRoute d = .error Errno.ESPIPE := by
    simp [FileOperations.llseekRoute,opened,pipeFile]
  have ordinary : d.openFile.hasFlag OpenFlags.O_PATH = false := by
    simp [opened, OpenFile.hasFlag, pipeFile]
  simp only [Lseek.execute,Lseek.Arguments.decode,getFileTable,StateT.run_bind,StateT.run_get,
    pure_bind,selected,StateT.run_pure,descriptor,found,ordinary,mode,route,ctx]
  rfl

/-- The only accepted answer is empty. Its exact result keeps the entire
kernel, including the source and sink queues and the filesystem backing. -/
theorem stdinSeekDispatch {l : Launch} {s : KernelState} (frame : PipeFrame l s)
    (current : s.external.current = some l.tid) (noKvm : NoKvm s.external)
    (a : RawArguments) (fd : a.arg1 = 0) (mode : a.arg3 = SEEK_CUR)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute s.external 8 a answers cpu =
      if answers = [] then .ok ⟨.returns Errno.ESPIPE.result,s.external,[]⟩
      else .error (.input .extra) := by
  have present : s.external.currentTask?.isSome = true := by
    obtain ⟨table,selected,_⟩ := Pipe.resolve_fd current frame.stdin
    cases h : s.external.currentTask? with
    | none => simp [KernelData.currentFileTable?,h] at selected
    | some _ => rfl
  exact runOutcome_release_rest _ _ answers answers
    (Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode a)) Errno.ESPIPE.result
    (by simp only [StateT.run_map,stdinSeekBody current frame.stdin a fd mode answers none cpu]; rfl)
    noKvm.allKvmReferenced present

end ProvableZdr.Llama2c.Main.Cleanup
