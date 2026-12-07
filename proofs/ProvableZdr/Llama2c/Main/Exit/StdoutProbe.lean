import ProvableZdr.Llama2c.Pipe.Completion
import ProvableZdr.Llama2c.Main.Cleanup.StdinReply
import ProvableZdr.Llama2c.Musl.Stdio.StdoutRequest
import LinuxUserProofs.VM.GrowingStacks

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition Musl.Stdio Img

/-- The stdout pipe reports ENOTTY for musl's first-write probe, preserving
the queue, user memory and every other field. It consumes no recorded answer. -/
theorem stdoutProbeDispatch {s : KernelState} {tid : Tid} {sink : PipeId}
    (current : s.external.current = some tid)
    (output : descriptorFile? s tid 1 = some (pipeFile sink 1))
    (noKvm : NoKvm s.external) (a : RawArguments) (fd : a.arg1 = 1) (cmd : a.arg2 = TIOCGWINSZ)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute s.external 16 a answers cpu =
      if answers = [] then .ok ⟨.returns Errno.ENOTTY.result,s.external,[]⟩ else .error (.input .extra) := by
  obtain ⟨table,selected,d,number,opened⟩ := Pipe.resolve_fd current output
  have descriptor : (a.arg1.setWidth 32).toNat = d.descriptor := by rw [fd,number]; rfl
  let body := Ioctl.execute (Ioctl.Arguments.decode a)
  let ctx : Context := ⟨s.external,answers,[],some [],cpu⟩
  have found := descriptorContext_run s.external table d.descriptor d.entry d.openFile ctx
    d.descriptorPresent d.openFilePresent
  have ran : body.run ctx = .ok (.returns Errno.ENOTTY.result,ctx) := by
    simp only [body,Ioctl.execute,Ioctl.Arguments.decode,getFileTable,StateT.run_bind,StateT.run_get,
      pure_bind,StateT.run_pure,selected,descriptor,cmd,ctx] at found ⊢
    rw [found]
    change (FileOperations.ioctl d Ioctl.TIOCGWINSZ a.arg3).run _ = _
    simp [FileOperations.ioctl,opened,pipeFile,OpenFile.hasFlag]
    rfl
  have present : s.external.currentTask?.isSome = true := by
    cases h : s.external.currentTask? with
    | none => simp [KernelData.currentFileTable?,h] at selected
    | some _ => rfl
  exact runOutcome_release_rest _ _ answers answers (growingStacks body) Errno.ENOTTY.result
    (growingStacks_run_ok body ⟨s.external,answers,[],none,cpu⟩ ctx _ ran) noKvm.allKvmReferenced present

/-- The first stdout callback installs the ordinary writer before its ioctl.
The actual instruction packet is allowed and yields ENOTTY for the empty recording. -/
theorem firstWriterProbe {l : Launch} {s : KernelState} (c : Call) (mem : c.mem = s.external)
    (rep : FileRep c.mem (word c.args 7) .stdout) (access : FileAccess c.mem (word c.args 7))
    (frame : PipeFrame l s) (current : s.external.current = some l.tid) (noKvm : NoKvm s.external)
    (rs : List (Frame KernelData)) :
    ∃ t v regs, Thread.enterFn image "__stdout_write" c.args c.mem rs = some t ∧
      StepsLe image 12 t (StdoutWrite.block 2 Fn.__stdout_write.b2 v (StdoutWrite.installed c) rs) ∧
      (StdoutWrite.block 2 Fn.__stdout_write.b2 v (StdoutWrite.installed c) rs).blockStep image =
        .kernel regs (StdoutWrite.installed c) (.block "__stdout_write" 2 3 rs) ∧
      StdoutWrite.Saved c regs ∧ callNumber regs = SYS_ioctl ∧ (callArguments regs).arg1 = 1 ∧
      (callArguments regs).arg2 = TIOCGWINSZ ∧ (callArguments regs).arg3 = c.rsp-16 ∧
      argsOk (callNumber regs).toNat (callArguments regs) = true ∧
      ∀ answers cpu, Syscalls.execute (StdoutWrite.installed c) (callNumber regs) (callArguments regs) answers cpu =
        if answers = [] then .ok ⟨.returns Errno.ENOTTY.result,StdoutWrite.installed c,[]⟩
        else .error (.input .extra) := by
  obtain ⟨t,v,regs,ent,walk,site,save,nr,fd,cmd,arg,_⟩ := StdoutWrite.request c rep access rs
  refine ⟨t,v,regs,ent,walk,site,save,nr,fd,cmd,arg,?_,?_⟩
  · rw [nr]
    change ((callArguments regs).arg1 == 1 && (callArguments regs).arg2 == TIOCGWINSZ) = true
    rw [fd,cmd]; decide
  · intro answers cpu
    rw [nr]
    obtain ⟨b,eq⟩ := (KeptBytes.store c.mem (word c.args 7+72) (0x40efff : Ptr)).eq
    change StdoutWrite.installed c = {c.mem with backing := b} at eq
    rw [eq,mem]
    exact stdoutProbeDispatch (s := {s with external := {s.external with backing := b}}) current
      frame.stdout ⟨noKvm.files,noKvm.vms⟩ _ fd cmd answers cpu

end ProvableZdr.Llama2c.Main.Exit
