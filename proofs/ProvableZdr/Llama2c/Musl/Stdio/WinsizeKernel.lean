import ProvableZdr.Llama2c.Musl.Stdio.WinsizeCopy
import ProvableZdr.Llama2c.Musl.Stdio.WriteTarget
import ProvableZdr.Llama2c.Musl.Stdio.StdoutRequest

namespace ProvableZdr.Llama2c.Musl.Stdio.Winsize
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

theorem Effect.memory {k sp p v out} (h : Buffer k sp p) (e : Effect k sp p v out) :
    out.current=k.current ∧ out.tasks=k.tasks ∧ out.spaces=k.spaces ∧ CodeKept k out code := by
  cases e with
  | hungUp => exact ⟨rfl,rfl,rfl,CodeKept.of_backing rfl⟩
  | reported size n b bound wrote =>
    exact ⟨rfl,rfl,rfl,h.codeApart.codeKept (Nat.le_trans (List.length_take_le ..) bound) wrote⟩

private theorem dispatch {k p fd id} (a : RawArguments)
    (d : WriteRequest.TtyFd k fd id) (fdArg : (a.arg1.setWidth 32).toNat=fd)
    (ordinary : d.descriptor.openFile.hasFlag OpenFlags.O_PATH=false)
    (cmd : a.arg2=0x5413) (arg : a.arg3=p) (answers : List Answer) {growths cpu} :
    (Ioctl.execute (Ioctl.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩=
      (Outcome.returns <$> Ioctl.Winsize.execute p).run ⟨k,answers,[],growths,cpu⟩ := by
  let desc := d.descriptor
  have lookup := descriptorContext_run k d.table desc.descriptor desc.entry desc.openFile
    ⟨k,answers,[],growths,cpu⟩ desc.descriptorPresent desc.openFilePresent
  simp only [Ioctl.execute,Ioctl.Arguments.decode,getFileTable,d.selected,StateT.run_bind,StateT.run_get,
    pure_bind,StateT.run_pure,fdArg,←d.number,cmd,arg]
  dsimp only [desc] at lookup
  rw [lookup]
  change (FileOperations.ioctl desc 0x5413 p).run _=_
  simp only [FileOperations.ioctl,desc,d.target,ordinary,Bool.not_false,↓reduceIte,Ioctl.TIOCGWINSZ,beq_self_eq_true]
  cases k.ttyRole? id with
  | none => rfl
  | some role => cases role <;> rfl

/-- Every reply to the actual ioctl dispatch either rejects or returns with a
hangup, a complete winsize copy, or an exact partial copy and EFAULT. -/
theorem everyReply {k sp p id} (h : Buffer k sp p) (a : RawArguments)
    (d : WriteRequest.TtyFd k ((a.arg1.setWidth 32).toNat) id)
    (ordinary : d.descriptor.openFile.hasFlag OpenFlags.O_PATH=false)
    (cmd : a.arg2=0x5413) (arg : a.arg3=p) (kvm : k.allKvmReferenced=true)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ e, Syscalls.execute k 16 a answers cpu=.error (.input e)) ∨
    ∃ value out, Effect k sp p value out ∧ Syscalls.execute k 16 a answers cpu=.ok ⟨.returns value,out,[]⟩ := by
  let body := Ioctl.execute (Ioctl.Arguments.decode a)
  have route := dispatch (growths:=some []) (cpu:=cpu) a d rfl ordinary cmd arg answers
  have present : k.currentTask?.isSome=true := by
    cases ht : k.currentTask? with
    | some => rfl
    | none => have sel := h.selected; simp [KernelData.currentSpace?,ht] at sel
  rcases handler (growths:=some []) (cpu:=cpu) h answers with ⟨e,ng,bad⟩|⟨raw,out,rest,e,ran⟩
  · have refuse := growingStacks_run_refused body ⟨k,answers,[],none,cpu⟩ e ng
      (route.trans (by simp only [StateT.run_map,bad]; rfl))
    exact .inl ⟨e,runOutcome_release_error k answers (growingStacks body) _ refuse⟩
  · have grown := growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ ⟨out,rest,[],some [],cpu⟩ (.returns raw)
      (route.trans (by simp only [StateT.run_map,ran]; rfl))
    apply runOutcome_release_every (body:=growingStacks body) (Effect k sp p) e grown
    · cases e <;> exact kvm
    · cases e <;> exact present

/-- A hangup is an accepting reply and leaves user memory intact. -/
theorem hangupReply {k sp p id} (h : Buffer k sp p) (a : RawArguments)
    (d : WriteRequest.TtyFd k ((a.arg1.setWidth 32).toNat) id)
    (ordinary : d.descriptor.openFile.hasFlag OpenFlags.O_PATH=false)
    (cmd : a.arg2=0x5413) (arg : a.arg3=p) (kvm : k.allKvmReferenced=true) (cpu : CpuInfo) :
    Syscalls.execute k 16 a [.error Errno.EIO] cpu=.ok ⟨.returns Errno.EIO.result,k,[]⟩ := by
  let ans := [Answer.error Errno.EIO]
  have route := dispatch (growths:=some []) (cpu:=cpu) a d rfl ordinary cmd arg ans
  refine runOutcome_growing_release_returns k k ans (Ioctl.execute (Ioctl.Arguments.decode a)) _
    (growths:=some []) (cpu':=cpu) ?_ kvm ?_
  · have read : Ioctl.Winsize.Choice.read.run ⟨k,ans,[],some [],cpu⟩=
        .ok (.hungUp,⟨k,[],[],some [],cpu⟩) := hangup ⟨k,[],[],some [],cpu⟩
    exact route.trans (by simp only [StateT.run_map,Ioctl.Winsize.execute,StateT.run_bind,read]; rfl)
  · cases ht : k.currentTask? with
    | some => rfl
    | none => have sel := h.selected; simp [KernelData.currentSpace?,ht] at sel

end ProvableZdr.Llama2c.Musl.Stdio.Winsize
