import ProvableZdr.Llama2c.Musl.Stdio.ReadFileBytes
import ProvableZdr.Llama2c.Musl.Stdio.ReadState
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

theorem memory {c k buf sp v out} (f : File c k) (e : Effect f buf sp v out) (sel : k.currentSpace?=some sp)
    (nofile : ∀ x ∈ entries c buf, NoFilePages sp x.address x.length)
    (apart : ∀ x ∈ entries c buf, CodeApart k code sp x.address x.length) :
    out.current=k.current ∧ out.tasks=k.tasks ∧ out.spaces=k.spaces ∧ CodeKept k out code ∧ out.processes=k.processes := by
  rcases e with ⟨_,rfl⟩|transferred
  · exact ⟨rfl,rfl,rfl,.of_backing rfl,rfl⟩
  obtain ⟨cur,task,space,code_⟩ := transferred.memory sel nofile apart
  refine ⟨cur,task,space,code_,?_⟩
  cases transferred with
  | failed => rfl
  | transferred _ _ copy =>
    obtain ⟨_,rfl,_⟩ := writeIovecBytes_memory sel nofile apart copy
    rfl
  | stopped _ _ copy =>
    obtain ⟨_,rfl,_⟩ := writeIovecBytes_memory sel nofile apart copy
    split <;> rfl

set_option maxRecDepth 8192 in
theorem resumeAddress : image.blockAddr "__stdio_read" 4 = some 0x40ef7b :=
  Image.blockAddr_of_entry (Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_read.fn,place___stdio_read⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl) 4

/-- Every VM reply to the vector read instruction is either rejected or
resumes at 0x40ef7b with the exact bytes and offset effect of the regular
file. ReturnedRegs retains the register facts needed by the FILE epilogue. -/
theorem vmReply {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c fd buf sp size pages}
    {v : Regs} {s : List (Frame KernelData)} (agree : Agrees L x)
    (pending : PendingCall x tid "__stdio_read" 3 4 s v) (req : Request c buf fd False v)
    (f : File c x.machine.external) (h : VectorRoom c buf x.machine.external sp)
    (desc : ((callArguments v).arg1.setWidth 32).toNat = f.file.descriptor)
    (r : ReadIovecRegularContext x.machine.external (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? x.machine.external (f.context buf sp).toTransfer = some r)
    (contents : x.machine.external.fileSystem.contents.get? f.file.file = some (.known size pages))
    (separate : r.destinationFollowsSource = false)
    (direct : Writable code x.machine.external (word c.args 6) (directLength c))
    (buffer : Writable code x.machine.external buf 1024)
    (nofile : ∀ u ∈ entries c buf, NoFilePages sp u.address u.length)
    (apart : ∀ u ∈ entries c buf, CodeApart x.machine.external code sp u.address u.length)
    (noKvm : NoKvm x.machine.external) (quiet : CurrentQuiet x.machine.external)
    (handler : ¬HandlerAt x.machine.external tid 0x40ef7b) (answers : List Answer) :
    (linuxUserVM image K).step x (.reply answers) = .reject ∨
    ∃ raw out w z, Result f buf size pages raw out ∧ ReturnedRegs v raw w ∧
      CallReturns L x answers tid "__stdio_read" 4 s (Fn.__stdio_read.b4 place___stdio_read) out w z := by
  have nr : callNumber v = 19 := req.nr
  have vec : (callArguments v).arg2 = vector c := req.base
  have cnt : (callArguments v).arg3.setWidth 32 = 2 := by rw [req.length]; rfl
  have rc := pending.reply_memory_every agree (Effect f buf sp) quiet nr
    (fun ans => everyReply f h _ desc vec cnt r known separate direct buffer nofile noKvm ans profileCpu)
    (fun _ _ e => by obtain ⟨a,b,d,code_,_⟩ := memory f e h.selected nofile apart; exact ⟨a,b,d,code_⟩)
    (fun _ _ e => (memory f e h.selected nofile apart).2.2.2.2)
    (fun _ _ e => by
      rcases e with ⟨rfl,_⟩ | transferred
      · decide
      · exact transferred.restart) (syscallSite false).func (by rfl) resumeAddress handler answers
  rcases rc with rejected|⟨raw,out,e,w,z,regs,resumed⟩
  · exact .inl rejected
  · exact .inr ⟨raw,out,w,z,exactBytes f contents e,regs,resumed⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
