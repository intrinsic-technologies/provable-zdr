import ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalar

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalar
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Img ReadFileVector ReadRequest

structure Received {c k} (f : File c k) (buf : Ptr) (pages : Pages) (n : Nat) (out : KernelData) : Prop where
  frame : KeptBytes k out [(buf,1024)]
  bytes : ∀ i < n, memByte out (buf+BitVec.ofNat 64 i) = FileContents.byte pages k.backing (f.file.openFile.offset+i)

/-- Contents and physical footprint of a successful scalar file transfer.
The successful zero count is possible only at or beyond the file end. -/
inductive Result {c k} (f : File c k) (buf : Ptr) (size : Nat) (pages : Pages) : Ptr → KernelData → Prop
  | error (e : ReadError) : Result f buf size pages e.toErrno.result k
  | copied (n : Nat) (out : KernelData) (cap : n ≤ 1024) (avail : n ≤ size-f.file.openFile.offset)
    (eof : n = 0 → size ≤ f.file.openFile.offset) (got : Received f buf pages n out) :
    Result f buf size pages (BitVec.ofNat 64 n)
      (out.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset+n))

private theorem received {c k buf sp n pages b} (f : File c k) (w : Destination k sp buf 1024)
    (fits : n ≤ 1024) (store : sp.writeBytes k.backing buf.toNat (fileSlice k.backing pages f.file.openFile.offset n) = some b) :
    Received f buf pages n {k with backing:=b} := by
  let bytes := fileSlice k.backing pages f.file.openFile.offset n
  have len : bytes.length = n := fileSlice_length ..
  have selected := w.selected
  cases task : k.currentTask? with
  | none => simp [KernelData.currentSpace?,task] at selected
  | some t =>
    have space : k.space? t.space = some sp := by simpa [KernelData.currentSpace?,task] using selected
    have valid : bytes.length ≤ 1024 := len ▸ fits
    have write : k.copyToUser buf.toNat bytes = some {k with backing:=b} := by
      rw [copyToUser_of_noFile task space (w.nofile.sub (Nat.le_refl _) (Nat.add_le_add_left valid _))]
      change (sp.writeBytes k.backing buf.toNat bytes).map _ = _; rw [store]; rfl
    have copied := w.copy valid write
    exact ⟨copied.frame,fun i hi => (copied.bytes i (len ▸ hi)).trans (fileSlice_byte _ _ _ n i hi)⟩

theorem exactBytes {c k buf sp size pages v out} (f : File c k) (w : Destination k sp buf 1024)
    (known : k.fileSystem.contents.get? f.file.file = some (.known size pages)) (effect : Effect f buf sp v out) :
    Result f buf size pages v out := by
  obtain ⟨ch,ran⟩ := effect
  have shape := read_regular_effect_shape k (context f buf sp) ch w.selected w.nofile ran
  cases ch with
  | failedBeforeTransfer e => obtain ⟨rfl,rfl⟩ := shape; exact .error e
  | transferred s =>
    obtain ⟨b,store,rfl,rfl⟩ := shape
    obtain ⟨src,cap,avail,sz⟩ := source f s.regular s.count.bounded known
    rw [src] at store
    refine .copied _ _ cap avail ?_ (received f w cap store)
    intro zero
    rcases s.count.allowedOfZero zero with empty|eof
    · contradiction
    · exact sz ▸ eof
  | stoppedDuringTransfer s =>
    obtain ⟨b,store,rfl,rfl⟩ := shape
    obtain ⟨src,cap,avail,_⟩ := source f s.regular s.copied.property known
    rw [src] at store
    by_cases zero : s.copied.val = 0
    · rw [zero] at store
      change sp.writeBytes k.backing buf.toNat [] = some b at store
      unfold AddressSpace.writeBytes at store
      simp only [Option.bind_eq_bind,guard] at store
      split at store
      · change some k.backing = some b at store
        cases store; simp only [zero,↓reduceIte]; exact .error .copyFault
      · contradiction
    · simp only [ite_eq_right zero]
      exact .copied _ _ cap avail (fun eq => False.elim (zero eq)) (received f w cap store)

set_option maxRecDepth 8192 in
theorem resumeAddress : image.blockAddr "__stdio_read" 10 = some 0x40efbf :=
  Image.blockAddr_of_entry (Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_read.fn,place___stdio_read⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl) 10

theorem vmReply {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c fd buf sp size pages}
    {v : Regs} {s : List (Frame KernelData)} (agree : Agrees L x)
    (pending : PendingCall x tid "__stdio_read" 9 10 s v) (req : Request c buf fd True v)
    (f : File c x.machine.external) (w : Destination x.machine.external sp buf 1024)
    (desc : f.file.descriptor = ((callArguments v).arg1.setWidth 32).toNat)
    (known : x.machine.external.fileSystem.contents.get? f.file.file = some (.known size pages))
    (separate : (regular (buf:=buf) (sp:=sp) f known).destinationFollowsSource = false)
    (range : AddressSpace.isUserRange buf.toNat 1024 = true) (apart : CodeApart x.machine.external code sp buf.toNat 1024)
    (noKvm : NoKvm x.machine.external) (quiet : CurrentQuiet x.machine.external)
    (handler : ¬HandlerAt x.machine.external tid 0x40efbf) (answers : List Answer) :
    (linuxUserVM image K).step x (.reply answers) = .reject ∨
    ∃ raw out regs z, Result f buf size pages raw out ∧ ReturnedRegs v raw regs ∧
      CallReturns L x answers tid "__stdio_read" 10 s (Fn.__stdio_read.b10 place___stdio_read) out regs z := by
  have noRestart (raw out) (effect : Effect f buf sp raw out) : Errno.restartCode? raw = none := by
    cases exactBytes f w known effect with
    | error e => cases e <;> decide
    | copied n out cap avail eof got =>
      exact restartCode?_ofNat (Nat.le_trans cap (by decide : 1024 ≤ Files.maxRwCount))
  have rc := pending.reply_memory_every agree (Effect f buf sp) quiet (show callNumber v = 0 from req.nr)
    (fun ans => everyReply f w known separate range _ desc req.base req.length noKvm ans)
    (fun _ _ e => (memory f w apart e).1) (fun _ _ e => (memory f w apart e).2) noRestart
    (syscallSite true).func (by rfl) resumeAddress handler answers
  rcases rc with rejected|⟨raw,out,e,regs,z,returned,resumed⟩
  · exact .inl rejected
  · exact .inr ⟨raw,out,regs,z,exactBytes f w known e,returned,resumed⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalar
