import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernel

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

abbrev Effect {c k} (f : File c k) (buf : Ptr) (sp : AddressSpace) (v : Ptr) (out : KernelData) :=
  (v = Errno.EFAULT.result ∧ out = k) ∨ ReadvTransferOutcome k (f.context buf sp) v out

/-- The whole Linux syscall dispatcher for the readv in musl: stack-growth
handling, transfer to both user buffers, the no-KVM release, and rejection
of unused oracle answers. -/
theorem everyReply {c buf k sp} (f : File c k) (h : VectorRoom c buf k sp) (a : RawArguments)
    (fd : (a.arg1.setWidth 32).toNat = f.file.descriptor) (iov : a.arg2 = vector c) (two : a.arg3.setWidth 32 = 2)
    (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (known : readIovecRegularContext? k (f.context buf sp).toTransfer = some r) (separate : r.destinationFollowsSource = false)
    (direct : Writable code k (word c.args 6) (directLength c)) (buffer : Writable code k buf 1024)
    (nofile : ∀ v ∈ entries c buf, NoFilePages sp v.address v.length) (noKvm : NoKvm k)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ err, Syscalls.execute k 19 a answers cpu = .error (.input err)) ∨
    ∃ v out, Effect f buf sp v out ∧ Syscalls.execute k 19 a answers cpu = .ok ⟨.returns v,out,[]⟩ := by
  let body := Readv.execute (Readv.Arguments.decode a)
  rcases execute (growths:=some []) (cpu:=cpu) f h a fd iov two r known separate direct buffer nofile answers with
    ⟨err,kind,rejected⟩ | ⟨v,out,rest,effect,ran⟩
  · have refused := growingStacks_run_refused body ⟨k,answers,[],none,cpu⟩ err (by
      rcases kind with rfl|rfl <;> exact fun _ _ _ _ => nofun) rejected
    exact .inl ⟨err,runOutcome_release_error k answers (growingStacks body) _ refused⟩
  · have selected := h.selected
    have present : k.currentTask?.isSome = true := by
      cases ht : k.currentTask? with
      | none => simp [KernelData.currentSpace?,ht] at selected
      | some => rfl
    have ready : NoKvm out ∧ out.currentTask?.isSome = true := by
      rcases effect with ⟨_,rfl⟩|transfer_
      · exact ⟨noKvm,present⟩
      · have apart : ∀ vec ∈ (f.context buf sp).iovecs.buffers,
            CodeApart k [] sp vec.address vec.length := by intro vec _ sid space _ b hb; cases hb
        obtain ⟨cur,tasks,_,_⟩ := transfer_.memory selected nofile apart
        have lookup : out.task? = k.task? := by funext t; simp [KernelData.task?,tasks]
        exact ⟨transfer_.noKvm noKvm selected nofile,by simpa [KernelData.currentTask?,cur,lookup] using present⟩
    have grown := growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ _ _ ran
    apply runOutcome_release_every (body:=growingStacks body) (Effect f buf sp) effect
      (rest:=rest) (growths:=none) (cpu':=cpu) _ ready.1.allKvmReferenced ready.2
    exact grown

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
