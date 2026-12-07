import ProvableZdr.Llama2c.Musl.Stdio.ReadFileData

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Img ReadFileVector ReadRequest

/-- Kernel inputs for the regular-file callback, shared by the two syscall
sites. File contents are specified by their actual inode and page table. -/
structure Environment (c : Call) (buf : Ptr) (fd : BitVec 32) (sp : AddressSpace) (size : Nat) (pages : Pages) (k : KernelData) where
  file : File c k
  descriptor : file.file.descriptor = fd.toNat
  contents : k.fileSystem.contents.get? file.file.file = some (.known size pages)
  left : Destination k sp (word c.args 6) (directLength c)
  right : Destination k sp buf 1024
  separate : Apart k (word c.args 6) (directLength c) buf 1024
  codeApart : ∀ v ∈ entries c buf, CodeApart k code sp v.address v.length
  bufRange : AddressSpace.isUserRange buf.toNat 1024 = true
  small : requested c ≤ maxRwCount
  vector : word c.args 2 ≠ 1 → VectorRoom c buf k sp
  independent : ∀ r : ReadIovecRegularContext k (file.context buf sp).toTransfer, r.destinationFollowsSource = false
  scalar : (ReadFileScalar.regular (buf:=buf) (sp:=sp) file contents).destinationFollowsSource = false
  noKvm : NoKvm k

theorem Environment.nofile {c buf fd sp size pages k} (e : Environment c buf fd sp size pages k) :
    ∀ v ∈ entries c buf, NoFilePages sp v.address v.length := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact e.left.nofile
  · obtain rfl := List.mem_singleton.mp hv; exact e.right.nofile

theorem Environment.fd {c buf fd sp size pages k mode v} [Decidable mode]
    (e : Environment c buf fd sp size pages k) (req : Request c buf fd mode v) :
    ((callArguments v).arg1.setWidth 32).toNat = e.file.file.descriptor := by
  rw [req.descriptor,e.descriptor]
  rw [BitVec.toNat_setWidth,BitVec.toNat_signExtend,BitVec.toNat_setWidth]
  have limit := fd.isLt
  split <;> omega

structure Outcome {c k} (f : File c k) (buf : Ptr) (size : Nat) (pages : Pages) (raw : Ptr) (out : KernelData) : Prop where
  data : Data f buf size pages raw out
  memory : out.current=k.current ∧ out.tasks=k.tasks ∧ out.spaces=k.spaces ∧ CodeKept k out code
  processes : out.processes=k.processes

theorem Outcome.error {c k buf size pages} (f : File c k) (e : ReadError) :
    Outcome f buf size pages e.toErrno.result k :=
  ⟨.error e,⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl⟩

theorem Environment.every {c buf fd sp size pages k v} (e : Environment c buf fd sp size pages k)
    (req : Request c buf fd (word c.args 2 = 1) v) (answers : List Answer) :
    (∃ err, Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .error (.input err)) ∨
    ∃ raw out, Outcome e.file buf size pages raw out ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw,out,[]⟩ := by
  rw [req.nr]
  by_cases one : word c.args 2 = 1
  · rw [ite_eq_left one]
    rcases ReadFileScalar.everyReply e.file e.right e.contents e.scalar e.bufRange _ (e.fd req).symm
      (req.base.trans (ite_eq_left one)) (req.length.trans (ite_eq_left one)) e.noKvm answers with fail|⟨raw,out,eff,ran⟩
    · exact .inl fail
    · obtain ⟨mem,proc⟩ := ReadFileScalar.memory e.file e.right (e.codeApart _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) eff
      exact .inr ⟨raw,out,⟨Data.of_scalar _ (ReadFileScalar.exactBytes _ e.right e.contents eff) one,mem,proc⟩,ran⟩
  · rw [ite_eq_right one]
    obtain ⟨r,known,_,_⟩ := resolve e.file buf sp e.contents
    have two : (callArguments v).arg3.setWidth 32 = 2 := by rw [req.length,ite_eq_right one]; rfl
    rcases ReadFileVector.everyReply e.file (e.vector one) _ (e.fd req) (req.base.trans (ite_eq_right one)) two r known
      (e.independent _) e.left.writable e.right.writable e.nofile e.noKvm answers profileCpu with fail|⟨raw,out,eff,ran⟩
    · exact .inl fail
    · obtain ⟨cur,tasks,spaces,code_,proc⟩ := ReadFileVector.memory _ eff e.right.selected e.nofile e.codeApart
      exact .inr ⟨raw,out,⟨Data.of_vector _ (ReadFileVector.exactBytes _ e.contents eff) e.left e.right e.separate,
        ⟨cur,tasks,spaces,code_⟩,proc⟩,ran⟩

/-- A concrete accepted answer at each site witnesses progress of the
bounded syscall contract. The universal theorem also covers every data
transfer, EOF and the other modeled failures. -/
theorem Environment.witness {c buf fd sp size pages k v} (e : Environment c buf fd sp size pages k)
    (req : Request c buf fd (word c.args 2 = 1) v) :
    ∃ answers raw out, Outcome e.file buf size pages raw out ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw,out,[]⟩ := by
  rw [req.nr]
  by_cases one : word c.args 2 = 1
  · rw [ite_eq_left one]
    have addr : (callArguments v).arg2 = buf := req.base.trans (ite_eq_left one)
    have num : (callArguments v).arg3 = 1024 := req.length.trans (ite_eq_left one)
    exact ⟨[.error Errno.EIO],_,k,Outcome.error _ .io,ReadFileScalar.failureReply e.file e.right e.contents
      e.scalar e.bufRange _ (e.fd req).symm addr num e.noKvm profileCpu⟩
  · rw [ite_eq_right one]
    obtain ⟨r,resolved,_,_⟩ := resolve e.file buf sp e.contents
    let a := callArguments v
    let body := Readv.execute (Readv.Arguments.decode a)
    let answers : List Answer := [.error Errno.EFAULT]
    have two : a.arg3.setWidth 32 = 2 := by unfold a; rw [req.length,ite_eq_right one]; rfl
    have ran : body.run ⟨k,answers,[],some [],profileCpu⟩ = .ok (.returns Errno.EFAULT.result,⟨k,[],[],some [],profileCpu⟩) := by
      rw [show body = Readv.execute (Readv.Arguments.decode a) by rfl,
        vfs e.file a e.right.selected (e.fd req), StateT.run_map,
        dispatch e.file (e.vector one) a (req.base.trans (ite_eq_right one)) two r resolved
          (e.independent _) e.left.writable e.right.writable]; rfl
    have present : k.currentTask?.isSome = true := by
      cases ht : k.currentTask? with
      | none => have selected := e.right.selected; simp [KernelData.currentSpace?,ht] at selected
      | some => rfl
    have done_ := growingStacks_run_ok body ⟨k,answers,[],none,profileCpu⟩ _ _ ran
    refine ⟨answers,_,k,Outcome.error _ .copyFault,runOutcome_release_returns k k answers (growingStacks body) _ done_ e.noKvm.allKvmReferenced present⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
