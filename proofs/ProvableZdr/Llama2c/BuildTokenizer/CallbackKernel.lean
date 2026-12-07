import ProvableZdr.Llama2c.BuildTokenizer.CallbackSource
import ProvableZdr.Llama2c.BuildTokenizer.ReadSpace

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCallback
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadFileVector Musl.Stdio.ReadRequest

structure KernelResult {c k} (f : File c k) (buf : Ptr) (size : Nat) (pages : Pages) (raw : Ptr) (out : KernelData) : Prop where
  data : ReadFile.Data f buf size pages raw out
  vector : word c.args 2≠1 → VectorNull.Result f raw out
  scalarOnly : 0<raw.toInt → word c.args 2=1

/-- A scalar reply writes only the FILE buffer. A vector reply at the null
    destination either fails or reaches EOF, both of which keep the backing. -/
theorem KernelResult.spaceReturn {c k buf size pages raw out tid} {f : File c k}
    (r : KernelResult f buf size pages raw out) (cur : k.current = some tid)
    (right : Writable code k buf 1024) : Basic.Space.SpaceReturn image k out tid := by
  by_cases one : word c.args 2 = 1
  · have len : directLength c = 0 := by unfold directLength; rw [one]; rfl
    apply BuildTokenizer.data_spaceReturn r.data cur _ right
    intro x hx i hi j hj
    rw [len] at hj
    omega
  · cases r.vector one <;> exact ⟨rfl, rfl, rfl, fun _ _ hc => hc⟩

private theorem failure {c k buf size pages} (f : File c k) (e : ReadError) :
    KernelResult f buf size pages e.toErrno.result k :=
  ⟨.error e,fun _ => .error e,by cases e <;> intro h <;> contradiction⟩

private theorem vectorResult {c k buf size pages v out} (f : File c k)
    (known : k.fileSystem.contents.get? f.file.file=some (.known size pages))
    (result : VectorNull.Result f v out) : KernelResult f buf size pages v out := by
  cases result with
  | error e => exact failure f e
  | eof z ps data end_ =>
    obtain ⟨rfl,rfl⟩ := FileContents.known.inj (Option.some.inj (data.symm.trans known))
    refine ⟨?_,fun _ => .eof _ _ data end_,fun h => ?_⟩
    · exact ReadFile.Data.copied 0 k (Nat.zero_le _) (Nat.zero_le _) (fun _ => end_) (KeptBytes.refl ..)
        (by intro i hi; simp at hi) (by intro i hi; simp at hi)
    · contradiction

private theorem descriptorOfArg {c buf fd sp size pages k} {arg : Ptr}
    (e : Environment c buf fd sp size pages k) (h : arg = fd.signExtend 64) :
    (arg.setWidth 32).toNat=e.file.file.descriptor := by
  rw [h,e.descriptor]
  rw [BitVec.toNat_setWidth,BitVec.toNat_signExtend,BitVec.toNat_setWidth]
  have limit:=fd.isLt
  split <;> omega

theorem Environment.fd {c buf fd sp size pages k mode v} [Decidable mode]
    (e : Environment c buf fd sp size pages k) (req : Request c buf fd mode v) :
    ((callArguments v).arg1.setWidth 32).toNat=e.file.file.descriptor := descriptorOfArg e req.descriptor

/-- Both kernel calls classified over every answer, including transfers
    to the FILE buffer and failures before writing any destination byte. -/
theorem Environment.everyArgs {c buf fd sp size pages k} (e : Environment c buf fd sp size pages k)
    {nr : Ptr} {args : RawArguments} (number : nr = if word c.args 2=1 then 0 else 19)
    (fdArg : args.arg1 = fd.signExtend 64)
    (base : args.arg2 = if word c.args 2=1 then buf else ReadRequest.vector c)
    (length : args.arg3 = if word c.args 2=1 then 1024 else 2) (answers : List Answer) :
    (∃ err, Syscalls.execute k nr args answers profileCpu=.error (.input err)) ∨
    ∃ raw out, KernelResult e.file buf size pages raw out ∧
      Syscalls.execute k nr args answers profileCpu=.ok ⟨.returns raw,out,[]⟩ := by
  have descriptor := descriptorOfArg e fdArg
  rw [number]
  by_cases one : word c.args 2=1
  · rw [ite_eq_left one]
    rcases ReadFileScalar.everyReply e.file e.right e.contents e.scalar e.bufRange _ descriptor.symm
      (base.trans (ite_eq_left one)) (length.trans (ite_eq_left one)) e.noKvm answers with bad|⟨raw,out,eff,ran⟩
    · exact .inl bad
    · exact .inr ⟨raw,out,⟨ReadFile.Data.of_scalar _ (ReadFileScalar.exactBytes _ e.right e.contents eff) one,
        fun h => (h one).elim,fun _ => one⟩,ran⟩
  · rw [ite_eq_right one]
    obtain ⟨r,resolved,_,_⟩ := resolve e.file buf sp e.contents
    have two : args.arg3.setWidth 32=2 := by rw [length,ite_eq_right one]; rfl
    have v := e.vector one
    have nofile : ∀ x ∈ entries c buf, NoFilePages sp x.address x.length := by
      intro x hx
      simp only [ReadRequest.entries,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · change NoFilePages sp (word c.args 6).toNat (directLength c); rw [e.null]; exact e.nullPages one
      · exact e.right.nofile
    have allocated : IovecsWritableAllocated k (entries c buf) := by
      intro x hx
      simp only [ReadRequest.entries,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · change WritablePrefixAllocated k (word c.args 6).toNat (directLength c); rw [e.null]
        exact VectorNull.nullAllocated v.selected e.hole (e.nonempty one)
      · intro space selected m le _
        have sub := e.right.writable.sub (b:=buf) (k:=m) (Nat.le_refl _) (Nat.add_le_add_left le buf.toNat)
        have full := accessiblePrefix_of_accessible k buf m .Memory_Write (.inr rfl) sub.2.1 sub.1 v.allocated
        have same : Memory.space k = space := congrArg (fun s : Option AddressSpace => s.getD {}) selected
        change (Memory.space k).accessiblePrefix k.backing .write buf.toNat m = m at full
        exact same ▸ full
    rcases VectorNull.every e.file v _ descriptor (base.trans (ite_eq_right one)) two r resolved
      (e.independent _) e.null (e.nonempty one) e.hole e.protection e.right e.noKvm nofile allocated answers profileCpu with bad|⟨raw,out,eff,ran⟩
    · exact .inl bad
    · exact .inr ⟨raw,out,vectorResult _ e.contents eff,ran⟩

theorem Environment.every {c buf fd sp size pages k v} (e : Environment c buf fd sp size pages k)
    (req : Request c buf fd (word c.args 2=1) v) (answers : List Answer) :
    (∃ err, Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu=.error (.input err)) ∨
    ∃ raw out, KernelResult e.file buf size pages raw out ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu=.ok ⟨.returns raw,out,[]⟩ :=
  e.everyArgs req.nr req.descriptor req.base req.length answers

/-- A concrete accepted answer at each site witnesses progress of the
bounded syscall contract. The universal theorem also covers every data
transfer, EOF and the other modeled failures. -/
theorem Environment.witness {c buf fd sp size pages k v} (e : Environment c buf fd sp size pages k)
    (req : Request c buf fd (word c.args 2 = 1) v) :
    ∃ answers raw out, KernelResult e.file buf size pages raw out ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw,out,[]⟩ := by
  rw [req.nr]
  by_cases one : word c.args 2 = 1
  · rw [ite_eq_left one]
    have addr : (callArguments v).arg2 = buf := req.base.trans (ite_eq_left one)
    have num : (callArguments v).arg3 = 1024 := req.length.trans (ite_eq_left one)
    exact ⟨[.error Errno.EIO],_,k,failure _ .io,ReadFileScalar.failureReply e.file e.right e.contents
      e.scalar e.bufRange _ (e.fd req).symm addr num e.noKvm profileCpu⟩
  · rw [ite_eq_right one]
    obtain ⟨r,resolved,_,_⟩ := resolve e.file buf sp e.contents
    let a := callArguments v
    let body := Readv.execute (Readv.Arguments.decode a)
    let answers : List Answer := [.error Errno.EFAULT]
    have two : a.arg3.setWidth 32 = 2 := by unfold a; rw [req.length,ite_eq_right one]; rfl
    have ran : body.run ⟨k,answers,[],some [],profileCpu⟩ = .ok (.returns Errno.EFAULT.result,⟨k,[],[],some [],profileCpu⟩) := by
      rw [show body = Readv.execute (Readv.Arguments.decode a) by rfl,
        VectorNull.dispatch e.file (e.vector one) a (e.fd req) (req.base.trans (ite_eq_right one)) two r resolved
          (e.independent _) e.null e.hole e.protection e.right]; rfl
    have present : k.currentTask?.isSome = true := by
      cases ht : k.currentTask? with
      | none => have selected := e.right.selected; simp [KernelData.currentSpace?,ht] at selected
      | some => rfl
    have done_ := growingStacks_run_ok body ⟨k,answers,[],none,profileCpu⟩ _ _ ran
    refine ⟨answers,_,k,failure _ .copyFault,runOutcome_release_returns k k answers (growingStacks body) _
      done_ e.noKvm.allKvmReferenced present⟩

end ProvableZdr.Llama2c.BuildTokenizer.NullCallback
