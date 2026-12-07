import ProvableZdr.Llama2c.Musl.Stdio.WriteImport
import LinuxUserProofs.VM.Write
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- A live blocking tty description at the syscall's descriptor number. -/
structure TtyFd (k : KernelData) (fd : Nat) (id : TtyId) where
  table : FileTable
  selected : k.currentFileTable?=some table
  descriptor : DescriptorContext k table
  number : descriptor.descriptor=fd
  target : descriptor.openFile.target=.tty id
  tty : Tty
  found : k.tty? id=some tty
  slave : tty.isPtyMaster=false
  blocking : descriptor.openFile.hasFlag OpenFlags.O_NONBLOCK=false

structure Buffers (c : Call) (k : KernelData) (sp : AddressSpace) (bs : List UInt8) : Prop where
  selected : k.currentSpace?=some sp
  atVec : Musl.IovecsAt k (iovAddr c) (entries c)
  low : (iovAddr c).toNat+16*(entries c).length≤AddressSpace.userAddressLimit
  allocated : ∀ address bp offset, LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space k) address=some (bp,offset) → bp<k.backing.nextPage
  source : AddressSpace.isUserRange (bytes c).toNat (count c).toNat=true
  pending : pos c≠base c → AddressSpace.isUserRange (base c).toNat (buffered c).toNat=true
  readable : ∀ v∈entries c, Readable k (BitVec.ofNat 64 v.address) v.length
  contents : Contents k sp (entries c) bs
  small : byteCount c≤maxRwCount

theorem Buffers.access {c k sp bs} (h : Buffers c k sp bs) (n : Nat) :
    IovecsAccessOk k .read (entries c) n := by
  have addr (v : Iovec) (mem : v∈entries c) : v.address<2^64 := by
    unfold entries at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; exact (bytes c).isLt
    · rcases List.mem_cons.mp mem with rfl|last
      · exact (base c).isLt
      · obtain rfl := List.mem_singleton.mp last; exact (bytes c).isLt
  have all (vs : List Iovec) (sub : ∀ v∈vs,v∈entries c) (m : Nat) : IovecsAccessOk k .read vs m := by
    induction vs generalizing m with
    | nil => trivial
    | cons v vs ih =>
      have hv := sub v (by simp)
      have rd := h.readable v hv
      let a := BitVec.ofNat 64 v.address
      have eq : a.toNat=v.address := Nat.mod_eq_of_lt (addr v hv)
      change Readable k a v.length at rd
      have part := rd.sub (b:=a) (k:=min m v.length) (Nat.le_refl _) (Nat.add_le_add_left (Nat.min_le_right m v.length) a.toNat)
      have full := accessiblePrefix_of_accessible k a (min m v.length) .Memory_Read (.inl rfl) part.2 part.1 h.allocated
      have same : LinuxUserProofs.Memory.space k=sp := congrArg (fun s : Option AddressSpace => s.getD {}) h.selected
      change (LinuxUserProofs.Memory.space k).accessiblePrefix k.backing .read a.toNat (min m v.length)=_ at full
      rw [same,eq] at full
      exact ⟨AccessOk.of_full h.selected full,ih (fun b mem => sub b (by simp [mem])) _⟩
  exact all _ (fun _ mem => mem) n

/-- Every handler success or failure, prior to the VM's reply installation. -/
inductive Effect (k : KernelData) (id : TtyId) (bs : List UInt8) : BitVec 64 → KernelData → Prop where
  | badFd : Effect k id bs Errno.EBADF.result k
  | fault : Effect k id bs Errno.EFAULT.result k
  | noMemory (nonempty : bs≠[]) : Effect k id bs Errno.ENOMEM.result k
  | empty (zero : bs=[]) : Effect k id bs 0 k
  | output : Effect k id bs (BitVec.ofNat 64 bs.length) (emitted k id bs)

/-- The VFS dispatch for a live tty and a writable description. -/
theorem ttyRoute {k fdNumber id} (fd : TtyFd k fdNumber id) (sp : AddressSpace) (p : BitVec 64)
    (n : BitVec 32) (w : WriteAccess fd.descriptor) :
    FileOperations.writev fd.descriptor sp p n w =
      Outcome.returns <$> Writev.executeTty fd.descriptor id fd.target w sp p n := by
  unfold FileOperations.writev
  split <;> rename_i ht <;> try (rw [fd.target] at ht; contradiction)
  obtain rfl := OpenTarget.tty.inj (ht.symm.trans fd.target); rfl

/-- The syscall's descriptor lookup and write-permission check. -/
theorem vfs {k sp id growths cpu} (a : RawArguments) (fd : TtyFd k (a.arg1.setWidth 32).toNat id)
    (selected : k.currentSpace?=some sp) (answers : List Answer) :
    (Writev.execute (Writev.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩ =
    match fd.descriptor.openFile.writable? with
    | none => .ok (.returns Errno.EBADF.result,⟨k,answers,[],growths,cpu⟩)
    | some w => (Outcome.returns <$> Writev.executeTty fd.descriptor id fd.target ⟨w.down⟩ sp a.arg2 (a.arg3.setWidth 32)).run
        ⟨k,answers,[],growths,cpu⟩ := by
  let d := fd.descriptor
  have lookup := descriptorContext_run k fd.table d.descriptor d.entry d.openFile ⟨k,answers,[],growths,cpu⟩ d.descriptorPresent d.openFilePresent
  have num : d.descriptor=(a.arg1.setWidth 32).toNat := fd.number
  simp only [Writev.execute,Writev.Arguments.decode,getFileTable,getAddressSpace,
    StateT.run_bind,StateT.run_get,pure_bind,fd.selected,selected,StateT.run_pure,←num,lookup]
  change ((checkWriteVector "writev" d).run _ >>= _) = _
  cases h : fd.descriptor.openFile.writable? with
  | none =>
    have fail : checkWriteVector "writev" d=pure (.error Errno.EBADF.result) := by simp only [checkWriteVector,d,h]
    rw [fail]; rfl
  | some w =>
    have checked : checkWriteVector "writev" d=pure (.ok ⟨w.down⟩) := by simp only [checkWriteVector,d,h,transferSupport,fd.target]; rfl
    rw [checked]
    exact congrArg (fun body : SysM Outcome => body.run ⟨k,answers,[],growths,cpu⟩) (ttyRoute fd _ _ _ _)

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
