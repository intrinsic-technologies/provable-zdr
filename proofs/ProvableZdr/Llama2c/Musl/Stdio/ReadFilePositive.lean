import ProvableZdr.Llama2c.Musl.Stdio.ReadFileFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest StackWords

def Positive (c : Call) (scalar : Bool) (buf : Ptr) (v : Regs) (m : KernelData)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  let stage := ReadReply.spilled scalar v m
  let ending := word v 0 - (word c.args 2-1) + buf
  if (word v 0).toNat ≤ directLength c then word o.values 0 = word v 0 ∧ o.store = stage
  else word o.values 0 = word c.args 2 ∧ o.store = ReadReply.filled c stage buf ending ∧
    memLoad o.store (word c.args 7+8) 64 = buf+1 ∧ memLoad o.store (word c.args 7+16) 64 = ending ∧
    memLoad o.store (ReadReply.lastByte c) 8 = memLoad m buf 8

/-- A short transfer wholly within the direct iovec returns exactly its
length. Once the kernel reaches the FILE buffer the callback returns the
requested count and retains all lookahead after the first buffered byte. -/
theorem positive {c buf fd m scalar v} (pre : Input c buf fd) (l : Layout c buf) (ret : c.Returnable)
    (a : Across c buf m) (pos : 0 < (word v 0).toInt) (reg : ReadReply.Saved c v)
    (count : word v 5=word c.args 2) (dest : word v 12=word c.args 6) :
    ∃ o, ExecWithin image 46 (ReadReply.fromKernel scalar v m) o ∧ c.Returns o ∧ Positive c scalar buf v m o := by
  let stage := ReadReply.spilled scalar v m
  have spill : KeptBytes m stage [(word v 4-8,8)] := KeptBytes.store _ _ _
  have link := spillSlot reg.sp
  have first := lengthSlot reg.sp
  have view := spill.space.trans a.space
  have kept {p n} (low : p.toNat+n/8 ≤ Memory.userLimit) (apart : Apart c.mem p (n/8) (slot c (8 : EpilogueSlot)) 8) :
      memLoad stage p n = memLoad m p n := by
    apply spill.load low
    intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [link]; exact Apart.of_space' a.space apart
  have orig := a.room l pre ret
  have safe : ReadReply.FrameReady c stage := by
    apply orig.kept spill
    intro i hi r hr
    obtain ⟨j,eq,small⟩ := returnSlotIndex (c:=c) hi
    obtain rfl := List.mem_singleton.mp hr
    rw [eq,link]
    exact Apart.of_space' a.space (l.room.apart j 8 (by intro h; subst j; contradiction))
  have len : memLoad stage (word v 4+8) 64 = word c.args 2-1 := by
    rw [first,kept (l.room.read 6).1 (l.room.apart 6 8 (by decide)),a.load _ _ (l.room.read 6).1 (l.slots 6)]
    exact (iovecs pre).2.1
  have fileField (off : Nat) (bound : off+8≤232) : memLoad stage (word c.args 7+BitVec.ofNat 64 off) 64 =
      Stdio.field c.mem (word c.args 7) off 64 :=
    (kept (pre.file.readAt off 8 bound (by decide)).1 (pre.file.apartFrame (l.stackFile 8) off 8 bound (by decide)).symm).trans
      (a.field l pre off 64 bound (by decide))
  have bf := l.file (buf,1024) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have bufFile : Apart c.mem buf 1 (word c.args 7) 232 := by
    intro i hi j hj cell x y
    exact bf i (by omega) j hj cell x y
  have bufSlot : Apart c.mem buf 1 (slot c (8 : EpilogueSlot)) 8 := by
    intro i hi j hj cell x y
    exact (l.slots 8 (buf,1024) (List.mem_cons_of_mem _ (List.mem_singleton_self _))).symm i (by omega) j hj cell x y
  have buffer : ReadReply.BufferReady c v stage buf := by
    refine ⟨WriteRequest.fileAccessOfSpace pre.file view,(fileField 88 (by decide)).trans pre.buffer,
      (fileField 96 (by decide)).trans pre.size,spill.readable (a.read l.source),spill.writable (a.write l.destination),
      Apart.of_space' view bufFile,Apart.of_space' view l.lastFile,?_,?_,count,dest⟩
    · intro i hi; obtain ⟨j,eq,_⟩ := returnSlotIndex (c:=c) hi; rw [eq]; exact Apart.of_space' view (l.stackFile j)
    · intro i hi; obtain ⟨j,eq,_⟩ := returnSlotIndex (c:=c) hi; rw [eq]; exact Apart.of_space' view (l.stackLast j)
  obtain ⟨o,path,abi,result⟩ := ReadReply.positive_reply c scalar v m buf pos reg (link ▸ a.read (l.room.read 8))
    (link ▸ a.write (l.room.write 8 (by decide))) safe (first ▸ spill.readable (a.read (l.room.read 6))) (fun _ => buffer)
  refine ⟨o,path,abi,?_⟩
  change (if _ then _ else _) at result
  rw [len] at result
  unfold Positive
  by_cases fits : (word v 0).toNat ≤ directLength c
  · rw [ite_eq_left fits]; rwa [ite_eq_left fits] at result
  · rw [ite_eq_right fits]
    rw [ite_eq_right fits] at result
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2.trans (kept l.source.1 bufSlot)⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
