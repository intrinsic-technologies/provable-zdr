import ProvableZdr.Llama2c.ReadCheckpoint.SeekOutcome
import ProvableZdr.Llama2c.ReadCheckpoint.SeekSite
import ProvableZdr.Llama2c.Musl.Stdio.FtellPublic

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng


abbrev tellCall (v w : Regs) (m : KernelData) : Call := ⟨w,memStore m (slot v) (0x402077 : Ptr)⟩

/-- The slot reused for ftell contains its own return PC, while the FILE's
empty read window and the stack slots from fseek are still accessible. -/
theorem tellGeometry {c : Call} {o w} (en : Fflush.Entry c) (ret : c.Returnable) (abi : c.Returns o)
    (move : FileArgs o.values w) (rbx : word c.args 3=Fseek.fp c)
    (wr : Writable code o.store (slot o.values) 8) (rep : FileRep o.store (Fseek.fp c) .checkpoint)
    (last : field o.store (Fseek.fp c) 16 64=0) (view : Memory.space o.store=Memory.space c.mem) :
    let d := tellCall o.values w o.store
    Fflush.Entry d ∧ FileRep d.mem (Ftell.fp d) .checkpoint ∧ d.Returnable ∧ d.ret=0x402077 ∧
      field d.mem (Ftell.fp d) 16 64=0 := by
  let d := tellCall o.values w o.store
  have sp : slot o.values=c.rsp := by unfold slot; rw [abi.2.1]; bv_omega
  have rsp : d.rsp=c.rsp := move.2.1.trans sp
  have ptr : Ftell.fp d=Fseek.fp c := move.1.trans (abi.2.2.1.trans rbx)
  have fr := KeptBytes.store o.store (slot o.values) (0x402077 : Ptr)
  have view' : Memory.space d.mem=Memory.space c.mem := fr.space.trans view
  have slotOff : Apart o.store (slot o.values) 8 (Fseek.fp c) Musl.Stdio.fileBytes := by
    have old := en.apart 0
    rw [sp]; simpa [StackWords.slot] using Apart.of_space' view old
  have file := WriteRequest.fileAccessOfSpace en.file view
  have kept (off bits : Nat) (hi : off+bits/8≤Musl.Stdio.fileBytes) (lo : 0<bits/8) :
      field d.mem (Fseek.fp c) off bits=field o.store (Fseek.fp c) off bits :=
    fr.load (file.readAt off _ hi lo).1 (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr; exact (file.apartFrame slotOff off _ hi lo).symm)
  have f : FileRep d.mem (Ftell.fp d) .checkpoint := by
    rw [ptr]; apply rep.ofFieldsWithFlags fr.space
    · rw [kept 0 32 (by decide) (by decide)]; exact rep.flags
    · intro off bits lo; exact kept off bits lo.2.2 lo.2.1
  have addr (i : Fflush.Slot) : StackWords.slot d i=StackWords.slot c i := by unfold StackWords.slot; rw [rsp]
  have entry : Fflush.Entry d := by
    refine ⟨?_,f.nonnull,f.lock,⟨?_,?_,?_⟩,?_⟩
    · change FileAccess d.mem (Ftell.fp d); rw [ptr]; exact WriteRequest.fileAccessOfSpace en.file view'
    · intro i; rw [addr]; exact Musl.Stdio.Exit.readableOfSpace view' (en.room.read i)
    · intro i hi; rw [addr]; exact Musl.Stdio.Exit.writableOfSpace view' (en.room.write i hi)
    · intro i j ne; rw [addr,addr]; exact Apart.of_space' view' (en.room.apart i j ne)
    · intro i; rw [addr,show Fflush.fp d=Fseek.fp c from ptr]; exact Apart.of_space' view' (en.apart i)
  have pc : d.ret=0x402077 := by
    change memLoad (memStore o.store (slot o.values) _) d.rsp 64=_
    rw [show d.rsp=slot o.values from move.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  refine ⟨entry,f,⟨rsp ▸ Musl.Stdio.Exit.readableOfSpace view' ret.1,by rw [pc]; decide⟩,pc,?_⟩
  rw [ptr,kept 16 64 (by decide) (by decide)]; exact last

/-- A seek result retains its inode and exact EOF offset at the ftell call. -/
theorem SoughtStream.tellReady {s v m rs} (sought : SoughtStream s v m rs) :
    Writable code m (slot v) 8 ∧ ∀ args, FileArgs v args →
      let d := tellCall v args m
      ∃ desc : Seek.Description (Ftell.Public.prepared d), Ftell.Public.Ready ⟨d,_,desc⟩ ∧
        desc.file.file=s.inode ∧ desc.file.openFile.offset=(Spec.Llama2c.ckptBytes s.body).length ∧
        desc.size=(Spec.Llama2c.ckptBytes s.body).length ∧ d.ret=0x402077 ∧ field d.mem (Ftell.fp d) 16 64=0 := by
  obtain ⟨v₀,m₀,prior,w,args,_,desc,group,ok,test,move,ready,inode,len,_,pub⟩ := sought
  let a : Fseek.Activation := ⟨seekCall w args m₀,_,desc⟩
  let o : Fseek.Out := ⟨v,some ⟨64,0x40206f⟩,m⟩
  have post : Fseek.Public.Post a o _ := pub.1
  obtain ⟨rep,pos,last,view,timer⟩ := seekEndFile post ready
  obtain ⟨prev,_,_,_,it,_,fread⟩ := group
  have regs : HeaderRegs v₀ w := HeaderRegs.tests test (changed:=[]) (fun _ _ => rfl) (by decide)
  obtain ⟨sp,slotWr⟩ := it.returnSlot fread ok regs
  let old := seekCall w args m₀
  have push := (KeptBytes.store m₀ (0x417324 : Ptr) (memLoad m₀ (word w 4+28) 32)).trans
      (KeptBytes.store _ (slot w) (0x40206f : Ptr))
  have rsp : slot v=slot w := by
    change word o.values 4-8=slot w
    rw [post.1.2.1,show a.caller.rsp=slot w from move.2.2.2.1]; bv_omega
  have wr : Writable code m (slot v) 8 := by rw [rsp]; exact Musl.Stdio.Exit.writableOfSpace (view.trans push.space) slotWr
  refine ⟨wr,?_⟩
  intro next arg
  let d := tellCall v next m
  have rbx : word a.caller.args 3=Fseek.fp a.caller :=
    (congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm
  obtain ⟨shape,file,ret,pc,zero⟩ := tellGeometry ready.entry ready.ret post.1 arg rbx wr rep last view
  obtain ⟨e,id,off,size⟩ := seekEndDescription post ready
  have fr := ((KeptBytes.store m (slot v) (0x402077 : Ptr)).trans (Fflush.pushFrame d)).trans
    (Ftell.linkedFrame {d with mem:=Fflush.pushed d})
  obtain ⟨f,id',pos',sz'⟩ := seekDescriptionKept e fr
  have sys := (it.completed fread ok).1.sys.of_kept
    ((push.trans (Fflush.pushFrame old)).trans (Fseek.linkedFrame {old with mem:=Fflush.pushed old}))
  have live := (seekEndSys post sys).of_kept fr
  have nt : NoArmedTimer (Ftell.Public.prepared d) := by
    obtain ⟨_,eq⟩ := fr.eq; change NoArmedTimer (Ftell.linked _) ; rw [eq]; exact timer
  exact ⟨f,⟨shape,file,ret,rfl,live.ready.quiet,fun t _ => live.ready.noHandler t _,live.ready.kvm,nt⟩,
    id'.trans (id.trans inode),pos'.trans (off.trans len),sz'.trans (size.trans len),pc,zero⟩


end ProvableZdr.Llama2c.ReadCheckpoint
