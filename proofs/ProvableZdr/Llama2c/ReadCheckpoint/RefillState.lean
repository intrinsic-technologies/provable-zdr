import ProvableZdr.Llama2c.ReadCheckpoint.CallbackEntry
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackSource
import ProvableZdr.Llama2c.ReadCheckpoint.RefillKernel

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- Memory and descriptor observations at the loop guard. An admitted
prefix can have fetched more bytes into the FILE than it delivered. -/
structure RefillState (c : Call) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) (m : KernelData) (allowExpiry : Bool := false) : Prop extends RefillKernel m inode pages (Spec.Llama2c.ckptBytes body) initial where
  view : Memory.space m=Memory.space c.mem
  file : FileRep m (Fread.fp c) .checkpoint
  timer : if allowExpiry then True else NoArmedTimer m
  fresh : UnmappedFile (Memory.space m) inode
  position : ∃ pos, pos≤(Spec.Llama2c.ckptBytes body).length ∧ AtOffset m inode pos
  tls : Tls m (word c.args 53) c.rsp 2208 above
  tpFile : NumDisjoint (word c.args 53,8) (Fread.fp c,allocationBytes)
  tpErrno : NumDisjoint (word c.args 53,8) (Musl.errnoSlot m (word c.args 53),4)
  errnoFile : NumDisjoint (Musl.errnoSlot m (word c.args 53),4) (Fread.fp c,allocationBytes)
  errnoEntry : Musl.errnoSlot m (word c.args 53)=Musl.errnoSlotOf c.args c.mem
  currentEntry : m.current=c.mem.current

theorem currentOfKept {k m ws} (frame : KeptBytes k m ws) : m.current=k.current := by
  obtain ⟨_,rfl⟩ := frame.eq; rfl

theorem RefillState.move {c above initial inode pages body m k} {allowExpiry : Bool} (here : RefillState c above initial inode pages body m allowExpiry)
    (new : RefillKernel k inode pages (Spec.Llama2c.ckptBytes body) initial)
    (view : Memory.space k=Memory.space m) (file : FileRep k (Fread.fp c) .checkpoint)
    (timer : if allowExpiry then True else NoArmedTimer k)
    (position : ∃ pos, pos≤(Spec.Llama2c.ckptBytes body).length ∧ AtOffset k inode pos)
    (cur : k.current=m.current)
    (errno : Musl.errnoSlot k (word c.args 53)=Musl.errnoSlot m (word c.args 53)) :
    RefillState c above initial inode pages body k allowExpiry := by
  have tls := here.tls
  refine ⟨new,view.trans here.view,file,timer,view ▸ here.fresh,position,?_,here.tpFile,errno ▸ here.tpErrno,errno ▸ here.errnoFile,errno.trans here.errnoEntry,cur.trans here.currentEntry⟩
  refine ⟨⟨tls.fsRead.1,Accessible.of_space' view tls.fsRead.2⟩,tls.fsOut,errno ▸ ?_,errno ▸ tls.errnoOut⟩
  exact ⟨tls.errnoWrite.1,Accessible.of_space' view tls.errnoWrite.2.1,fun x hx => Apart.of_space' view (tls.errnoWrite.2.2 x hx)⟩

theorem RefillState.kept {c above initial inode pages body m k ws} {allowExpiry : Bool} (here : RefillState c above initial inode pages body m allowExpiry)
    (fr : KeptBytes m k ws) (file : FileRep k (Fread.fp c) .checkpoint)
    (each : ∀ r∈ws, Writable code m r.1 r.2 ∧ Apart m (word c.args 53) 8 r.1 r.2) :
    RefillState c above initial inode pages body k allowExpiry := by
  apply here.move (here.toRefillKernel.kept fr (fun r hr => (each r hr).1)) fr.space file
  · obtain ⟨_,rfl⟩ := fr.eq; cases allowExpiry <;> exact here.timer
  · obtain ⟨pos,lim,off⟩ := here.position; exact ⟨pos,lim,off.kept fr⟩
  · exact currentOfKept fr
  · unfold Musl.errnoSlot; rw [fr.load here.tls.fsRead.1 (fun r hr => (each r hr).2)]

/-- Only the toread pushes and the regular FILE change during orientation.
The indirect call adds one more return word at the same stack slot. -/
private theorem callbackWrites {c m o n v d} (run : Fread.ModeResult c m o) (ch : Fread.DataChild c n v o.store d) :
    KeptBytes m d.mem (Fread.modeWrites c ++ [(Fread.childSlot c,8)]) :=
  run.frame.trans (ch.memory ▸ KeptBytes.store o.store (Fread.childSlot c) Fread.dataPC)

theorem callbackFS {c n v m d} (loop : Fread.Loop c v n) (child : Fread.DataChild c n v m d) :
    word d.args 53=word c.args 53 := congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans loop.ctrl)

theorem RefillState.modeAccess {c above initial inode pages body m} {allowExpiry : Bool} (here : RefillState c above initial inode pages body m allowExpiry)
    (h : HeaderRoom c above) (r : Range) (member : r∈Fread.modeWrites c++[(Fread.childSlot c,8)]) :
    Writable code m r.1 r.2 ∧ Apart m (word c.args 53) 8 r.1 r.2 := by
  have mode := h.modeRoom here.view
  have win := h.window.of_space here.view
  have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; rw [BitVec.sub_sub]; rfl
  simp only [Fread.modeWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact ⟨mode.linkWrite,win.outApart here.tls.fsOut (x:=_) ⟨80,by decide,by dsimp; omega,rfl⟩⟩
  · refine ⟨mode.saveWrite,win.outApart here.tls.fsOut (x:=_) ⟨88,by decide,by dsimp; omega,link⟩⟩
  · refine ⟨here.file.writable,win.injective.apart here.tls.fsRead.1 here.file.readable.1 ?_⟩
    have gap := here.tpFile
    change (word c.args 53).toNat+8≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+1264≤(word c.args 53).toNat at gap
    change (word c.args 53).toNat+8≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+232≤(word c.args 53).toNat
    omega
  · exact ⟨mode.linkWrite,win.outApart here.tls.fsOut (x:=_) ⟨80,by decide,by dsimp; omega,rfl⟩⟩

theorem RefillState.afterMode {c above initial inode pages body m o} {allowExpiry : Bool} (here : RefillState c above initial inode pages body m allowExpiry)
    (h : HeaderRoom c above) (oriented : Fread.ModeResult c m o) :
    RefillState c above initial inode pages body o.store allowExpiry :=
  here.kept oriented.frame (oriented.stream (h.modeRoom here.view) here.file).1
    (fun r member => here.modeAccess h r (List.mem_append_left _ member))

theorem RefillState.oriented {c above initial inode pages body m n o v d} {allowExpiry : Bool} (here : RefillState c above initial inode pages body m allowExpiry)
    (h : HeaderRoom c above) (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    RefillState c above initial inode pages body d.mem allowExpiry := by
  exact here.kept (callbackWrites oriented child) (h.callbackFile here.view here.file oriented child) (here.modeAccess h)

theorem RefillState.room {c above initial inode pages body m n} (here : RefillState c above initial inode pages body m)
    (h : HeaderRoom c above) (lt : n.toNat<(Fread.size c).toNat) (size : (Fread.size c).toNat≤28)
    (inodeFile : Spec.Llama2c.FileIs initial inode (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) : Fread.RefillRoom c n m := by
  have mode := h.modeRoom here.view
  refine ⟨mode,⟨.checkpoint,.inl rfl,here.file⟩,h.modeFrame here.view,?_⟩
  intro o oriented _ v loop d child
  have live := here.oriented h oriented child
  have fsEq := callbackFS loop child
  have tls : Tls d.mem (word d.args 53) c.rsp 2208 above := fsEq ▸ live.tls
  obtain ⟨sp,cur,_⟩ := live.sys.space
  obtain ⟨pos,bound,offset⟩ := live.position
  have selected : Memory.space d.mem=sp := by simp [Memory.space,cur]
  have source := h.callbackSource child live.view lt size live.sys cur live.single (selected ▸ live.fresh) offset
    live.tree inodeFile live.image length bound buffer stack
  obtain ⟨src,_,_⟩ := source
  have entry := h.callbackEntry here.view here.file oriented child lt
  let a : ReadFile.Activation := ⟨d,checkpointBuf c,3,sp,_,pages,src⟩
  refine ⟨a,rfl,⟨entry.1,(h.callbackLayout child live.view lt).layout,h.callbackScratch child live.view lt tls
    (fsEq ▸ live.tpFile) (fsEq ▸ live.errnoFile),entry.2.1,live.sys.ready.quiet,live.timer,fun t _ => live.sys.ready.noHandler t _⟩,
    h.callbackFrame child live.view lt (callbackPreparedTls child (h.window.of_space live.view) tls).1.errnoOut⟩

/-! ## Any regular file

The tokenizer reads its file through the same loop. The guard facts for an
arbitrary regular file kind and byte image; the checkpoint state converts. -/

structure RegularRefillState (c : Call) (above : Nat) (kind : Musl.Stdio.FileKind) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (bytes : List UInt8) (m : KernelData) : Prop extends RefillKernel m inode pages bytes initial where
  view : Memory.space m=Memory.space c.mem
  file : FileRep m (Fread.fp c) kind
  timer : NoArmedTimer m
  fresh : UnmappedFile (Memory.space m) inode
  position : ∃ pos, pos≤bytes.length ∧ FileOffset m kind.fd inode pos
  tls : Tls m (word c.args 53) c.rsp 2208 above
  tpFile : NumDisjoint (word c.args 53,8) (Fread.fp c,allocationBytes)
  tpErrno : NumDisjoint (word c.args 53,8) (Musl.errnoSlot m (word c.args 53),4)
  errnoFile : NumDisjoint (Musl.errnoSlot m (word c.args 53),4) (Fread.fp c,allocationBytes)
  errnoEntry : Musl.errnoSlot m (word c.args 53)=Musl.errnoSlotOf c.args c.mem
  currentEntry : m.current=c.mem.current

theorem RefillState.general {c above initial inode pages body m} (h : RefillState c above initial inode pages body m) :
    RegularRefillState c above .checkpoint initial inode pages (Spec.Llama2c.ckptBytes body) m :=
  ⟨h.toRefillKernel,h.view,h.file,h.timer,h.fresh,h.position,h.tls,h.tpFile,h.tpErrno,h.errnoFile,
    h.errnoEntry,h.currentEntry⟩

theorem RefillState.ofRegular {c above initial inode pages body m}
    (h : RegularRefillState c above .checkpoint initial inode pages (Spec.Llama2c.ckptBytes body) m) :
    RefillState c above initial inode pages body m :=
  ⟨h.toRefillKernel,h.view,h.file,h.timer,h.fresh,h.position,h.tls,h.tpFile,h.tpErrno,h.errnoFile,
    h.errnoEntry,h.currentEntry⟩

theorem RegularRefillState.move {c above kind initial inode pages bytes m k}
    (here : RegularRefillState c above kind initial inode pages bytes m)
    (new : RefillKernel k inode pages bytes initial)
    (view : Memory.space k=Memory.space m) (file : FileRep k (Fread.fp c) kind)
    (timer : NoArmedTimer k)
    (position : ∃ pos, pos≤bytes.length ∧ FileOffset k kind.fd inode pos)
    (cur : k.current=m.current)
    (errno : Musl.errnoSlot k (word c.args 53)=Musl.errnoSlot m (word c.args 53)) :
    RegularRefillState c above kind initial inode pages bytes k := by
  have tls := here.tls
  refine ⟨new,view.trans here.view,file,timer,view ▸ here.fresh,position,?_,here.tpFile,errno ▸ here.tpErrno,
    errno ▸ here.errnoFile,errno.trans here.errnoEntry,cur.trans here.currentEntry⟩
  refine ⟨⟨tls.fsRead.1,Accessible.of_space' view tls.fsRead.2⟩,tls.fsOut,errno ▸ ?_,errno ▸ tls.errnoOut⟩
  exact ⟨tls.errnoWrite.1,Accessible.of_space' view tls.errnoWrite.2.1,fun x hx => Apart.of_space' view (tls.errnoWrite.2.2 x hx)⟩

theorem RegularRefillState.kept {c above kind initial inode pages bytes m k ws}
    (here : RegularRefillState c above kind initial inode pages bytes m)
    (fr : KeptBytes m k ws) (file : FileRep k (Fread.fp c) kind)
    (each : ∀ r∈ws, Writable code m r.1 r.2 ∧ Apart m (word c.args 53) 8 r.1 r.2) :
    RegularRefillState c above kind initial inode pages bytes k := by
  apply here.move (here.toRefillKernel.kept fr (fun r hr => (each r hr).1)) fr.space file
  · obtain ⟨_,rfl⟩ := fr.eq; exact here.timer
  · obtain ⟨pos,lim,off⟩ := here.position; exact ⟨pos,lim,off.kept fr⟩
  · exact currentOfKept fr
  · unfold Musl.errnoSlot; rw [fr.load here.tls.fsRead.1 (fun r hr => (each r hr).2)]

theorem RegularRefillState.orientedFileAndErrno {c above kind initial inode pages bytes m n o v d} (here : RegularRefillState c above kind initial inode pages bytes m)
    (h : FreadFileRoom c above kind) (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    RegularRefillState c above kind initial inode pages bytes d.mem ∧
    Musl.errnoSlot d.mem (word c.args 53)=Musl.errnoSlot m (word c.args 53) := by
  have mode := h.modeRoom here.view
  have win := h.window.of_space here.view
  have each (r : Range) (member : r∈Fread.modeWrites c++[(Fread.childSlot c,8)]) :
      Writable code m r.1 r.2 ∧ Apart m (word c.args 53) 8 r.1 r.2 := by
    have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; rw [BitVec.sub_sub]; rfl
    simp only [Fread.modeWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · exact ⟨mode.linkWrite,win.outApart here.tls.fsOut (x:=_) ⟨80,by decide,by dsimp; omega,rfl⟩⟩
    · refine ⟨mode.saveWrite,win.outApart here.tls.fsOut (x:=_) ⟨88,by decide,by dsimp; omega,link⟩⟩
    · refine ⟨here.file.writable,win.injective.apart here.tls.fsRead.1 here.file.readable.1 ?_⟩
      have gap := here.tpFile
      change (word c.args 53).toNat+8≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+1264≤(word c.args 53).toNat at gap
      change (word c.args 53).toNat+8≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+232≤(word c.args 53).toNat
      omega
    · exact ⟨mode.linkWrite,win.outApart here.tls.fsOut (x:=_) ⟨80,by decide,by dsimp; omega,rfl⟩⟩
  have fr := callbackWrites oriented child
  refine ⟨here.kept fr (h.callbackFile here.view here.file oriented child) each,?_⟩
  unfold Musl.errnoSlot; rw [fr.load here.tls.fsRead.1 (fun r hr => (each r hr).2)]

theorem RegularRefillState.orientedFile {c above kind initial inode pages bytes m n o v d} (here : RegularRefillState c above kind initial inode pages bytes m)
    (h : FreadFileRoom c above kind) (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    RegularRefillState c above kind initial inode pages bytes d.mem :=
  (here.orientedFileAndErrno h oriented child).1

theorem RegularRefillState.oriented {c above kind initial inode pages bytes m n o v d} (here : RegularRefillState c above kind initial inode pages bytes m)
    (h : RegularFileRoom c above kind) (oriented : Fread.ModeResult c m o) (child : Fread.DataChild c n v o.store d) :
    RegularRefillState c above kind initial inode pages bytes d.mem :=
  here.orientedFile h.toFreadFileRoom oriented child

theorem RegularRefillState.room {c above kind initial inode pages bytes m n}
    (here : RegularRefillState c above kind initial inode pages bytes m)
    (h : RegularFileRoom c above kind) (lt : n.toNat<(Fread.size c).toNat) (size : (Fread.size c).toNat≤28)
    (inodeFile : Spec.Llama2c.FileIs initial inode bytes)
    (cap : bytes.length+1051≤LinuxUser.Syscalls.Files.maxFileOffset)
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (dstLimit : (Fread.dst c).toNat+(Fread.size c).toNat≤AddressSpace.userAddressLimit)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) : Fread.RefillRoom c n m := by
  have mode := h.modeRoom here.view
  refine ⟨mode,⟨kind,h.regular,here.file⟩,h.modeFrame here.view,?_⟩
  intro o oriented _ v loop d child
  have live := here.oriented h oriented child
  have fsEq := callbackFS loop child
  have tls : Tls d.mem (word d.args 53) c.rsp 2208 above := fsEq ▸ live.tls
  obtain ⟨sp,cur,_⟩ := live.sys.space
  obtain ⟨pos,bound,offset⟩ := live.position
  have selected : Memory.space d.mem=sp := by simp [Memory.space,cur]
  have source := h.callbackSource child live.view lt size live.sys cur live.single (selected ▸ live.fresh) offset
    live.tree inodeFile live.image cap bound buffer dstLimit stack
  obtain ⟨src,_,_⟩ := source
  have entry := h.callbackEntry here.view here.file oriented child lt
  let a : ReadFile.Activation := ⟨d,regularBuf c,BitVec.ofNat 32 kind.fd,sp,_,pages,src⟩
  refine ⟨a,rfl,⟨entry.1,(h.callbackLayout child live.view lt).layout,h.callbackScratch child live.view lt tls (fsEq ▸ tpDest)
    (fsEq ▸ live.tpFile) (fsEq ▸ live.errnoFile),entry.2.1,live.sys.ready.quiet,live.timer,fun t _ => live.sys.ready.noHandler t _⟩,
    h.callbackFrame child live.view lt (callbackPreparedTls child (h.window.of_space live.view) tls).1.errnoOut⟩

end ProvableZdr.Llama2c.ReadCheckpoint
