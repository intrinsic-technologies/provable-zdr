import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOpened
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTimerItem
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillLaunch
import ProvableZdr.Llama2c.ReadCheckpoint.ConfigRoom

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- Reader resources at the outer fopen return. The first fread reuses the
    same stack slot and reads from offset zero in the selected model inode. -/
structure MagicFrame (E : HeapEnv) (o : Fdopen.Out) (above : Nat) (initial : KernelState)
    (id : FileId) (pages : ReadFileVector.Pages) (body : List UInt8) : Prop where
  window : Window o.store (slot o.values) 2208 above
  layout : StdioLayout E (word o.values 53) (slot o.values) 2208 above
  locals : Writable code o.store (slot o.values) 96
  top : 96 ≤ above
  stack : (slot o.values).toNat + above ≤ AddressSpace.userAddressLimit
  tls : Tls o.store (word o.values 53) (slot o.values) 2208 above
  errno : Musl.errnoSlot o.store (word o.values 53) = 0x4180ac
  single : OnlyCurrentSpace o.store
  tree : o.store.fileSystem = initial.external.fileSystem
  image : FileImage o.store id pages (Spec.Llama2c.ckptBytes body)
  fresh : UnmappedFile (Memory.space o.store) id
  offset : AtOffset o.store id 0

set_option maxRecDepth 8192 in
/-- Construct the magic-word timer item using the initialized FILE and the
    native 1,264-byte allocation at the physical fopen return. -/
theorem MagicFrame.firstItem {E o above initial id pages body tok tid old w args}
    (f : MagicFrame E o above initial id pages body) (files : Spec.Llama2c.Files initial tid body id tok)
    (length : body.length = Spec.Llama2c.bodyLen)
    (opened : Fdopen.Opened o.store (word o.values 0) old .checkpoint)
    (alloc : OpenAllocation E o.store (word o.values 0)) (df : o.values[22].get 1 = 0)
    (test : RegistersKeptBut [19] o.values w) (move : Fread1Args w args) :
    let d := firstCall w args o.store
    LocalWord 20 d ∧ TimerItem d above initial id pages body 0 := by
  let d := firstCall w args o.store
  let p := word o.values 0
  let sp := slot o.values
  let tp := word o.values 53
  have same : slot w = sp := congrArg (fun v => v - 8) (congrArg (Value.get 64) (test.get 4 (by decide) (by decide)))
  have rsp : d.rsp = sp := move.2.2.2.2.2.1.trans same
  have ptr : Fread.fp d = p := move.2.2.2.1.trans (congrArg (Value.get 64) (test.get 0 (by decide) (by decide)))
  have fs : word args 53 = tp := congrArg (Value.get 64) ((move.2.2.2.2.2.2.get 53 (by decide) (by decide)).trans (test.get 53 (by decide) (by decide)))
  have size : Fread.size d = 4 := move.2.1
  have dst : Fread.dst d = sp + 28 := by change word args 7 = _; rw [move.1,←same]; unfold slot; bv_omega
  have loc : LocalWord 20 d := ⟨size,by change Fread.dst d = d.rsp + 28; rw [dst,rsp]⟩
  have fr : KeptBytes o.store d.mem [(slot w,8)] := KeptBytes.store ..
  have ins : InWindow sp 2208 above (slot w,8) := ⟨0,by decide,by have := f.top; omega,by simpa using same⟩
  have wr : Writable code o.store (slot w) 8 := same ▸ f.locals.sub (b:=slot o.values) (Nat.le_refl _) (by omega)
  have away := alloc.apart (windowRange sp 2208 above) f.layout.stackForeign
  have fieldAt (off bits : Nat) (fit : off+bits/8 ≤ Musl.Stdio.fileBytes) :
      field d.mem p off bits = field o.store p off bits := by
    change off+bits/8 ≤ 232 at fit
    have addr := toNat_add_ofNat alloc.read.1 (i:=off) (by change off<1264; omega)
    change (p+BitVec.ofNat 64 off).toNat = p.toNat + off at addr
    have lim := alloc.read.1
    change p.toNat+1264 ≤ Memory.userLimit at lim
    apply fr.load_disj f.window.injective (by rw [addr]; omega)
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    apply And.intro wr.1
    apply NumDisjoint.within _ (HeapHere.within f.window ins) away
    change p.toNat ≤ _ ∧ _ + bits/8 ≤ p.toNat + 1264
    rw [addr]; omega
  have rep := opened.rep.ofFields fr.space fieldAt
  have address : (Fread.dst d).toNat = sp.toNat+28 := dst ▸ toNat_add_ofNat f.locals.1 (by decide : 28 < 96)
  have locals : Writable code o.store sp 96 := f.locals
  have room : HeaderRoom d above := by
    refine ⟨rsp ▸ f.window.of_space fr.space,by have := f.top; omega,ptr ▸ rep,
      ptr ▸ fr.readable alloc.read,ptr ▸ rsp ▸ away,?_,?_,?_⟩
    · rw [address,rsp]; omega
    · rw [address,rsp,size]; have := f.top; change _+4 ≤ _; omega
    · rw [size]; change Writable code d.mem _ 4
      exact fr.writable (locals.sub (by rw [address]; omega) (by rw [address]; omega))
  have zero : (Fread.last d - Fread.first d).toNat = 0 := by
    change (field d.mem (Fread.fp d) 16 64 - field d.mem (Fread.fp d) 8 64).toNat = 0
    rw [ptr,fieldAt 16 64 (by decide),fieldAt 8 64 (by decide),opened.rpos,opened.rend]; rfl
  have offset := f.offset.kept fr
  have cursor : BufferCursor d.mem (Fread.fp d) id (Spec.Llama2c.ckptBytes body) 0 := by
    constructor
    · change 0+(Fread.last d-Fread.first d).toNat ≤ _; rw [zero]; exact Nat.zero_le _
    · change AtOffset d.mem id (0+(Fread.last d-Fread.first d).toNat); rw [zero]; exact offset
    · intro i hi; change i<(Fread.last d-Fread.first d).toNat at hi; omega
  have inside : ∀ r ∈ [(slot w,8)], InWindow sp 2208 above r := fun _ hr => List.mem_singleton.mp hr ▸ ins
  have tls := f.tls.kept f.window fr inside
  have errno : Musl.errnoSlot d.mem tp = 0x4180ac := by
    unfold Musl.errnoSlot; rw [fr.load f.tls.fsRead.1 (fun r hr => f.window.outApart f.tls.fsOut (inside r hr))]; exact f.errno
  have gap {p' : Ptr} {n : Nat} (r : FileHeap.Foreign E p' n) : NumDisjoint (p',n) (Fread.fp d,allocationBytes) :=
    ptr ▸ (alloc.apart _ r).symm
  have sys : RefillKernel o.store id pages (Spec.Llama2c.ckptBytes body) initial := ⟨alloc.sys,f.single,f.tree,f.image⟩
  have tpEq : tp = 0x418078 := f.layout.tpEq
  have start : RefillState d above initial id pages body d.mem true := by
    refine ⟨sys.kept fr (fun _ hr => List.mem_singleton.mp hr ▸ wr),rfl,room.rep,trivial,fr.space ▸ f.fresh,
      ⟨0,Nat.zero_le _,offset⟩,rsp ▸ fs ▸ tls,?_,?_,?_,rfl,rfl⟩
    · change NumDisjoint (word args 53,8) _; rw [fs,tpEq]; exact gap ⟨_,f.layout.dataSeg,by decide,by decide⟩
    · change NumDisjoint (word args 53,8) (Musl.errnoSlot d.mem (word args 53),4)
      rw [fs,errno,tpEq]; unfold NumDisjoint; decide
    · change NumDisjoint (Musl.errnoSlot d.mem (word args 53),4) _; rw [fs,errno]; exact gap ⟨_,f.layout.dataSeg,by decide,by decide⟩
  have pc : d.ret = 0x401faf := by
    change memLoad (memStore o.store (slot w) _) d.rsp 64 = _
    rw [show d.rsp=slot w from move.2.2.2.2.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have reg := (checkpointRefillLaunch files).1
  refine ⟨loc,room,start,cursor,ptr ▸ fr.writable (f.layout.codeEq ▸ alloc.write),rsp ▸ fr.writable f.locals,
    f.top,move.2.2.2.2.1.trans move.2.2.2.1.symm,move.2.2.1,?_,⟨?_,pc ▸ (by decide)⟩,
    size ▸ (by decide),size ▸ (by decide),?_,reg,length,rsp ▸ ?_,gap f.layout.data,ptr ▸ alloc.belowTask,rsp ▸ f.stack⟩
  · change args[22].get 1=0; rw [move.df,test.get 22 (by decide) (by decide)]; exact df
  · change Readable d.mem d.rsp 8
    rw [rsp]; exact fr.readable (by simpa [sp] using f.window.readAt (k:=0) (n:=8) (by decide) (by have := f.top; omega))
  · rw [size]; simp only [Spec.Llama2c.ckptBytes,List.length_append]
    exact Nat.le_trans (by decide +kernel : 4≤Spec.Llama2c.header.length) (Nat.le_add_right ..)
  · exact Nat.le_trans (by decide : dataBase+dataLen≤0x419000) f.layout.stackBase

end ProvableZdr.Llama2c.ReadCheckpoint
