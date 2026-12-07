import ProvableZdr.Llama2c.Musl.Fmt.Print.Pop
import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralWriter
import ProvableZdr.Llama2c.Img.Evals270

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev popPC := 0x409939#64
abbrev popLink (m : KernelData) (B : BitVec 64) :=
  memStore (memStore m (B+112#64) 0#64) (B-8#64) popPC

/-- The va_list and table facts at the real pop_arg entry, after the call
has spilled the parser state and pushed its link. -/
structure PopInput (m : KernelData) (B ap : BitVec 64) (k : ArgKind) (i : Fin 6) (base : BitVec 64) : Prop where
  tableRead : Readable m k.entry 4
  tableVal : memLoad m k.entry 32=k.displacement
  arg : ∃ a : RegisterArg m ap k, a.index=i ∧ a.saveArea=base
  update : Writable code m ap 4
  union : Writable code m (B+192#64) 8
  slotAway : Apart m (base+u64 (8*i.val)) k.width ap 4
  unionAway : Apart m (B+192#64) 8 ap 24
  linkUnion : Apart m (B-8#64) 8 (B+192#64) 8
  linkList : Apart m (B-8#64) 8 ap 4
  linkRead : Readable m (B-8#64) 8

abbrev poppedMem (m : KernelData) (B ap : BitVec 64) (k : ArgKind) (i : Fin 6) (base : BitVec 64) :=
  memStore (memStore m ap (u32 (8*(i.val+1)))) (B+192#64) (k.load m (base+u64 (8*i.val)))

structure Popped (v w : Regs) (B : BitVec 64) : Prop where
  sp : word w 4=B
  bp : word w 5=word v 5
  cursor : word w 3=word v 3
  r12 : word w 12=word v 12
  flags : word w 13=word v 13
  count : w[8]=v[8]
  bare : w[10]=v[10]
  width : w[11]=v[11]
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

private theorem link : place_printf_core.pc Fn.printf_core.code 358=popPC := by decide +kernel

theorem corePop {v m B ap} (k : ArgKind) (i : Fin 6) (base : BitVec 64)
    (fr : Region m B 336) (sp : v[4].get 64=B) (bp : v[5].get 64=B+320#64)
    (tag : v[6].get 64=u64 k.code) (ax : v[0].get 64=0)
    (va : memLoad m (B+120#64) 64=ap) (wr : Writable code m (B-8#64) 8)
    (input : PopInput (popLink m B) B ap k i base) :
    Walk 43 (block 107 Fn.printf_core.b107 v m) 108 Fn.printf_core.b108
      (fun w m' => Popped v w B ∧ m'=poppedMem (popLink m B) B ap k i base) := by
  let mem := popLink m B
  have push := (KeptBytes.store m (B+112#64) 0#64).writable wr
  have transfer : ∃ a : Regs, (block 107 Fn.printf_core.b107 v m).blockStep image =
      .ofOption (Thread.enterFn image "pop_arg" a mem [.call "printf_core" 108 (some ⟨64,popPC⟩)]) ∧
      word a 4=B-8#64 ∧ word a 2=ap ∧ word a 7=B+192#64 ∧ a[6]=v[6] ∧ a[5]=v[5] ∧ a[3]=v[3] ∧
      a[12]=v[12] ∧ a[13]=v[13] ∧ a[8]=v[8] ∧ a[10]=v[10] ∧ a[11]=v[11] ∧
      a[22]=v[22] ∧ savedControls a=savedControls v := by
    refine ⟨?_,?edge,?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b107_eval]
      scan_simp [sp,bp,ax,va,fr.rdL,fr.wrL,push,link,mem,popLink]
      rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,call,stack,ap',dst,rtag,rbp,rbx,r12,r13,r8,r10,r11,df,ctrl⟩ := transfer
  let d : PopCall := ⟨⟨a,mem⟩,k,i,base⟩
  have dstack : d.rsp=B-8#64 := stack
  have ret : d.ret=popPC := by
    change memLoad mem d.rsp 64 = _
    rw [dstack]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
  have ready : popDFSpec.pre d a mem := by
    have ctag : (word a 6).setWidth 32=BitVec.ofNat 32 k.code := by
      unfold word; rw [rtag,tag,narrowCount]
    refine ⟨⟨rfl,rfl⟩,⟨dstack ▸ input.linkRead,?_⟩,ctag,input.tableRead,input.tableVal,?_,?_,?_,?_,?_,?_,?_⟩
    · change d.ret.toNat < _; rw [ret]; decide
    · rw [ap']; exact input.arg
    · rw [ap']; exact input.update
    · rw [dst]; exact input.union
    · rw [ap']; exact input.slotAway
    · rw [dst,ap']; exact input.unionAway
    · change Apart mem d.rsp 8 (word a 7) 8; rw [dstack,dst]; exact input.linkUnion
    · change Apart mem d.rsp 8 (word a 2) 4; rw [dstack,ap']; exact input.linkList
  obtain ⟨o,⟨⟨abi,store⟩,dir,live⟩,path⟩ := StepsLe.call popDFWithin (c:=d) lookupCore call ready
  have tagOk := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) ret)
  have accept : Frame.accepts (some (⟨64,popPC⟩ : Value)) o.tag=true := by rw [tagOk]; decide
  have resume := path (block 108 Fn.printf_core.b108 o.values o.store) accept (by
    rw [Thread.enter_of_func lookupCore]; rfl)
  obtain ⟨_,rsp,bx,bp',l',flags,_,_,ctl⟩ := abi
  refine ⟨_,_,resume.mono (by change max 1 (Fn.printf_core.counts 107).length + (26+1) ≤ 43; decide),⟨?_,bp'.trans (congrArg (Value.get 64) rbp),
    bx.trans (congrArg (Value.get 64) rbx),l'.trans (congrArg (Value.get 64) r12),
    flags.trans (congrArg (Value.get 64) r13),live.r8.trans r8,live.r10.trans r10,live.r11.trans r11,
    dir.trans df,ctl.trans ctrl⟩,?_⟩
  · rw [rsp,dstack]; bv_omega
  · change o.store = memStore (memStore mem ap _) _ _
    change o.store = memStore (memStore mem (word a 2) _) (word a 7) _ at store
    rwa [ap',dst] at store

end ProvableZdr.Llama2c.Musl.Fmt.Print
