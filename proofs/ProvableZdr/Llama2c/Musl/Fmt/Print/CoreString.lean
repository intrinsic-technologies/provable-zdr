import ProvableZdr.Llama2c.Musl.Fmt.Print.ScanDirection
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringStart

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

abbrev stringPC := 0x409e08#64
abbrev stringLink (m : KernelData) (B : BitVec 64) (n : Nat) :=
  memStore (memStore (memStore m (B+112#64) (u32 n)) (B+136#64) 0#32) (B-8#64) stringPC

/-- The strnlen frame and the exact bounded C string at the reached call. -/
structure StringInput (m : KernelData) (B p : BitVec 64) (bs : List UInt8) : Prop where
  str : Piece m p bs
  fits : bs.length < intMax
  frame : ∀ c : Call, c.mem=m → c.rsp=B-8#64 → StackWords.Room 5 c
  apart : ∀ j : Strnlen.Slot, j ≠ 0 → Apart m p (bs.length+1) (B-8#64-u64 (8*j.val)) 8

private theorem link : place_printf_core.pc Fn.printf_core.code 624=stringPC := by decide +kernel

structure StringScanned (v w : Regs) (B p : BitVec 64) (bs : List UInt8) : Prop where
  value : word w 0=u64 bs.length
  sp : word w 4=B
  bp : word w 5=word v 5
  cursor : word w 3=word v 3
  r12 : word w 12=word v 12
  flags : word w 13=word v 13
  source : word w 14=p
  df : w[22]=v[22]
  ctrl : savedControls w=savedControls v

theorem coreString {v m B p n} (bs : List UInt8) (fr : Region m B 336)
    (sp : v[4].get 64=B) (bp : v[5].get 64=B+320#64) (src : v[14].get 64=p)
    (count : v[8].get 64=u64 n) (width : v[11].get 64=0#64) (wr : Writable code m (B-8#64) 8)
    (input : StringInput (stringLink m B n) B p bs) :
    Walk (16+(9*bs.length+71+1)) (block 170 Fn.printf_core.b170 v m) 171 Fn.printf_core.b171
      (fun w m' => StringScanned v w B p bs ∧ ∃ d : Call, d.mem=stringLink m B n ∧
        d.rsp=B-8#64 ∧ word d.args 7=p ∧ word d.args 6=0x7fffffff#64 ∧
        word d.args 5=word v 5 ∧ word d.args 3=word v 3 ∧
        ∃ extra, m'=StackWords.save d (Strnlen.finalSpills ⟨d,bs.length⟩ extra) d.mem) := by
  let mem := stringLink m B n
  have push := ((KeptBytes.store m (B+112#64) (u32 n)).trans (KeptBytes.store _ (B+136#64) 0#32)).writable wr
  have transfer : ∃ a : Regs, (block 170 Fn.printf_core.b170 v m).blockStep image =
      .ofOption (Thread.enterFn image "strnlen" a mem [.call "printf_core" 171 (some ⟨64,stringPC⟩)]) ∧
      word a 4=B-8#64 ∧ word a 6=0x7fffffff#64 ∧ word a 7=p ∧ a[5]=v[5] ∧ a[3]=v[3] ∧
      a[12]=v[12] ∧ a[13]=v[13] ∧ a[14]=v[14] ∧ a[22]=v[22] ∧ savedControls a=savedControls v := by
    refine ⟨?_,?edge,?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookupCore,Fn.printf_core.b170_eval]
      scan_simp [bp,sp,src,count,width,fr.wrL,narrowCount,push,link,mem,stringLink]
      rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,edge,stack,limit,ptr,rbp,rbx,r12,r13,r14,df,ctrl⟩ := transfer
  let d : StringScanCall := ⟨⟨a,mem⟩,bs⟩
  have dstack : d.rsp=B-8#64 := stack
  have room := input.frame d.toCall rfl dstack
  have pc : d.ret=stringPC := by
    change memLoad mem d.rsp 64 = _; rw [dstack]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
  have ready : stringScanDFSpec.pre d a mem := by
    refine ⟨⟨rfl,rfl⟩,⟨(by simpa [StackWords.slot] using room.read 0),?_⟩,room,limit,input.fits,ptr ▸ input.str,?_⟩
    · change d.ret.toNat < _; rw [pc]; decide
    · intro j hj
      rw [ptr,StackWords.slot,dstack]
      exact input.apart j hj
  obtain ⟨o,⟨⟨abi,ax,stores⟩,dir⟩,path⟩ := StepsLe.call stringScanDFWithin (c:=d) lookupCore edge ready
  have tagOk := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some (⟨64,stringPC⟩ : Value)) o.tag=true := by rw [tagOk]; decide
  have resume := path (block 171 Fn.printf_core.b171 o.values o.store) accept (by
    rw [Thread.enter_of_func lookupCore]; rfl)
  obtain ⟨_,rsp,bx,bp',l,flags,s,_,ctl⟩ := abi
  have cost : max 1 (Fn.printf_core.counts 170).length + (9*bs.length+71+1) ≤ 16+(9*bs.length+71+1) :=
    Nat.add_le_add_right (by decide : max 1 (Fn.printf_core.counts 170).length ≤ 16) _
  refine ⟨_,_,resume.mono cost,
    ⟨ax,?_,bp'.trans (congrArg (Value.get 64) rbp),bx.trans (congrArg (Value.get 64) rbx),
      l.trans (congrArg (Value.get 64) r12),flags.trans (congrArg (Value.get 64) r13),
      s.trans ((congrArg (Value.get 64) r14).trans src),dir.trans df,ctl.trans ctrl⟩,
    d.toCall,rfl,dstack,ptr,limit,congrArg (Value.get 64) rbp,congrArg (Value.get 64) rbx,stores⟩
  rw [rsp,dstack]; bv_omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
