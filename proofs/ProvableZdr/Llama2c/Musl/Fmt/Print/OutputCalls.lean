import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralWriter
import ProvableZdr.Llama2c.Img.Evals326
import ProvableZdr.Llama2c.Img.Evals328

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

inductive OutputSite where | prefix_ | data_
def OutputSite.pc : OutputSite → BitVec 64 | .prefix_ => 0x40bac8 | .data_ => 0x40bbde
def OutputSite.next : OutputSite → Nat | .prefix_ => 539 | .data_ => 553
abbrev OutputSite.frame (i : OutputSite) : Frame KernelData :=
  .call "printf_core" i.next (some ⟨64,i.pc⟩)

abbrev prefixLink (m : KernelData) (B : BitVec 64) (n l : Nat) :=
  memStore (memStore (memStore (memStore m (B+56#64) (u32 n)) (B+96#64) 0#32)
    (B+128#64) (u64 l)) (B-8#64) OutputSite.prefix_.pc
abbrev payloadLink (m : KernelData) (B : BitVec 64) (n : Nat) :=
  memStore (memStore m (B+136#64) (u32 n)) (B-8#64) OutputSite.data_.pc

/-- The real __fwritex child sees the specified slice, count and stream.
The outer cursor, current conversion length and payload pointer are kept
by the SysV callee-saved registers. -/
structure OutputChild (v : Regs) (m : KernelData) (B src f : BitVec 64) (len : Nat) (d : Call) : Prop where
  source : word d.args 7=src
  count : word d.args 6=u64 len
  file : word d.args 2=f
  rsp : d.rsp=B-8#64
  memory : d.mem=m
  rbx : d.args[3]=v[3]
  rbp : d.args[5]=v[5]
  r12 : d.args[12]=v[12]
  r13 : d.args[13]=v[13]
  r14 : d.args[14]=v[14]
  r15 : d.args[15]=v[15]
  df : d.args[22]=v[22]
  ctrl : savedControls d.args=savedControls v

private theorem prefixPC : place_printf_core.pc Fn.printf_core.code 2053=OutputSite.prefix_.pc := by decide +kernel
private theorem dataPC : place_printf_core.pc Fn.printf_core.code 2106=OutputSite.data_.pc := by decide +kernel

theorem prefixCall {v m B n l f p pre} (fr : Region m B 336)
    (sp : v[4].get 64=B) (bp : v[5].get 64=B+320#64) (cnt : v[8].get 64=u64 n)
    (payload : v[10].get 64=u64 l) (width : v[11].get 64=0#64) (len : v[9].get 64=u64 pre)
    (fits : pre≤intMax) (src : memLoad m (B+64#64) 64=p) (file : memLoad m (B+144#64) 64=f)
    (wr : Writable code m (B-8#64) 8) (s : List (Frame KernelData)) :
    ∃ d, OutputChild v (prefixLink m B n l) B p f pre d ∧ d.ret=OutputSite.prefix_.pc ∧
      (coreAt 538 Fn.printf_core.b538 v m s).blockStep image =
        .ofOption (Thread.enterFn image "__fwritex" d.args d.mem (OutputSite.prefix_.frame::s)) := by
  have push := (((KeptBytes.store m (B+56#64) (u32 n)).trans (KeptBytes.store _ (B+96#64) 0#32)).trans
    (KeptBytes.store _ (B+128#64) (u64 l))).writable wr
  refine ⟨⟨?_,prefixLink m B n l⟩,?child,?ret,?edge⟩
  case edge =>
    rw [Thread.blockStep_enter lookupCore,Fn.printf_core.b538_eval]
    scan_simp [bp,sp,fr.rdL,fr.wrL,src,file,cnt,width,payload,len,narrowCount,extendCount fits,
      prefixPC,push,prefixLink]
    rfl
  case child => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  case ret => exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push

theorem payloadCall {v m B n l f p} (fr : Region m B 336)
    (sp : v[4].get 64=B) (bp : v[5].get 64=B+320#64) (cnt : v[8].get 64=u64 n)
    (src : v[14].get 64=p) (len : v[10].get 64=u64 l) (file : memLoad m (B+144#64) 64=f)
    (wr : Writable code m (B-8#64) 8) (s : List (Frame KernelData)) :
    ∃ d, OutputChild v (payloadLink m B n) B p f l d ∧ d.ret=OutputSite.data_.pc ∧
      (coreAt 552 Fn.printf_core.b552 v m s).blockStep image =
        .ofOption (Thread.enterFn image "__fwritex" d.args d.mem (OutputSite.data_.frame::s)) := by
  have push := (KeptBytes.store m (B+136#64) (u32 n)).writable wr
  refine ⟨⟨?_,payloadLink m B n⟩,?child,?ret,?edge⟩
  case edge =>
    rw [Thread.blockStep_enter lookupCore,Fn.printf_core.b552_eval]
    scan_simp [bp,sp,cnt,src,len,file,fr.rdL,fr.wrL,narrowCount,dataPC,push,payloadLink]
    rfl
  case child => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  case ret => exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push

end ProvableZdr.Llama2c.Musl.Fmt.Print
