import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfCall

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev stringFile (B : BitVec 64) := B+848#64
abbrev stringCookie (B : BitVec 64) := B+832#64
abbrev stringStartMem (d : Call) := memStore d.mem (word d.args 7) 0#8

structure SnInitRegs (d : Call) (B : BitVec 64) (v : Regs) : Prop where
  sp : word v 4=B+816#64
  remaining : word v 6=2147483646
  dest : word v 8=word d.args 7
  fmt : word v 9=word d.args 2
  va : word v 2=word d.args 1
  saved : CalleeSavedKept d.args v
  df : v[22]=d.args[22]

structure SnZeroRegs (d : Call) (B : BitVec 64) (i : Nat) (v : Regs) extends SnInitRegs d B v where
  ptr : word v 7=stringFile B+BitVec.ofNat 64 (8*i)
  count : word v 1=BitVec.ofNat 64 (29-i)
  zero : word v 0=0

/-- A positive vsnprintf capacity selects the actual destination, writes
its initial NUL, and enters the FILE zeroing loop with 29 qwords. -/
theorem vsnprintfStart (d : Call) {B} (sp : d.rsp=B+1096#64) (cap : word d.args 6=2147483647)
    (dst : Writable code d.mem (word d.args 7) 1) (s : List (Frame KernelData)) :
    ∃ v, StepsLe image (16+(4+8)) (vsnprintfAt 0 Fn.vsnprintf.b0 d.args d.mem s)
      (vsnprintfAt 3 Fn.vsnprintf.b3 v (stringStartMem d) s) ∧ SnZeroRegs d B 0 v := by
  have rsp : d.args[4].get 64=B+1096#64 := sp
  have n : d.args[6].get 64=2147483647#64 := cap
  refine ⟨?_,?path,?regs⟩
  case path =>
    refine (StepsLe.blockAt lookupVsnprintf (u:=vsnprintfAt 1 Fn.vsnprintf.b1 ?_ d.mem s) ?a
      (by decide : max 1 (Fn.vsnprintf.counts 0).length≤16)).trans
      ((StepsLe.blockAt lookupVsnprintf (u:=vsnprintfAt 2 Fn.vsnprintf.b2 ?_ d.mem s) ?b
        (by decide : max 1 (Fn.vsnprintf.counts 1).length≤4)).trans
        (StepsLe.blockAt lookupVsnprintf ?c (by decide : max 1 (Fn.vsnprintf.counts 2).length≤8)))
    case a =>
      rw [Thread.blockStep_enter lookupVsnprintf,Fn.vsnprintf.b0_eval]
      scan_simp [rsp,n,Thread.enter_of_func lookupVsnprintf,Fn.vsnprintf.ir]; rfl
    case b =>
      rw [Thread.blockStep_enter lookupVsnprintf,Fn.vsnprintf.b1_eval]
      scan_simp [n,Thread.enter_of_func lookupVsnprintf,Fn.vsnprintf.ir]; rfl
    case c =>
      rw [Thread.blockStep_enter lookupVsnprintf,Fn.vsnprintf.b2_eval]
      unfold word at dst
      scan_simp [dst,Thread.enter_of_func lookupVsnprintf,Fn.vsnprintf.ir,stringStartMem,word]; rfl
  case regs => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,by simp [stringFile,word],rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
