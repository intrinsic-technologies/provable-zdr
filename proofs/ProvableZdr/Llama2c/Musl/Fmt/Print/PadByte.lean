import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step
import ProvableZdr.Llama2c.Musl.Stdio.FileClear

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore

abbrev padByteMem (c : Call) :=
  memStore (memStore c.mem (word c.args 7) 48#8) (word c.args 7) 48#8

def padByteSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ (word v 6).setWidth 8=48#8 ∧ word v 2=1 ∧
    Writable code m (word v 7) 1 ∧ Apart m c.rsp 8 (word v 7) 1
  post c o := c.Returns o ∧ o.store=padByteMem c ∧ o.values[22]=c.args[22]

/-- The padding helper calls memset with the single ASCII zero. Its
one-byte case stores twice at the same destination. -/
theorem padByteWithin : SatisfiesWithin image "memset" padByteSpec (fun _ => 16) := by
  intro c v m input
  obtain ⟨⟨rfl,rfl⟩,ret,byte,len,wr,apart⟩ := input
  change (c.args[6].get 64).setWidth 8=48#8 at byte
  change c.args[2].get 64=1#64 at len
  let p := word c.args 7
  change Writable code c.mem (c.args[7].get 64) 1 at wr
  have push := KeptBytes.store c.mem p 48#8
  have wr' := push.writable wr
  have both := push.trans (KeptBytes.store _ p 48#8)
  have rd := both.readable ret.1
  have saved : memLoad (padByteMem c) c.rsp 64=c.ret :=
    both.load ret.1.1 (by intro w hw; simp [p] at hw; subst w; exact apart)
  dsimp only [padByteMem,Call.rsp,word,p] at wr' rd saved
  have edge : Thread.enterFn image "memset" c.args c.mem [] =
      some (FileClear.block 0 Fn.memset.b0 c.args c.mem) := by rw [Thread.enterFn_of_func FileClear.lookup]; rfl
  suffices h : Runs 16 _ (padByteSpec.post c) by
    obtain ⟨o,h,done_⟩ := h; exact ⟨_,o,edge,h,done_⟩
  apply Scan.Runs.mono
  apply Scan.Runs.stepK FileClear.lookup 5
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter FileClear.lookup,Fn.memset.b0_eval]
    scan_simp [byte,len,word,Thread.enter_of_func FileClear.lookup,Fn.memset.ir]
    rfl
  apply Scan.Runs.stepK FileClear.lookup 2
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter FileClear.lookup,Fn.memset.b1_eval]
    scan_simp [len,word,Thread.enter_of_func FileClear.lookup,Fn.memset.ir]
    rfl
  apply Scan.Runs.stepK FileClear.lookup 4
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter FileClear.lookup,Fn.memset.b2_eval]
    scan_simp [byte,len,word,wr,wr',p,Thread.enter_of_func FileClear.lookup,Fn.memset.ir]
    rfl
  apply Scan.Runs.doneK FileClear.lookup 3
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter FileClear.lookup,Fn.memset.b8_eval]
    scan_simp [rd,saved,ret.2,p,padByteMem,Call.rsp,word]
    rfl
  case q => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
