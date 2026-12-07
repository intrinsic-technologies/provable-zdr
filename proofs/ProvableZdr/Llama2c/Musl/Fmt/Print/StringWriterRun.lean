import ProvableZdr.Llama2c.Musl.Fmt.Print.StringWriteOver
import ProvableZdr.Llama2c.Musl.Fmt.Print.PureEmit

/-! # The counted string-FILE writer contract -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

/-- Every formatter call of __fwritex on vsnprintf's string FILE. -/
def snWriterSpec (B D : BitVec 64) (L : Nat) : CallsSpec true where
  Ctx := Call
  size c := (Fwritex.count c).toNat
  pre c v m := c.Holds v m ∧ ∃ k q, SnWriteAt B D L k q c
  post c o log := SnWritePost B D L c o ∧ log=[]

/-- Either branch runs in at most `10*n+470` steps for an `n`-byte span. -/
theorem snWriterRun (B D : BitVec 64) (L limit : Nat) :
    ∀ (c : Call) (d : Call), (snWriterSpec B D L).size c≤limit → (snWriterSpec B D L).pre c d.args d.mem →
      ∃ o, ExecWithin image (10*limit+470) (WriteAction.direct.entry d.args d.mem []) o ∧ (snWriterSpec B D L).post c o [] := by
  intro c d size ⟨⟨args,mem⟩,k,q,h⟩
  change (Fwritex.count c).toNat≤limit at size
  have entry : WriteAction.direct.entry d.args d.mem []=Fwritex.block 0 Fn.__fwritex.b0 c.args c.mem [] := by
    rw [args,mem]; rfl
  have enters (t : Thread KernelData) (e : Thread.enterFn image "__fwritex" c.args c.mem []=some t) :
      t=Fwritex.block 0 Fn.__fwritex.b0 c.args c.mem [] := by
    rw [Thread.enterFn_of_func Fwritex.lookup,Thread.enter_of_func Fwritex.lookup] at e
    exact (Option.some.inj e).symm
  have small := h.file.small
  have state {m : KernelData} (done : SnWriteDone B D L k q c m) : ∀ k' q', SnWriteAt B D L k' q' c → SnWriteDone B D L k' q' c m := by
    intro k' q' h'
    obtain ⟨rfl,rfl⟩ := h.file.unique h'.file
    exact done
  rw [entry]
  by_cases fits : q+(Fwritex.count c).toNat≤80
  · obtain ⟨t,o,start,run,post⟩ := stringFittingWithin c c.args c.mem ⟨⟨rfl,rfl⟩,h.fittingRoom fits⟩
    have eq := enters t start; subst eq
    obtain ⟨done,flags,flags8,kept⟩ := h.fitDone fits post
    refine ⟨o,run.mono (by dsimp only; omega),⟨post.abi,writerDirection (by rfl) run,post.count,kept,flags,flags8,state done⟩,rfl⟩
  · have over : (field (Fwritex.setup c) (Fwritex.fp c) 32 64-Fwritex.writePos c (Fwritex.setup c)).toNat<(Fwritex.count c).toNat := by
      have r := mt (fun le => le) fits
      unfold Fwritex.writePos
      rw [h.fp,h.setupField 32 64 (by decide) (by decide),h.setupField 40 64 (by decide) (by decide),h.file.wend,h.file.wpos]
      rw [show snBuffer B+80#64-(snBuffer B+u64 q)=u64 (80-q) by unfold u64; bv_omega]
      unfold u64; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
    have allowed : Towrite.denied (memLoad c.mem (Fwritex.fp c) 32)=false := by rw [h.fp]; exact h.file.flags
    have target : field (Fwritex.setup c) (Fwritex.fp c) 72 64=snWritePC := by
      rw [h.fp,h.setupField 72 64 (by decide) (by decide)]; exact h.file.write
    obtain ⟨t,o,start,run,abi,count,df,inner,child,result⟩ :=
      stringDirectWithin h.entry h.ret allowed over target (fun inner child => h.snInput child)
    have eq := enters t start; subst eq
    obtain ⟨done,flags,flags8,kept⟩ := h.overDone child result
    refine ⟨o,run.mono ?_,⟨abi,df,count,kept,flags,flags8,state done⟩,rfl⟩
    unfold Memcpy.bound; omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
