import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev LineOut := CFG.Output Value KernelData Reg.count
abbrev LineLog := List (KernelState × Decision)

inductive LineResult (c : Call) (mid o : LineOut) : Prop where
  | failed (zero : word mid.values 0=0) (out : word o.values 0=0) (memory : o.store=mid.store)
  | sent (amount : word mid.values 0=lineLength c)
      (suffix : CopyPost c mid.store (afterLine c) (writePos c mid.store) (left c) o)

def LinePost (c : Call) (first : Bool) (o : LineOut) (rs : LineLog) : Prop :=
  c.Returns o ∧ NoArmedTimer o.store ∧
    ∃ (v : Regs) (a : WriterCase.Activation first) (mid : LineOut), Registers c v ∧ word v 3=lineLength c ∧
      LineChild c (lineLength c) v (setup c) (WriterCase.caller first a) ∧ WriterCase.ready first a ∧
      WriterCase.post first a mid rs ∧ LineResult c mid o

def lineSpec : CallsSpec true where
  Ctx := Call × Bool
  size a := (count a.1).toNat
  pre a v m := a.1.Holds v m ∧ LineRoom a.1 a.2
  post a := LinePost a.1 a.2

theorem lineReturn {c first v a mid rs} (h : LineRoom c first) (r : Registers c v) (idx : word v 3=lineLength c)
    (child : LineChild c (lineLength c) v (setup c) (WriterCase.caller first a))
    (ready : WriterCase.ready first a) (body : WriterCase.post first a mid rs)
    (direction : mid.values[22]=(WriterCase.caller first a).args[22]) :
    ∃ o, ExecWithin image (4*(count c).toNat+32) (block 15 Fn.__fwritex.b15 mid.values mid.store) o ∧ LinePost c first o rs := by
  obtain ⟨abi,amount,nt⟩ := WriterCase.postReturn ready body
  obtain ⟨frame,view⟩ := h.afterWriter r child ready body
  obtain ⟨restore,cut⟩ := child.resume r idx abi direction
  obtain ⟨w,test,wr,rax,bx⟩ := lineTest restore []
  rw [cut] at test
  rcases amount with zero|all
  · have lt' : (word mid.values 0).toNat<(lineLength c).toNat := by rw [zero,lineNat]; have := h.nonempty; exact Nat.pos_of_ne_zero this
    rw [ite_eq_left lt'] at test
    obtain ⟨o,path,ret,val,store⟩ := finish frame wr.sp wr.high wr.ctrl
    have chain := (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 15).length≤2)).exec path
    exact ⟨o,chain.mono (by omega),ret,store ▸ nt,v,a,mid,r,idx,child,ready,body,.failed zero (val.trans (rax.trans zero)) store⟩
  · have sent := all.trans child.count
    rw [sent,ite_eq_right (Nat.lt_irrefl _)] at test
    have geom := h.suffix v a r child mid rs body sent
    have tail := geom.tail h.entry frame view
    obtain ⟨x,go,dst,src,len,total,file,sp,df,high,ctrl⟩ := suffix wr (bx.trans cut) tail.file []
    obtain ⟨o,path,post⟩ := copyReturn tail (df ▸ h.direction) sp file total src dst len high ctrl
    have chain := ((StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 15).length≤2)).trans
      (StepsLe.blockAt lookup go (by decide : max 1 (Fn.__fwritex.counts 16).length≤5))).exec path
    obtain ⟨back,stored⟩ := post.frame.eq
    refine ⟨o,chain.mono ?_,post.abi,stored ▸ nt,v,a,mid,r,idx,child,ready,body,.sent sent post⟩
    unfold Memcpy.bound; rw [leftNat]; omega

theorem LineResult.amount {c mid o} (h : LineResult c mid o) : word o.values 0=0 ∨ word o.values 0=count c := by
  cases h with
  | failed _ zero _ => exact .inl zero
  | sent _ copy => exact .inr copy.result

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
