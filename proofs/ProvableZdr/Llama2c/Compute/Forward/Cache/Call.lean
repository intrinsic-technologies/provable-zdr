import ProvableZdr.Llama2c.Compute.Forward.Cache.Copy

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

structure Copied (s : Site) (v w : Regs) (m : KernelData) : Prop where
  ptr : word w 0=s.dst v m
  bx : word w 3=s.bx v m
  sp : word w 4=word v 4
  bp : word w 5=word v 5
  r12 : word w 12=word v 12
  r13 : word w 13=word v 13
  r14 : word w 14=word v 14
  r15 : word w 15=word v 15
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

private theorem targetAt (s : Site) : (ir π).blocks (s.label+1)=some s.target := by cases s <;> rfl

/-- Execute either whole cache-row copy, including the actual linked memcpy
    and its hardware return. Every byte comes from the original source row. -/
theorem copy (s : Site) {v m} (p : CopyInput s v m)
    (away : ∀ x ∈ s.spills v ++ [(word v 4-8,8)], Apart m (s.src v m) 16384 x.1 x.2) :
    ∃ w n, StepsLe img 65572 (atBlock s.label s.body v m) (atBlock (s.label+1) s.target w n) ∧ Copied s v w m ∧
      KeptBytes m n (s.writes v m) ∧
      (∀ i<16384, memByte n (s.dst v m+BitVec.ofNat 64 i)=memByte m (s.src v m+BitVec.ofNat 64 i)) ∧
      KeptBytes (s.caller v m) n [(word v 4-8,8),(s.dst v m,16384)] := by
  let before := s.caller v m
  let k := memStore before (word v 4-8) s.pc
  obtain ⟨a,go,r⟩ := enter s p
  let c : Call := ⟨a,k⟩
  have spill := s.saved v m
  have push : KeptBytes before k [(word v 4-8,8)] := KeptBytes.store ..
  have frame := spill.trans push
  have sp : c.rsp=word v 4-8 := r.sp
  have size : (word c.args 2).toNat=16384 := by change (word a 2).toNat=16384; rw [r.len,p.length]; rfl
  have ret : c.ret=s.pc := by
    unfold Call.ret; rw [sp]; exact memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ (spill.writable p.push)
  have ready : (memcpySpec img.code).pre c a k := by
    refine ⟨⟨rfl,rfl⟩,p.injective.of_space frame.space,r.df.symm ▸ p.df,?_,?_,?_,?_,?_⟩
    · rw [size]; exact r.src.symm ▸ frame.readable p.src
    · rw [size]; exact r.dst.symm ▸ frame.writable p.dst
    · rw [size]; exact r.src.symm ▸ r.dst.symm ▸ p.apart
    · refine ⟨sp.symm ▸ frame.readable p.retRead,ret.symm ▸ ?_⟩; cases s <;> decide +kernel
    · rw [sp,size]; exact r.dst.symm ▸ p.retApart
  obtain ⟨o,⟨abi,ax,df,f,bytes⟩,resume⟩ := StepsLe.call memcpy_within lookup go ready
  have accept : Frame.accepts (some ⟨64,s.pc⟩) o.tag=true := by rw [abi.1,ret]; simp
  have dest : Thread.enter img "forward" (s.label+1) o.values o.store []=some (atBlock (s.label+1) s.target o.values o.store) := by
    rw [Thread.enter_of_blocks lookup (targetAt s)]; rfl
  have paid := resume _ accept dest
  have d : word c.args 7=s.dst v m := r.dst
  have src : word c.args 6=s.src v m := r.src
  rw [size,d] at f
  rw [size,d,src] at bytes
  obtain ⟨bx,bp,r12,r13,r14,r15,ctrl⟩ := abi.2.2
  have cost : max 1 ((counts s.label).length-0)≤23 := by cases s <;> decide
  have time := paid.mono (by change max 1 ((counts s.label).length-0)+(Memcpy.bound (word c.args 2).toNat+1)≤65572
                             rw [size]; unfold Memcpy.bound; omega)
  have stack : word o.values 4=word v 4 := by rw [abi.2.1,sp]; exact BitVec.sub_add_cancel ..
  refine ⟨o.values,o.store,time,⟨ax.trans d,bx.trans r.bx,stack,bp.trans (congrArg (Value.get 64) r.bp),
    r12.trans (congrArg (Value.get 64) r.r12),r13.trans (congrArg (Value.get 64) r.r13),
    r14.trans (congrArg (Value.get 64) r.r14),r15.trans (congrArg (Value.get 64) r.r15),df.trans r.df,ctrl.trans r.controls⟩,
    spill.trans (push.trans f),?_,push.trans f⟩
  intro i hi
  have addr := toNat_add_ofNat p.src.1 hi
  have low := p.src.1
  apply (bytes i hi).trans
  apply frame.bytes _ (by omega)
  intro x hx
  exact ((away x hx).symm.sub p.src.1 (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Compute.Forward.Cache
