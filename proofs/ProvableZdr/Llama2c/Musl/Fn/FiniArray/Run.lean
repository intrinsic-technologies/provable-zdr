import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Memory
import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Leaf

namespace ProvableZdr.Llama2c.Crt.FiniArray
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Fn.__libc_exit_fini

def writes (c : Call) : List Range :=
  [(slot c 1,8),(slot c 2,8),(slot c 4,8),(slot c 5,8),(slot c 6,8),(Dtor.completed,1),(slot c 1,8)]

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Ready c
  post c o := o.tag=some ⟨64,c.ret⟩ ∧ o.values[4]=⟨64,c.rsp+8⟩ ∧
    VM.RegistersPreserved calleeSaved c.args o.values ∧ KeptBytes c.mem o.store (writes c)

/-- Pop instructions return full 64-bit RBX and RBP even when the incoming
    model values had a different width tag. -/
structure Restored (v w : Regs) : Prop where
  bx : w[3]=⟨64,word v 3⟩
  bp : w[5]=⟨64,word v 5⟩
  rest : Kept v w

def abiSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Layout c
  post c o := o.tag=some ⟨64,c.ret⟩ ∧ o.values[4]=⟨64,c.rsp+8⟩ ∧
    Restored c.args o.values ∧ KeptBytes c.mem o.store (writes c)

private theorem addSaved {v w : Regs} (kept : Kept v w) (bx : w[3]=v[3]) (bp : w[5]=v[5]) :
    VM.RegistersPreserved calleeSaved v w := by
  intro i hi
  simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with eq|eq|rest
  · subst i; exact bx
  · subst i; exact bp
  · exact kept i (by simpa only [others,List.mem_cons,List.not_mem_nil,or_false] using rest)

private theorem narrow {v w : Regs} (saved : VM.RegistersPreserved calleeSaved v w) : Kept v w := by
  intro i hi
  apply saved
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)

private theorem epilogue (c : Call) (h : Layout c) {a v : Regs} (sp : (Call.mk a (pushed c)).rsp=slot c 4)
    (vSp : word v 4=c.rsp-24) (kept : Kept c.args v) :
    ∃ o, ExecWithin image 8 (block 3 b3 v (Dtor.result ⟨a,pushed c⟩)) o ∧ abiSpec.post c o := by
  let child : Call := ⟨a,pushed c⟩
  let n := Dtor.result child
  obtain ⟨bx,bp,ra⟩ := callerWords h sp
  have frames := (pushFrame c).trans (Dtor.resultFrame child)
  have ax : word v 4+8=slot c 2 := by rw [vSp]; change c.rsp-24+8=c.rsp-16; bv_omega
  have ap : word v 4+16=slot c 1 := by rw [vSp]; change c.rsp-24+16=c.rsp-8; bv_omega
  obtain ⟨z,jump,z0,z3,z4,z5,other⟩ := tail v n (ax ▸ frames.readable (h.room.read 2)) (ap ▸ frames.readable (h.room.read 1))
  rw [ax,bx] at z3
  rw [ap,bp] at z5
  let ck : Call := ⟨z,n⟩
  have stack : ck.rsp=c.rsp := by change z[4].get 64=_; rw [z4,Value.get_mk64,vSp]; bv_omega
  have ret : ck.ret=c.ret := by unfold Call.ret; rw [stack]; exact ra
  have ready : initSpec.pre ck ck.args ck.mem := by
    refine ⟨⟨rfl,rfl⟩,⟨stack ▸ frames.readable h.ret.1,ret ▸ h.ret.2⟩,?_,?_,?_⟩
    · rw [stack]; exact frames.writable (h.room.write 1 (by decide))
    · rw [stack]; exact frames.readable (h.room.read 1)
    · rw [stack]; have zero : slot c 0=c.rsp := BitVec.sub_zero _
      have ap := Apart.of_space' frames.space (h.room.apart 0 1 (by decide))
      change Apart n (slot c 0) 8 (c.rsp-8) 8 at ap
      rwa [zero] at ap
  obtain ⟨t,o,entry,run,tag,out4,out,mem⟩ := leaf ck ready
  change Thread.enterFn image "_fini" z n []=some t at entry
  rw [entry] at jump
  refine ⟨o,ExecWithin.step finiLookup (N:=5) (by decide) (by decide) jump run,tag.trans (by rw [ret]),by rw [out4,stack],?_,?_⟩
  · exact ⟨(out.get 3 (by decide) (by decide)).trans z3,(out.get 5 (by decide) (by decide)).trans z5,
      (kept.trans other).trans (narrow out)⟩
  · have upper := frames.trans (KeptBytes.store n (c.rsp-8) (word z 0))
    rw [mem,stack]
    change KeptBytes c.mem (memStore n (c.rsp-8) (word z 0)) _
    change KeptBytes c.mem _ ([(slot c 1,8),(slot c 2,8),(slot c 4,8)] ++ Dtor.writes child ++ [(c.rsp-8,8)]) at upper
    have one : Dtor.frameSlot child 1=slot c 5 := childSlot sp 1
    have two : Dtor.frameSlot child 2=slot c 6 := childSlot sp 2
    have s1 : slot c 1=c.rsp-8 := rfl
    simpa only [s1,writes,Dtor.writes,List.cons_append,List.nil_append,one,two] using upper

/-- Run the sole fini-array entry, restore RBX/RBP, and tail-return through
    the original caller's word after the linked three-instruction _fini. -/
theorem withinABI : SatisfiesWithin image "__libc_exit_fini" abiSpec (fun _ => 39) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,h⟩
  obtain ⟨v,start_,bx,sp,bp,one⟩ := start c h.room
  obtain ⟨w,again,w3,w4,w5,two⟩ := test (m:=saved c) true bp bx
  have address : word w 3-8=first := by change w[3].get 64-8=_; rw [w3,bx]; decide
  have atSlot : word w 4-8=slot c 4 := by change w[4].get 64-8=_; rw [w4,sp]; change c.rsp-24-8=c.rsp-32; bv_omega
  obtain ⟨rd,target⟩ := arrayAfter c h
  obtain ⟨a,call,a3,a4,a5,three⟩ := dispatch w (saved c) (atSlot ▸ (savedFrame c).writable (h.room.write 4 (by decide))) (address ▸ rd) (address ▸ target)
  rw [atSlot] at call a4
  let child : Call := ⟨a,pushed c⟩
  have childSp : child.rsp=slot c 4 := by change a[4].get 64=_; rw [a4]; rfl
  have childPre := childReady h childSp ((a5.trans w5).trans bp)
  obtain ⟨o,post,back⟩ := StepsLe.call (c:=child) Dtor.within finiLookup call ⟨⟨rfl,rfl⟩,childPre⟩
  obtain ⟨tag,out4,savedRegs,mem⟩ := post
  have pc : child.ret=resumePC := by
    unfold Call.ret; rw [childSp]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ ((savedFrame c).writable (h.room.write 4 (by decide)))
  have end_ : Thread.enter image "__libc_exit_fini" 2 o.values o.store []=some (block 2 b2 o.values o.store) := Thread.enter_of_blocks finiLookup rfl ..
  have path := back _ (by rw [tag,pc]; simp) end_
  rw [mem] at path
  have obx : o.values[3]=⟨64,first⟩ := (savedRegs.get 3 (by decide) (by decide)).trans (by rw [a3,address])
  have obp : o.values[5]=⟨64,first⟩ := (savedRegs.get 5 (by decide) (by decide)).trans ((a5.trans w5).trans bp)
  obtain ⟨z,done_,_,z4,_,last⟩ := test (m:=Dtor.result child) false obp obx
  have rsp : word z 4=c.rsp-24 := by change z[4].get 64=_; rw [z4,out4,childSp,Value.get_mk64]; change c.rsp-32+8=c.rsp-24; bv_omega
  obtain ⟨out,finish,post⟩ := epilogue c h childSp rsp ((((one.trans two).trans three).trans (narrow savedRegs)).trans last)
  have enter : Thread.enterFn image "__libc_exit_fini" c.args c.mem []=some (block 0 b0 c.args c.mem) := by rw [Thread.enterFn_of_func finiLookup]; rfl
  exact ⟨_,out,enter,ExecWithin.step finiLookup (N:=6) (by decide) (by decide) start_
    (ExecWithin.step finiLookup (N:=2) (by decide) (by decide) again (path.exec (ExecWithin.step finiLookup (N:=2) (by decide) (by decide) done_ finish))),post⟩

/-- At full-width inputs the ABI postcondition gives raw preservation of
    all eleven musl callee-saved values. -/
theorem within : SatisfiesWithin image "__libc_exit_fini" spec (fun _ => 39) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,h⟩
  obtain ⟨t,o,ent,run,tag,sp,out,frame⟩ := withinABI c c.args c.mem ⟨⟨rfl,rfl⟩,h.toLayout⟩
  exact ⟨t,o,ent,run,tag,sp,addSaved out.rest (out.bx.trans h.bx.symm) (out.bp.trans h.bp.symm),frame⟩

end ProvableZdr.Llama2c.Crt.FiniArray
