import ProvableZdr.Llama2c.Musl.Stdio.ReadNormalize
import ProvableZdr.Llama2c.Musl.Stdio.ReadState

namespace ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadReply

private theorem reader : image.func "__stdio_read"=some (Fn.__stdio_read.ir place___stdio_read) :=
  (Musl.Stdio.ReadRequest.syscallSite true).func

/-- The successful scalar __syscall_ret keeps the caller's typed RBP and R12
    values. Both feed the fault address calculation after the FILE refill. -/
theorem normalizePositive (v : Regs) (m : KernelData) (ok : ¬Musl.ErrorResult (word v 0))
    (rd : Readable m (word v 4-8) 8) (wr : Writable code m (word v 4-8) 8) :
    ∃ w, StepsLe image 18 (fromKernel true v m) (block 5 Fn.__stdio_read.b5 w (spilled true v m)) ∧
      word w 0=word v 0 ∧ word w 4=word v 4 ∧ word w 3=word v 3 ∧ w[5]=v[5] ∧ w[12]=v[12] := by
  have call : ∃ u, (fromKernel true v m).blockStep image=.ofOption (Thread.enterFn image "__syscall_ret" u
      (spilled true v m) [.call "__stdio_read" 11 (some ⟨64,ReadReply.link true⟩)]) ∧
      word u 7=word v 0 ∧ word u 4=word v 4-8 ∧ u[3]=v[3] ∧ u[5]=v[5] ∧ u[12]=v[12] := by
    rw [Thread.blockStep_enter reader]
    simp only [↓reduceIte,Fn.__stdio_read.b10_eval]
    erw [ite_eq_left wr]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,call,raw,sp,bx,bp,r12⟩ := call
  let c : Call := ⟨u,spilled true v m⟩
  have fr : KeptBytes m c.mem [(word v 4-8,8)] := KeptBytes.store ..
  have tag : c.ret=ReadReply.link true := by
    change memLoad (spilled true v m) (word u 4) 64=_
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ wr
  have pre : (Musl.syscallRetSpec image.code).pre (u,c.mem) u c.mem := by
    refine ⟨rfl,rfl,?_,?_,fun err => (ok (raw ▸ err)).elim⟩
    · change Readable _ (word u 4) 8; rw [sp]; exact fr.readable rd
    · change c.ret.toNat < _; rw [tag]; decide
  obtain ⟨o,post,resume⟩ := StepsLe.call syscallRet_within reader call pre
  obtain ⟨stack,keep,ret,_,good⟩ := post
  obtain ⟨ax,mem⟩ := good (fun err => ok (raw ▸ err))
  have guard : Frame.accepts (some ⟨64,ReadReply.link true⟩) o.tag=true := by
    rw [ret]; change Frame.accepts _ (some ⟨64,c.ret⟩)=true; rw [tag]; rfl
  have entered : Thread.enter image "__stdio_read" 11 o.values o.store []=some (block 11 Fn.__stdio_read.b11 o.values o.store) := by
    rw [Thread.enter_of_func reader]; rfl
  have stage := resume _ guard entered
  have jump : ∃ w, (block 11 Fn.__stdio_read.b11 o.values o.store).blockStep image=.next (block 5 Fn.__stdio_read.b5 w o.store) ∧
      w[0]=o.values[0] ∧ w[3]=o.values[3] ∧ w[4]=o.values[4] ∧ w[5]=o.values[5] ∧ w[12]=o.values[12] := by
    rw [Thread.blockStep_enter reader,Fn.__stdio_read.b11_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func reader,Fn.__stdio_read.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,jump,wax,wbx,wsp,wbp,w12⟩ := jump
  have path := stage.trans (StepsLe.blockAt reader jump (by decide : max 1 (Fn.__stdio_read.counts 11).length≤1))
  change o.store=spilled true v m at mem
  rw [mem] at path
  refine ⟨w,path.mono (by change max 1 (Fn.__stdio_read.counts 10).length + (14+1)+1≤18; decide),?_,?_,?_,?_,?_⟩
  · unfold word; rw [wax,ax]; exact raw
  · unfold word; rw [wsp,stack,Value.get_mk64]; change word u 4+8=word v 4; rw [sp]; bv_omega
  · exact congrArg (Value.get 64) ((wbx.trans (keep 3 (by decide))).trans bx)
  · exact (wbp.trans (keep 5 (by decide))).trans bp
  · exact (w12.trans (keep 12 (by decide))).trans r12

end ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
