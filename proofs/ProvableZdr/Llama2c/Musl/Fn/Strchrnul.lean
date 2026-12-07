import ProvableZdr.Llama2c.Musl.Fn.StrchrnulScan

/-! The complete byte search, including the zero-needle call to strlen. -/

namespace ProvableZdr.Llama2c.Strchrnul
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem lowByte (x : Ptr) : x.setWidth 32 &&& 255 = (x.setWidth 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (x.setWidth 32).toNat &&& (2^8-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth]
  omega

private theorem dispatch (c : Context) (wr : Writable code c.mem (c.rsp-8) 8) :
    ∃ u, (block 0 Fn.__strchrnul.b0 c.args c.mem).blockStep image = .next
      (if needle c = 0 then block 5 Fn.__strchrnul.b5 u (pushed c) else block 1 Fn.__strchrnul.b1 u (pushed c)) ∧
      Live c (start c) u ∧ word u 7 = start c := by
  have guard : (andFlags ((Value.get 64 c.args[6]).setWidth 32 &&& 255)).ZF.getD false = true ↔ needle c = 0 := by
    change (_ == 0) = true ↔ _
    rw [beq_iff_eq,lowByte]
    constructor
    · intro eq; exact (by simpa [needle,word] using congrArg (BitVec.setWidth 8) eq)
    · intro eq; change (needle c).setWidth 32 = _; rw [eq]; rfl
  have write : Writable image.code c.mem (Value.get 64 c.args[4]-8) 8 := by rw [image_code]; exact wr
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b0_eval]
  dsimp only
  rw [ite_eq_left write]
  simp only [guard]
  split <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
    refine ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩,rfl⟩ <;>
    change (((Value.get 64 c.args[6]).setWidth 32 &&& 255).setWidth 64).setWidth 32 = _ <;>
    rw [lowByte] <;> simp [needle,word]

/-- The initial push always executes. The nested strlen return slot is used only for a zero needle. -/
structure Data (c : Context) : Prop where
  span : Span c.mem (start c) c.stop (needle c)
  stack : Memchr.Scratch c.toCall
  separate : ∀ i ≤ c.stop, Apart c.mem (Offset (start c) i) 1 (c.rsp-8) 8
  zeroCall : needle c = 0 → Readable c.mem (c.rsp-16) 8 ∧ Writable code c.mem (c.rsp-16) 8 ∧
    Apart c.mem c.rsp 8 (c.rsp-16) 8 ∧ Apart c.mem (c.rsp-8) 8 (c.rsp-16) 8 ∧
    ∀ i ≤ c.stop, Apart c.mem (Offset (start c) i) 1 (c.rsp-16) 8

private theorem savedData (c : Context) (data : Data c) : FrameData c (pushed c) := by
  have k : KeptBytes c.mem (pushed c) [(c.rsp-8,8)] := KeptBytes.store c.mem (c.rsp-8) (word c.args 3)
  exact ⟨k.readable data.stack.ret.1,k.readable data.stack.read,k.load data.stack.ret.1.1 (by simpa using data.stack.apart),data.stack.ret.2,
    memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ data.stack.write⟩

private theorem zeroRun (c : Context) (v : Regs) (data : Data c) (isZero : needle c = 0) (live : Live c (start c) v) (arg : word v 7 = start c)
    (span : Span (pushed c) (start c) c.stop (needle c)) (fr : FrameData c (pushed c)) :
    ∃ o, ExecWithin image (5*c.stop+24) (block 5 Fn.__strchrnul.b5 v (pushed c)) o ∧ c.Returns o ∧
      word o.values 0 = Offset (start c) c.stop ∧ o.store = store c := by
  let m := memStore (pushed c) (c.rsp-16) returnPC
  have storeEq : store c = m := by rw [store,ite_eq_left isZero]
  obtain ⟨rd,wr,outer,bxApart,apart⟩ := data.zeroCall isZero
  have k : KeptBytes c.mem (pushed c) [(c.rsp-8,8)] := KeptBytes.store c.mem (c.rsp-8) (word c.args 3)
  have kept := KeptBytes.store (pushed c) (c.rsp-16) returnPC
  have write : Writable image.code (pushed c) (c.rsp-16) 8 := by rw [image_code]; exact k.writable wr
  have sp := live.frame.sp
  have below : Value.get 64 v[4]-8 = c.rsp-16 := by change word v 4-8 = _; rw [sp]; bv_omega
  have ready : ∃ u, (block 5 Fn.__strchrnul.b5 v (pushed c)).blockStep image =
      .ofOption (Thread.enterFn image "strlen" u m [.call "__strchrnul" 6 (some ⟨64,returnPC⟩)]) ∧
      word u 4 = c.rsp-16 ∧ word u 7 = start c ∧ word u 3 = start c ∧ word u 5 = word c.args 5 ∧
      word u 12 = word c.args 12 ∧ word u 13 = word c.args 13 ∧ word u 14 = word c.args 14 ∧
      word u 15 = word c.args 15 ∧ savedControls u = savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b5_eval]
    dsimp only; rw [below,ite_eq_left write]
    simp only [Thread.transfer_call_fn]
    exact ⟨_,rfl,rfl,arg,live.ptr,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩
  obtain ⟨u,ready,su,au,bu,bp,r12,r13,r14,r15,ctrl⟩ := ready
  let child : Strlen.Context := ⟨⟨u,m⟩,c.stop⟩
  have pc : child.ret = returnPC := by
    change memLoad m (word u 4) 64 = _
    rw [su]; exact memLoad_memStore_kernel code (pushed c) _ (by decide) (by decide) _ (k.writable wr)
  have stackRet : child.Returnable := ⟨by change Readable m (word u 4) 8; rw [su]; exact kept.readable (k.readable rd),by rw [pc]; decide⟩
  have before : Strlen.spec.pre child u m := by
    refine ⟨⟨rfl,rfl⟩,stackRet,?_⟩
    have bytes := span.kept kept (fun i hi => by simpa using Apart.of_space' k.space (apart i hi))
    rw [isZero] at bytes
    change Strlen.Span m (word u 7) c.stop; rw [au]; exact bytes.zero
  obtain ⟨o,⟨ret,mem,val⟩,resume⟩ := StepsLe.call Strlen.within lookup ready before
  have accepted : Frame.accepts (some ⟨64,returnPC⟩) o.tag = true := by rw [ret.1,pc]; rfl
  have here : Thread.enter image "__strchrnul" 6 o.values o.store [] = some (block 6 Fn.__strchrnul.b6 o.values o.store) := by
    simp [Thread.enter_of_func lookup,Fn.__strchrnul.ir]
  have path := resume _ accepted here
  change o.store = m at mem
  rw [mem] at path
  obtain ⟨_,endSP,bx,bp',k12,k13,k14,k15,kctrl⟩ := ret
  have saved : FrameRegs c o.values := by
    refine ⟨?_,bp'.trans bp,k12.trans r12,k13.trans r13,k14.trans r14,k15.trans r15,kctrl.trans ctrl⟩
    change word o.values 4 = word u 4+8 at endSP; rw [endSP,su]; bv_omega
  have add : ∃ w, (block 6 Fn.__strchrnul.b6 o.values m).blockStep image = .next (block 7 Fn.__strchrnul.b7 w m) ∧
      FrameRegs c w ∧ word w 3 = Offset (start c) c.stop := by
    rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b6_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨saved.sp,saved.bp,saved.r12,saved.r13,saved.r14,saved.r15,saved.ctrl⟩,?_⟩
    change word o.values 3+word o.values 0 = _
    rw [bx,bu,val]
  obtain ⟨w,add,sw,out⟩ := add
  have room : FrameData c m := ⟨kept.readable fr.outer,kept.readable fr.spill,
    (kept.load fr.outer.1 (by simpa using Apart.of_space' k.space outer)).trans fr.target,fr.low,
    (kept.load fr.spill.1 (by simpa using Apart.of_space' k.space bxApart)).trans fr.bx⟩
  obtain ⟨z,ex,returns,ax,store_⟩ := finish c _ w m sw room out
  refine ⟨z,((path.trans (StepsLe.blockAt lookup add (by decide : max 1 (Fn.__strchrnul.counts 6).length ≤ 1))).exec ex).mono ?_,
    returns,ax,store_.trans storeEq.symm⟩
  change 1+(5*c.stop+18+1)+1+3 ≤ 5*c.stop+24
  omega

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ Data c
  post c o := c.Returns o ∧ word o.values 0 = Offset (start c) c.stop ∧ o.store = store c

/-- Finds either the first matching byte or the terminal NUL at any alignment. -/
theorem within : SatisfiesWithin image "__strchrnul" spec (fun c => 9*c.stop+39) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,data⟩
  change Context at c
  have entered : Thread.enterFn image "__strchrnul" c.args c.mem [] = some (block 0 Fn.__strchrnul.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have span : Span (pushed c) (start c) c.stop (needle c) :=
    data.span.kept (KeptBytes.store c.mem (c.rsp-8) (word c.args 3)) (fun i hi => by simpa using data.separate i hi)
  have fr := savedData c data
  obtain ⟨u,step,su,arg⟩ := dispatch c data.stack.write
  have first := StepsLe.blockAt lookup step (by decide : max 1 (Fn.__strchrnul.counts 0).length ≤ 5)
  by_cases z : needle c = 0
  · rw [ite_eq_left z] at first
    obtain ⟨o,ex,post⟩ := zeroRun c u data z su arg span fr
    exact ⟨_,o,entered,(first.exec ex).mono (by change 5+(5*c.stop+24) ≤ 9*c.stop+39; omega),post⟩
  · rw [ite_eq_right z] at first
    obtain ⟨o,ex,ret,val,mem⟩ := prefixScan c (pushed c) fr c.stop (start c) u su span
    exact ⟨_,o,entered,(first.exec ex).mono (by change 5+(9*c.stop+34) ≤ 9*c.stop+39; omega),
      ret,val,by rw [store,ite_eq_right z]; exact mem⟩


end ProvableZdr.Llama2c.Strchrnul
