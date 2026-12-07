import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc
import ProvableZdr.Llama2c.BuildTokenizer.DataLimit

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- Callee-saved operands shared by the score, length and piece blocks. -/
structure RecordRegs (caller : Call) (i : Nat) (fp tp : Ptr) (v : Regs) : Prop where
  offset : word v 3=BitVec.ofNat 64 (4*i)
  object : word v 5=caller.rsp-600
  stack : word v 4=caller.rsp-1048
  file : word v 12=fp
  limit : word v 13=128000
  fs : word v 53=tp
  df : v[22].get 1=0

theorem RecordRegs.guard {caller i fp tp v} (r : RecordRegs caller i fp tp v) :
    slot v=caller.rsp-1056 := by unfold slot; rw [r.stack]; bv_omega

theorem RecordRegs.lengthAddr {caller i fp tp v} (r : RecordRegs caller i fp tp v) :
    word v 4+12=caller.rsp-1036 := by rw [r.stack]; bv_omega

theorem RecordRegs.guardIn {caller i fp tp v} (r : RecordRegs caller i fp tp v) :
    ∀ x∈[(slot v,8)], InWindow caller.rsp 32712 56 x := by
  intro x hx; obtain rfl := List.mem_singleton.mp hx
  exact ⟨1056,by decide,by change 8≤1056+56; decide,r.guard⟩

theorem RecordRegs.room {caller i fp tp v m} (r : RecordRegs caller i fp tp v) (win : Window m caller.rsp 32712 56) :
    Allocation.piece.room ⟨v,m⟩ :=
  ⟨r.lengthAddr ▸ win.readAt (k:=1036) (by decide) (by decide),
   r.object ▸ win.readAt (k:=600) (by decide) (by decide),
   r.guard ▸ win.writeAt (k:=1056) (by decide) (by decide)⟩

/-- Each request includes the terminator byte. The return word at 0x404499
    and the complete malloc scratch fit in the original main stack. -/
theorem mainPieceMalloc {caller v0 m0 E H0 tp keep v m H i fp w}
    (g : MainHeap caller v0 m0 E H0 tp keep 32712 56)
    (here : HeapHere E H tp keep m caller.rsp 32712 56) (r : RecordRegs caller i fp tp v)
    (inside : i<32000) (length : recordLen v m=BitVec.ofNat 32 (bytesAt i))
    (args : Allocation.piece.args ⟨v,m⟩ w)
    (room : ∀ k, TokDataLimit k → ∀ need, need ≤ 76000 → DataRoom k H need) (limit : TokDataLimit m) :
    let d := Allocation.piece.call ⟨v,m⟩ w;
      (word w 7).toNat=bytesAt i+1 ∧ allocSpec.pre (⟨d,E,H,tp,keep⟩ : HeapCall) w d.mem := by
  let d := Allocation.piece.call ⟨v,m⟩ w
  obtain ⟨size,_,_,stack,kept⟩ := args
  have requested : (word w 7).toNat=bytesAt i+1 := by
    change word w 7=((recordLen v m)+1).signExtend 64 at size
    rw [size,length,(pieceSizeWord inside).2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := (recordBytes inside).2.1; omega
  have sp : d.rsp=caller.rsp-1056 := stack.trans r.guard
  have fr := KeptBytes.store m (slot v) (0x404499#64)
  have next := here.kept fr r.guardIn
  have wordRet : d.ret=0x404499 := by
    change memLoad (memStore m (slot v) (0x404499#64)) (word w 4) 64=_
    rw [stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ (r.room here.window).2.2
  have ret : d.Returnable := ⟨sp ▸ next.window.readAt (k:=1056) (by decide) (by decide),wordRet ▸ (by decide)⟩
  have align : d.rsp.toNat%16=8 := by
    rw [sp,show (caller.rsp-1056).toNat=caller.rsp.toNat-1056 from next.window.at_ (k:=1056) (by decide)]; have := next.window.low; have := g.align; omega
  refine ⟨?_,next.pre g.code rfl sp (by decide : 1056+stackScratch≤32712) (by decide) ret
    ((congrArg (Value.get 64) (kept.get 53 (by decide) (by decide))).trans r.fs)
    ((congrArg (Value.get 1) (kept.get 22 (by decide) (by decide))).trans r.df) align g.errno ?_ g.retained,heapReplyRule _⟩
  · exact requested
  · intro n eq _
    have small : n ≤ 28 := by
      have e := Option.some.inj eq
      change (word w 7).toNat=n at e
      have := (recordBytes inside).2.1; omega
    rw [Budget.need_small (by omega)]
    exact room _ (limit.kept fr) _ (by decide)

theorem RecordRegs.afterMalloc {caller i fp tp v w m E H H' keep o}
    (r : RecordRegs caller i fp tp v) (args : Allocation.piece.args ⟨v,m⟩ w)
    (post : HeapPost ⟨Allocation.piece.call ⟨v,m⟩ w,E,H,tp,keep⟩ o H') :
    RecordRegs caller i fp tp o.values ∧ word o.values 14=recordSlot v m ∧
      word o.values 15=(recordLen v m).setWidth 64 := by
  obtain ⟨_,cell,len,stack,k⟩ := args
  obtain ⟨bx,bp,r12,r13,r14,r15,ctrl⟩ := post.returns.2.2
  have same (j : Nat) (hj : j<Reg.count) (h : j∉([0,4,7,14,15] : List Nat)) :
      word w j hj=word v j hj := congrArg (Value.get 64) (k.get j hj h)
  refine ⟨⟨bx.trans ((same 3 (by decide) (by decide)).trans r.offset),
    bp.trans ((same 5 (by decide) (by decide)).trans r.object),?_,
    r12.trans ((same 12 (by decide) (by decide)).trans r.file),
    r13.trans ((same 13 (by decide) (by decide)).trans r.limit),
    (congrArg Prod.fst ctrl).trans ((same 53 (by decide) (by decide)).trans r.fs),post.df⟩,
    r14.trans (congrArg (Value.get 64) cell),r15.trans (congrArg (Value.get 64) len)⟩
  have sp := post.returns.2.1
  change word o.values 4=word w 4+8 at sp
  rw [sp,stack,r.guard]; bv_omega

end ProvableZdr.Llama2c.BuildTokenizer.Build
