import ProvableZdr.Llama2c.Musl.Fn.QsortTrustedLeft

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def rightMem (c : Call) (mask : Nat) (m : KernelData) :=
  memStore m (stackAt c 1448) (BitVec.ofNat 64 mask)

/-- The next call installs the right child's low mask before its high word
and its new stack arguments. R12 supplies this child's root. -/
theorem rightPrepare {c m W u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (frame : KeptBytes c.mem m W) (reg : SplitRegs (header c) u mask v) (sp : word v 4=stackAt c 1384)
    (sh : Shape u earlier (2*mask+1)) :
    let p := 2*mask+1
    ∃ w, (block 25 Fn.__qsort_r.b25 v m s).blockStep image=.next (block 26 Fn.__qsort_r.b26 w (rightMem c p m) s) ∧
      SplitRegs (header c) u p w ∧ word w 4=stackAt c 1384 ∧ word w 0=0 ∧
      word w 7=cell (header c).base u.root ∧ (word w 9).setWidth 32=BitVec.ofNat 32 u.rank ∧
      w[22]=v[22] ∧ savedControls w=savedControls v := by
  have low : v[3].get 64=BitVec.ofNat 64 mask := reg.low
  have high : v[13].get 64=0 := reg.high
  have rsp : v[4].get 64=stackAt c 1384 := sp
  have addr : stackAt c 1384+64=stackAt c 1448 := by change bottom c+1384+64=bottom c+1448; bv_omega
  have wr := frame.writable (stk.writeAt (by decide : 1448+8≤2288))
  have fit := maskFits sh
  have clear : (BitVec.ofNat 64 mask >>> (63:Nat))=0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : mask<2^64),Nat.div_eq_of_lt (by omega)]
    rfl
  have twice : BitVec.ofNat 64 mask+BitVec.ofNat 64 mask+1=BitVec.ofNat 64 (2*mask+1) := by
    rw [Nat.two_mul,BitVec.ofNat_add,BitVec.ofNat_add]; rfl
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b25_eval]
  simp only [low,high,clear,twice,rsp,addr,image_code,wr,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
    Fn.__qsort_r.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  refine ⟨_,rfl,⟨rfl,reg.high,reg.rightRank,reg.rightHead,reg.width,reg.lp⟩,sp,rfl,reg.rightHead,?_,rfl,rfl⟩
  change ((BitVec.setWidth 64 ((word v 5).setWidth 32)).setWidth 32)=_
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq,reg.rightRank]

set_option maxRecDepth 8192 in
theorem dispatchRight {c m W u mask v} (s : List (Frame KernelData)) (stk : Stack c) (frame : KeptBytes c.mem m W)
    (loc : Locals c m) (reg : SplitRegs (header c) u mask v) (sp : word v 4=stackAt c 1384) (rax : word v 0=0)
    (head : word v 7=cell (header c).base u.root) (rank : (word v 9).setWidth 32=BitVec.ofNat 32 u.rank) :
    ∃ w, (trustedSite true v (rightMem c mask m) s).blockStep image=.ofOption (Thread.enterFn image "trinkle"
      w (trustedMem c mask true m) (.call "__qsort_r" 27 (some ⟨64,trustedPC true⟩)::s)) ∧
      TrustedRegs c u u mask 1360 w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have rsp : v[4].get 64=stackAt c 1384 := sp
  have zero : v[0].get 64=0 := rax
  have lp : v[15].get 64=(header c).sp+64 := reg.lp
  have a : stackAt c 1384+72=stackAt c 1456 := by change bottom c+1384+72=bottom c+1456; bv_omega
  have b : stackAt c 1384-8=stackAt c 1376 := by change bottom c+1384-8=bottom c+1376; bv_omega
  have d : stackAt c 1384-16=stackAt c 1368 := by change bottom c+1384-16=bottom c+1368; bv_omega
  have e : stackAt c 1384-24=stackAt c 1360 := by change bottom c+1384-24=bottom c+1360; bv_omega
  have i : stackAt c 1384+24=stackAt c 1408 := by change bottom c+1384+24=bottom c+1408; bv_omega
  have j : stackAt c 1384+32=stackAt c 1416 := by change bottom c+1384+32=bottom c+1416; bv_omega
  have k : stackAt c 1384+40=stackAt c 1424 := by change bottom c+1384+40=bottom c+1424; bv_omega
  have wr (o n : Nat) (ok : o+n≤2288) := frame.writable (stk.writeAt ok)
  have rd (o : Nat) (ok : o+8≤2288) := frame.readable (stk.readAt (by omega : o<2296) (by omega : o+8≤2296))
  obtain ⟨cmp,ctx,ptr⟩ := trustedInputs stk frame loc mask 1360 (by decide) (by decide)
  change ∃ w, (block 26 Fn.__qsort_r.b26 v (rightMem c mask m) s).blockStep image=_ ∧ _
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b26_eval]
  dsimp only
  simp only [rsp,zero,lp,a,b,d,e,i,j,k,rightMem,image_code,readable_memStore_iff,writable_memStore_iff,
    wr 1456 8 (by decide),wr 1376 8 (by decide),wr 1368 8 (by decide),wr 1360 8 (by decide),
    rd 1424 (by decide),rd 1416 (by decide),rd 1408 (by decide),↓reduceIte,Thread.transfer_call_fn]
  exact ⟨_,rfl,⟨⟨reg.low,rfl,reg.rightRank,reg.rightHead,reg.width,reg.lp⟩,head,reg.width,cmp,ctx,ptr,rank,rfl⟩,rfl,rfl⟩

theorem trustedRight {c keys L src m u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (sh : Shape u earlier (2*mask+1))
    (reg : SplitRegs (header c) u mask v) (sp : word v 4=stackAt c 1384) (df : v[22].get 1=0) :
    ∃ w out f, StepsLe image (53453+924*L) (afterTrusted false v m s) (afterTrusted true w out s) ∧
      ArrayState c keys L out f ∧ SplitRegs (header c) u (2*mask+1) w ∧
      word w 4=stackAt c 1368 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      RepairChange (keys ∘ src) (keys ∘ f) u earlier true := by
  obtain ⟨x,first,lx,rsp,rax,head,rank,dx,cx⟩ := rightPrepare s stk st.frame reg sp sh
  obtain ⟨z,jump,args,dz,cz⟩ := dispatchRight s stk st.frame st.locals lx rsp rax head rank
  obtain ⟨w,out,p,q,run,state,regs,ws,dw,cw,repair⟩ := runTrusted true s stk st bound sh args ((dz.trans dx) ▸ df) jump
  have start := StepsLe.blockAt lookup first (by decide : max 1 (Fn.__qsort_r.counts 25).length≤9)
  exact ⟨w,out,_,(start.trans run).mono (by omega),state,regs,ws,dw.trans (dz.trans dx),cw.trans (cz.trans cx),repair.change⟩

end ProvableZdr.Llama2c.Qsort
