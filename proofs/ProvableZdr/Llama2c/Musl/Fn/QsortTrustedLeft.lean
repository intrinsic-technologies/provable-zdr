import ProvableZdr.Llama2c.Musl.Fn.QsortTrustedRun

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

set_option maxRecDepth 8192 in
theorem dispatchLeft {c m W mask v} {u : Tree} (s : List (Frame KernelData)) (stk : Stack c)
    (frame : KeptBytes c.mem m W) (loc : Locals c m) (reg : SplitRegs (header c) u.right mask v)
    (branch : 2≤u.rank) (small : u.right.rank≤21) (sp : word v 4=(header c).sp)
    (root : word v 7=cell (header c).base u.root) (width : word v 6=16)
    (index : word v 2=BitVec.ofNat 64 u.right.rank) (rank : (word v 9).setWidth 32=BitVec.ofNat 32 u.left.rank) :
    ∃ w, (trustedSite false v m s).blockStep image=.ofOption (Thread.enterFn image "trinkle" w
      (trustedMem c mask false m) (.call "__qsort_r" 25 (some ⟨64,trustedPC false⟩)::s)) ∧
      TrustedRegs c u.left u.right mask 1376 w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  let t := header c
  have rsp : v[4].get 64=t.sp := sp
  have low : v[3].get 64=BitVec.ofNat 64 mask := reg.low
  have high : v[13].get 64=0 := reg.high
  have lp : v[15].get 64=t.sp+64 := reg.lp
  have ptr : v[4].get 64+(v[2].get 64 <<< (3:Nat))+64=t.sizeSlot u.right.rank := by
    change word v 4+(word v 2 <<< (3:Nat))+64=t.sp+64+BitVec.ofNat 64 (8*u.right.rank)
    rw [sp,index,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul,BitVec.mul_comm (BitVec.ofNat 64 u.right.rank)]
    let n := (8 : BitVec 64)*BitVec.ofNat 64 u.right.rank
    change (t.sp+n)+64=(t.sp+64)+n
    rw [BitVec.add_assoc,BitVec.add_comm n 64,←BitVec.add_assoc]
  obtain ⟨table,val⟩ := loc.sizes u.right.rank small
  have rdTable : Readable m (t.sizeSlot u.right.rank) 8 := table
  have data : memLoad m (t.sizeSlot u.right.rank) 64=BitVec.ofNat 64 (16*size u.right.rank) := val
  have hd : v[7].get 64-(BitVec.ofNat 64 (16*size u.right.rank)+v[14].get 64)=cell t.base u.left.root := by
    change word v 7-(_+word v 14)=_; rw [root,reg.width]
    exact (show cell t.base u.root-(BitVec.ofNat 64 (16*size u.right.rank)+16)=
      cell t.base u.root+(-16-BitVec.ofNat 64 (16*size u.right.rank)) by bv_omega).trans (u.addresses branch t.base).2
  have a : t.sp+48=stackAt c 1448 := headerAt c 48
  have b : t.sp+56=stackAt c 1456 := headerAt c 56
  have d : t.sp-8=stackAt c 1392 := by change c.rsp-888-8=c.rsp-2288+1392; bv_omega
  have e : t.sp-16=stackAt c 1384 := by change c.rsp-888-16=c.rsp-2288+1384; bv_omega
  have h : t.sp-24=stackAt c 1376 := by change c.rsp-888-24=c.rsp-2288+1376; bv_omega
  have i : t.sp+8=stackAt c 1408 := headerAt c 8
  have j : t.sp+16=stackAt c 1416 := headerAt c 16
  have k : t.sp+24=stackAt c 1424 := headerAt c 24
  have wr (o n : Nat) (ok : o+n≤2288) := frame.writable (stk.writeAt ok)
  have rd (o : Nat) (ok : o+8≤2288) := frame.readable (stk.readAt (by omega : o<2296) (by omega : o+8≤2296))
  obtain ⟨cmp,ctx,maskPtr⟩ := trustedInputs stk frame loc mask 1376 (by decide) (by decide)
  change ∃ w, (block 24 Fn.__qsort_r.b24 v m s).blockStep image=_ ∧ _
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b24_eval]
  dsimp only
  simp only [ptr,rdTable,data,hd,↓reduceIte]
  simp only [rsp,low,high,lp,a,b,d,e,h,i,j,k,image_code,readable_memStore_iff,writable_memStore_iff,
    wr 1448 8 (by decide),wr 1456 8 (by decide),wr 1392 8 (by decide),wr 1384 8 (by decide),wr 1376 8 (by decide),
    rd 1424 (by decide),rd 1416 (by decide),rd 1408 (by decide),↓reduceIte,Thread.transfer_call_fn]
  obtain ⟨lo,hi,rr,rh,width_,lp_⟩ := reg
  exact ⟨_,rfl,⟨⟨lo,hi,rr,rh,width_,lp_⟩,rfl,width,cmp,ctx,maskPtr,rank,rfl⟩,rfl,rfl⟩

theorem trustedLeft {c keys L src m u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (sh : Shape u earlier mask)
    (reg : Extract (header c) u mask v) (branch : 2≤u.rank) (df : v[22].get 1=0) :
    ∃ w out f, StepsLe image (53458+924*L) (block 23 Fn.__qsort_r.b23 v m s) (afterTrusted false w out s) ∧
      ArrayState c keys L out f ∧ SplitRegs (header c) u.right (leftMask mask) w ∧
      word w 4=stackAt c 1384 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      RepairChange (keys ∘ src) (keys ∘ f) u.left earlier true := by
  obtain ⟨x,first,lx,sp,root,width,index,rank,dx,cx⟩ := splitRegisters s reg sh branch
  have small : u.right.rank≤21 := by change u.rank-2≤21; have := sh.forest.bits.1; omega
  obtain ⟨z,jump,args,dz,cz⟩ := dispatchLeft s stk st.frame st.locals lx branch small sp root width index rank
  obtain ⟨shape,_⟩ := split sh branch
  obtain ⟨_,adj,_,_,_⟩ := u.partition branch
  have upper : u.left.endIdx≤32000 := by have := u.right.root_inside; have := u.root_inside; have := (u.partition branch).2.2.1; omega
  obtain ⟨w,out,p,q,run,state,regs,rsp,dw,cw,repair⟩ := runTrusted false s stk st upper shape args ((dz.trans dx) ▸ df) jump
  have start := StepsLe.blockAt lookup first (by decide : max 1 (Fn.__qsort_r.counts 23).length≤14)
  exact ⟨w,out,_,(start.trans run).mono (by omega),state,regs,rsp,dw.trans (dz.trans dx),cw.trans (cz.trans cx),repair.change⟩

end ProvableZdr.Llama2c.Qsort
