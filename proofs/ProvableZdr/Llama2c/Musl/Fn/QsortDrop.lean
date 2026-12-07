import ProvableZdr.Llama2c.Musl.Fn.QsortExtractGate
import ProvableZdr.Llama2c.Img.Evals483
import ProvableZdr.Llama2c.Img.Evals484

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

local macro "local_jump" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some])

theorem extractScan {t u mask v m gap} (s : List (Frame KernelData)) (reg : Extract t u mask v)
    (pos : 0<gap) (small : gap≤21) (nz : BitVec.ofNat 64 mask-1≠0)
    (scan : lowestSetBit (BitVec.ofNat 64 mask-1)=gap) :
    ∃ w, (block 29 Fn.__qsort_r.b29 v m s).blockStep image=.next (block 31 Fn.__qsort_r.b31 w m s) ∧
      Extract t u mask w ∧ (word w 2).setWidth 32=BitVec.ofNat 32 gap ∧
      (word w 6).setWidth 32=BitVec.ofNat 32 gap ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have gn : BitVec.ofNat 32 gap≠0 := by
    intro eq; have h := congrArg BitVec.toNat eq; change HMod.hMod gap (2^32)=0 at h; omega
  have low : v[3].get 64=BitVec.ofNat 64 mask := reg.low
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b29_eval]
  simp only [low,nz,scan,↓reduceIte,BitVec.setWidth_ofNat_of_le (by decide : 32≤64),BitVec.and_self,
    Refine.testFlags_ZF,beq_eq_false_iff_ne.mpr gn,Bool.not_false]
  local_jump
  obtain ⟨sp,head,rank,lo,hi,width,lp⟩ := reg
  refine ⟨_,rfl,⟨sp,head,rank,lo,hi,width,lp⟩,?_,?_,rfl,rfl⟩
  · exact BitVec.setWidth_ofNat_of_le (by decide : 32≤64) gap
  · change ((BitVec.ofNat 32 gap).setWidth 64).setWidth 32=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq]

/-- BSF selects the earlier tree, the 32-bit rank addition and two-word shift
restore its mask, and the pointer subtraction consumes the one-record tree. -/
theorem extractDrop {t u prev rest mask v m} (s : List (Frame KernelData)) (reg : Extract t u mask v)
    (sh : Shape u (prev::rest) mask) (leaf : u.rank≤1) :
    ∃ next w, Shape prev rest next ∧ prev.endIdx+1=u.endIdx ∧
      StepsLe image 32 (block 29 Fn.__qsort_r.b29 v m s) (extractSite prev rest w m s) ∧
      Extract t prev next w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  obtain ⟨next,shape,adj,lt,eq⟩ := drop sh
  let gap := prev.rank-u.rank
  obtain ⟨_,nz,pos,small,bs,shift⟩ := uncons_bits shape.forest lt
  rw [←eq] at nz bs shift
  obtain ⟨x,scan,reg',rd,rs,dx,cx⟩ := extractScan s reg pos small nz bs
  have gapVal : (BitVec.ofNat 32 gap).toNat=gap := Nat.mod_eq_of_lt (by omega)
  have edx : (x[2].get 64).setWidth 32=BitVec.ofNat 32 gap := rd
  have esi : (x[6].get 64).setWidth 32=BitVec.ofNat 32 gap := rs
  have rank : (x[10].get 64).setWidth 32=BitVec.ofNat 32 u.rank := reg'.rank
  have sum : BitVec.ofNat 32 u.rank+BitVec.ofNat 32 gap=BitVec.ofNat 32 prev.rank := by
    rw [←BitVec.ofNat_add]; congr 1; dsimp [gap]; omega
  have second : ∃ y, (block 31 Fn.__qsort_r.b31 x m s).blockStep image=.next (block 35 Fn.__qsort_r.b35 y m s) ∧
      y[4]=x[4] ∧ y[7]=x[7] ∧ y[3]=x[3] ∧ y[13]=x[13] ∧ y[14]=x[14] ∧ y[15]=x[15] ∧
      y[2]=x[2] ∧ y[6]=x[6] ∧ (word y 10).setWidth 32=BitVec.ofNat 32 prev.rank ∧
      y[22]=x[22] ∧ savedControls y=savedControls x := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b31_eval]
    have less : (BitVec.ofNat 32 gap).toNat<(63:BitVec 32).toNat := by rw [gapVal]; change gap<63; omega
    simp only [edx,esi,rank,sum,Refine.cmpSpec_CF,less,decide_true,Bool.true_or,↓reduceIte]
    local_jump
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
    change ((BitVec.ofNat 32 prev.rank).setWidth 64).setWidth 32=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq]
  obtain ⟨y,test,ysp,yhd,ylo,yhi,ywid,ylp,_,ys,yr,dy,cy⟩ := second
  have ylow : y[3].get 64=BitVec.ofNat 64 mask := ylo ▸ reg'.low
  have yhigh : y[13].get 64=0 := yhi ▸ reg'.high
  have ycount : (y[6].get 64).setWidth 32=BitVec.ofNat 32 gap := ys ▸ esi
  have count : shiftCount 64 (BitVec.ofNat 8 gap)=gap := by change HMod.hMod (HMod.hMod gap (2^8)) 64=gap; omega
  have sz : size u.rank=1 := by have h := leafGeometry leaf; unfold Tree.endIdx at h; omega
  have spY : word y 4=t.sp := (congrArg (Value.get 64) ysp).trans reg'.sp
  have lpY : word y 15=t.sp+64 := (congrArg (Value.get 64) ylp).trans reg'.lp
  have widthY : word y 14=16 := (congrArg (Value.get 64) ywid).trans reg'.width
  have left : word y 7-word y 14=cell t.base prev.root := by
    have h : word y 7=cell t.base u.root := (congrArg (Value.get 64) yhd).trans reg'.head
    rw [h,widthY]; have address := stepson_address adj t.base; rw [sz] at address; exact address
  have third : ∃ z, (block 35 Fn.__qsort_r.b35 y m s).blockStep image=.next (block 36 Fn.__qsort_r.b36 z m s) ∧
      word z 4=t.sp ∧ word z 7-word z 14=cell t.base prev.root ∧ (word z 10).setWidth 32=BitVec.ofNat 32 prev.rank ∧
      word z 3=BitVec.ofNat 64 next ∧ word z 13=0 ∧ word z 14=16 ∧ word z 15=t.sp+64 ∧
      z[22]=y[22] ∧ savedControls z=savedControls y := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b35_eval]
    have zeroL (k : Nat) : (0 : BitVec 64) <<< k=0 := BitVec.zero_shiftLeft k
    have zeroR (k : Nat) : (0 : BitVec 64) >>> k=0 := BitVec.zero_ushiftRight
    simp only [ylow,yhigh,ycount,BitVec.setWidth_ofNat_of_le (by decide : 8≤32),count,zeroL,zeroR]
    local_jump
    refine ⟨_,rfl,spY,left,yr,?_,rfl,widthY,lpY,rfl,rfl⟩
    exact BitVec.or_zero.trans shift
  obtain ⟨z,shr,sp,hd,rk,low,high,width,lp,dz,cz⟩ := third
  have last : ∃ a, (block 36 Fn.__qsort_r.b36 z m s).blockStep image=.next (block 37 Fn.__qsort_r.b37 a m s) ∧
      Extract t prev next a ∧ a[22]=z[22] ∧ savedControls a=savedControls z := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b36_eval]; local_jump
    exact ⟨_,rfl,⟨sp,hd,rk,low,high,width,lp⟩,rfl,rfl⟩
  obtain ⟨a,back,ra,da,ca⟩ := last
  obtain ⟨w,ready,rw_,dw,cw⟩ := extractPrepare s ra shape
  have s₁ := StepsLe.blockAt lookup scan (by decide : max 1 (Fn.__qsort_r.counts 29).length≤5)
  have s₂ := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__qsort_r.counts 31).length≤3)
  have s₃ := StepsLe.blockAt lookup shr (by decide : max 1 (Fn.__qsort_r.counts 35).length≤8)
  have s₄ := StepsLe.blockAt lookup back (by decide : max 1 (Fn.__qsort_r.counts 36).length≤1)
  exact ⟨next,w,shape,adj ▸ (leafGeometry leaf).symm,((((s₁.trans s₂).trans s₃).trans s₄).trans ready).mono (by decide),
    rw_,dw.trans (da.trans (dz.trans (dy.trans dx))),cw.trans (ca.trans (cz.trans (cy.trans cx)))⟩

end ProvableZdr.Llama2c.Qsort
