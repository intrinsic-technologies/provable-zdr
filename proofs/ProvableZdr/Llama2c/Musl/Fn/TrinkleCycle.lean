import ProvableZdr.Llama2c.Musl.Fn.TrinkleRotation

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

theorem cycleReady (c : TrinkleCall) (stack : Stack c) (data : Data c)
    {path : List Nat} {last v w m} (positive : 1 ≤ path.length) (maxN : path.length ≤ 22) (unique : path.Nodup)
    (inside : ∀ i ∈ path, last.root ≤ i ∧ i < c.root.endIdx) (args : RotationArgs c last path v w)
    (df : v[22].get 1 = 0) (layout : Layout c.table m) (stored : Recorded c.table m path)
    (search : KeptBytes c.entryMem m c.table.writes) :
    (cycleSpec image.code).pre (c.cycleCtx path w m) w (c.rotationMem m) := by
  let cc := c.cycleCtx path w m
  have frame := rotationFrame stack search
  have n : cc.n = path.length := args.count
  have width : cc.width = 16 := by change (word w 7).toNat = _; rw [args.width]; rfl
  have ar : cc.ar = c.table.sp+80 := args.ar
  have sp : cc.call.rsp = c.table.sp-8 := args.sp
  have base : cc.call.rsp-304 = c.bottom := by rw [sp]; change c.rsp-1048-8-304 = c.rsp-1360; bv_omega
  have stackLow := stack.low
  have b := stack.bottomNat
  have a := stack.arrayNat
  have sz : cc.ar.toNat + 8*(cc.n+1) ≤ c.bottom.toNat+1360 := by rw [ar,n,a,b]; omega
  have start : c.bottom.toNat ≤ cc.ar.toNat := by rw [ar,a,b]; omega
  have footprint : cc.ar.toNat + 8*(cc.n+1) ≤ c.bottom.toNat+1384 := by omega
  have guard : memLoad (c.rotationMem m) cc.call.rsp 64 = 0x4105e3 := by
    rw [sp]
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (layout.write .pc)
  have saved : Recorded c.table (c.rotationMem m) path :=
    stored.keep layout maxN (spots := [.pc]) (KeptBytes.store ..) (by simp)
  change (cycleSpec image.code).pre cc w (c.rotationMem m)
  refine ⟨⟨rfl,rfl⟩, AllInjective.of_space frame.space stack.injective, ?_, n ▸ positive,
    (by rw [n]; omega), (by rw [sp, stack.rotationSP]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w[22].get 1 = 0; rw [args.df, df]
  · rw [base]; exact frame.readable (stack.read.sub (Nat.le_refl _) (by omega))
  · rw [base]; exact frame.writable (stack.write.sub (Nat.le_refl _) (by omega))
  · change (memLoad (c.rotationMem m) cc.call.rsp 64).toNat < _
    rw [guard]; decide
  · exact frame.readable (stack.read.sub start footprint)
  · exact frame.writable (stack.write.sub start sz)
  · rw [base,ar]; exact Or.inl (by change c.bottom.toNat+312 ≤ (c.table.sp+80).toNat; omega)
  · intro i hi
    rw [n] at hi
    have ix := inside _ (pathIndex_mem hi)
    have rec_ := (saved i hi).trans (congrArg (cell c.base) (pathIndex_eq hi).symm)
    rw [ar, pathSlot_addr, width]
    have dis : (cell c.base (pathIndex path i)).toNat+16 ≤ c.bottom.toNat ∨
        c.bottom.toNat+1384 ≤ (cell c.base (pathIndex path i)).toNat := data.cellApart ix.2
    refine ⟨rec_, frame.readable (data.read _ ix.2), frame.writable (data.write _ ix.2), ?_, ?_⟩
    · rw [base]
      rcases dis with before | after
      · exact Or.inr before
      · exact Or.inl (by change c.bottom.toNat+312 ≤ (cell c.base (pathIndex path i)).toNat;
                         change c.bottom.toNat+1384 ≤ _ at after; omega)
    · rcases dis with before | after
      · exact Or.inr (by change (cell c.base (pathIndex path i)).toNat+16 ≤ (c.table.sp+80).toNat;
                         change _ ≤ c.bottom.toNat at before; omega)
      · exact Or.inl (by change (c.table.sp+80).toNat+8*(cc.n+1) ≤ (cell c.base (pathIndex path i)).toNat;
                         change c.bottom.toNat+1384 ≤ _ at after; rw [ar] at footprint; omega)
  · intro i hi j hj diff
    rw [n] at hi hj
    have distinct := pathIndex_ne unique hi hj diff
    have ai := data.cellNat (inside _ (pathIndex_mem hi)).2
    have aj := data.cellNat (inside _ (pathIndex_mem hj)).2
    rw [width]
    change (cell c.base (pathIndex path i)).toNat+16 ≤ (cell c.base (pathIndex path j)).toNat ∨
      (cell c.base (pathIndex path j)).toNat+16 ≤ (cell c.base (pathIndex path i)).toNat
    omega

structure AfterCycle (c : TrinkleCall) (last : Tree) (v w : Regs) : Prop where
  sp : word w 4=c.table.sp
  head : word w 3=cell c.base last.root
  rank : (word w 12).setWidth 32=BitVec.ofNat 32 last.rank
  width : word w 14=16
  df : w[22]=v[22]
  ctrl : savedControls w=savedControls v

/-- Execute the call and the checked return to the last block of trinkle.
The output includes the content of every rotated record, not just its pointer. -/
theorem rotate (c : TrinkleCall) (s : Stack c) (d : Data c) {last p mask v m}
    (live : AtTree c.table last mask p.length v) (count : Counted c.table m p.length)
    (positive : 1 ≤ p.length) (small : p.length ≤ 22) (unique : p.Nodup)
    (inside : ∀ i ∈ p, last.root ≤ i ∧ i<c.root.endIdx) (df : v[22].get 1=0)
    (state : State c.table m p) (search : KeptBytes c.entryMem m c.table.writes) :
    ∃ (w : Regs) (o : Output Value KernelData Reg.count), StepsLe image (2+(4+(Cycle.bound (Memcpy.bound 256) 16 p.length+1)))
      (block 21 Fn.trinkle.b21 v m []) (block 23 Fn.trinkle.b23 o.values o.store []) ∧
      RotationArgs c last p v w ∧ AfterCycle c last v o.values ∧
      KeptBytes (c.rotationMem m) o.store (cycleWrites (c.cycleCtx p w m)) ∧
      Cycle.Records (c.cycleCtx p w m) o.store p.length := by
  obtain ⟨u,w,step,call_,args⟩ := rotationCall c live count state.layout small
  have ok := cycleReady c s d positive small unique inside args df state.layout state.pathWords search
  obtain ⟨o,⟨⟨ret,keepDF,frame⟩,content⟩,resume⟩ := StepsLe.call cycle_contents_within lookup call_ ok
  have pc : (c.cycleCtx p w m).call.ret=0x4105e3 := by
    change memLoad (c.rotationMem m) (word w 4) 64=_
    rw [args.sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (state.layout.write .pc)
  have accep : Frame.accepts (some ⟨64,0x4105e3⟩) o.tag=true := by rw [ret.1,pc]; rfl
  have ent : Thread.enter image "trinkle" 23 o.values o.store []=some (block 23 Fn.trinkle.b23 o.values o.store []) := by
    simp [Thread.enter_of_func lookup,Fn.trinkle.ir]
  have n : (c.cycleCtx p w m).n=p.length := args.count
  have width : (c.cycleCtx p w m).width=16 := by change (word w 7).toNat=16; rw [args.width]; rfl
  have sp := ret.2.1
  change word o.values 4=word w 4+8 at sp
  rw [args.sp,BitVec.sub_add_cancel] at sp
  obtain ⟨rbx,_,r12,_,r14,_,ctrl⟩ := ret.2.2
  exact ⟨w,o,step.trans ((resume _ accep ent).mono (by
    change max 1 (Fn.trinkle.counts 22).length+(Cycle.bound _ _ _+1) ≤ _
    rw [width,n]; exact Nat.add_le_add_right (by decide) _)),args,
    ⟨sp,rbx.trans args.head,(congrArg (BitVec.setWidth 32) r12).trans args.rank,r14.trans args.savedWidth,
      keepDF.trans args.df,ctrl.trans args.ctrl⟩,frame,n ▸ content (by rw [width]; decide)⟩

end ProvableZdr.Llama2c.Trinkle
