import ProvableZdr.Llama2c.Musl.Fn.QsortData

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

private theorem sizeAddress {c} (stk : Stack c) {k : Nat} (hk : k ≤ 21) :
    ((header c).sizeSlot k).toNat = c.rsp.toNat-824+8*k := by
  have loc : ((header c).sp+64).toNat=c.rsp.toNat-888+64 := stk.localNat (by decide : 64 ≤ 888)
  have base := toNat_add_ofNat stk.tableRead.1 (by omega : 8*k<176)
  change ((header c).sp+64+BitVec.ofNat 64 (8*k)).toNat = _
  rw [base,loc]; have := stk.low; omega

private theorem pcSlot {c : Call} : (header c).sp-8 = slot c (112 : Slot) := by
  change c.rsp-888-8 = c.rsp-896; bv_omega

theorem siftReturnPC {c u v w m W pair keys} (stk : Stack c) (frame : KeptBytes c.mem m W)
    (args : SiftDispatch (header c) u keys v w (siftMem (header c) u m pair)) :
    (siftChild (header c) u keys w (siftMem (header c) u m pair)).ret = siftPC pair := by
  let t := header c
  have wr := frame.writable (stk.room.write 112 (by decide))
  change memLoad (siftMem t u m pair) (word w 4) 64=_
  rw [args.sp]
  apply memLoad_memStore_kernel code _ _ (by decide) (by decide)
  simp only [writable_memStore_iff]
  change Writable code m ((header c).sp-8) 8
  rw [pcSlot]; exact wr

theorem siftReady {c u earlier mask v w m W pair keys L} (stk : Stack c) (frame : KeptBytes c.mem m W)
    (d : Vocab c m keys L) (sizes : Sizes (header c) m) (shape : Shape u earlier mask)
    (end_ : u.endIdx ≤ 32000) (dir : v[22].get 1=0)
    (args : SiftDispatch (header c) u keys v w (siftMem (header c) u m pair)) :
    let z := siftMem (header c) u m pair
    Sift.siftContentsSpec.pre (siftChild (header c) u keys w z) w z := by
  let t := header c
  let z := siftMem t u m pair
  let sc := siftChild t u keys w z
  have push := siftFrame t u m pair
  have saved := frame.trans push
  have lower := stk.low
  have bot := stk.bot
  have inj := AllInjective.of_space frame.space stk.injective
  have after := d.afterStack stk inj push (by
    intro r hr; have bounds := siftStoreBounds stk hr; omega)
  have srsp : sc.rsp.toNat = c.rsp.toNat-896 := by
    change (word w 4).toNat = _
    rw [args.sp,pcSlot]; exact stk.slotNat 112
  have slow : 1328 ≤ sc.rsp.toNat := by omega
  have sb : sc.bottom.toNat = c.rsp.toNat-2224 := by
    change (sc.rsp-1328).toNat = _
    exact (rsp_sub_toNat slow).trans (by rw [srsp]; omega)
  have range : Sift.Stack sc := ⟨slow,saved.readable (stk.read.sub (by omega) (by omega)),
    saved.writable (stk.write.sub (by omega) (by omega)),AllInjective.of_space saved.space stk.injective⟩
  have data : Sift.Data sc := by
    refine ⟨shape.forest.bits.1,?_,?_,?_,?_,?_,?_,?_⟩
    · have := d.read.1; change t.base.toNat+16*u.endIdx ≤ _; change t.base.toNat+512000 ≤ _ at this; omega
    · have dis : t.base.toNat+512000 ≤ (bottom c).toNat ∨ (bottom c).toNat+2296 ≤ t.base.toNat := d.away
      change t.base.toNat+16*u.endIdx ≤ sc.bottom.toNat ∨ sc.bottom.toNat+1336 ≤ t.base.toNat
      omega
    · intro i _ hi; exact after.element i (Nat.lt_of_lt_of_le hi end_)
    · intro i _ hi; exact after.cellRead (Nat.lt_of_lt_of_le hi end_)
    · intro i _ hi; exact after.cellWrite (Nat.lt_of_lt_of_le hi end_)
    · intro i _ hi
      exact (after.strings i (Nat.lt_of_lt_of_le hi end_)).sub stk.read.1 (by omega) (by omega)
    · intro k hk
      have lp : sc.table.lp=t.sp+64 := args.lp
      dsimp only; rw [lp]
      obtain ⟨rd,val⟩ := sizes k hk
      have index := sizeAddress stk hk
      change Readable z (t.sizeSlot k) 8 ∧ memLoad z (t.sizeSlot k) 64=_ ∧ Apart z (t.sizeSlot k) 8 sc.bottom 1336
      refine ⟨push.readable rd,(push.load_disj inj rd.1 ?_).trans val,range.injective.apart rd.1 range.read.1 (Or.inr ?_)⟩
      · intro r hr
        have cut := siftStoreBounds stk hr
        have cap := stk.read.1
        exact ⟨by omega, Or.inr (show r.1.toNat+r.2 ≤ ((header c).sizeSlot k).toNat by omega)⟩
      · change sc.bottom.toNat+1336 ≤ ((header c).sizeSlot k).toNat; omega
  have pc : sc.ret=siftPC pair := siftReturnPC stk frame args
  exact ⟨⟨rfl,rfl⟩,args.args,range,data,by rw [pc]; cases pair <;> decide,by change w[22].get 1=0; rw [args.df]; exact dir⟩

noncomputable abbrev afterSiftSite (pair : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (siftResume pair) (if pair then Fn.__qsort_r.b17 else Fn.__qsort_r.b5) v m s

private theorem longestBound (t : Sift.Table) (n L : Nat) (cap : ∀ i < n, (t.words i).length ≤ L) :
    t.longest n ≤ L := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.max_le.mpr ⟨ih (fun j hj => cap j (by omega)),cap i (by omega)⟩

/-- Both sift calls and their checked continuations. The returned path describes
the exact 16-byte record rotation in the callee's entry memory. -/
theorem runSift {c u earlier mask v m W keys L} (pair : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (frame : KeptBytes c.mem m W) (fixed : Fixed c m)
    (d : Vocab c m keys L) (sizes : Sizes (header c) m) (shape : Shape u earlier mask)
    (end_ : u.endIdx ≤ 32000) (live : Live (header c) u mask v) (dir : v[22].get 1=0) :
    let t := header c
    let z := siftMem t u m pair
    ∃ (w : Regs) (o : Output Value KernelData Reg.count) (last : Tree) (path : List Nat),
      StepsLe image (26395+462*L) (siftSite pair v m s) (afterSiftSite pair o.values o.store s) ∧
      SiftDispatch t u keys v w z ∧
      let sc := siftChild t u keys w z
      sc.Returns o ∧ o.values[22]=v[22] ∧ Path u last path ∧ Sift.Descent sc.table u last ∧
      KeptBytes z o.store (sc.writes 1328 path) ∧ Sift.Rotated sc path o.store := by
  let t := header c
  let z := siftMem t u m pair
  obtain ⟨w,jump,args⟩ := dispatchSift pair keys s stk frame fixed live
  let sc := siftChild t u keys w z
  have pre := siftReady stk frame d sizes shape end_ dir args
  obtain ⟨o,⟨ret,df,last,path,tree,desc,kept,rot⟩,resume⟩ :=
    StepsLe.call (t := siftSite pair v m s) Sift.within_contents lookup jump pre
  have pc : sc.ret=siftPC pair := siftReturnPC stk frame args
  have accept : Frame.accepts (some ⟨64,siftPC pair⟩) o.tag=true := by rw [ret.1,pc]; cases pair <;> rfl
  have returned : Thread.enter image "__qsort_r" (siftResume pair) o.values o.store s =
      some (afterSiftSite pair o.values o.store s) := by
    cases pair <;> rw [Thread.enter_of_func lookup] <;> rfl
  have count : max 1 ((Fn.__qsort_r.counts (siftSite pair v m s).label).length - (siftSite pair v m s).index) ≤ 8 := by
    cases pair
    · exact (by decide : max 1 ((Fn.__qsort_r.counts 4).length-0) ≤ 8)
    · exact (by decide : max 1 ((Fn.__qsort_r.counts 16).length-0) ≤ 8)
  have maxLen : sc.table.longest u.endIdx ≤ L :=
    longestBound _ _ _ (fun i hi => d.short i (Nat.lt_of_lt_of_le hi end_))
  refine ⟨w,o,last,path,(resume _ accept returned).mono ?_,args,ret,df.trans args.df,tree,desc,kept,rot⟩
  change max 1 ((Fn.__qsort_r.counts (siftSite pair v m s).label).length-(siftSite pair v m s).index) + (21+22*(3*(7*sc.table.longest u.endIdx+30)+14)+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1))+8+1) ≤ _
  unfold Cycle.bound Memcpy.bound
  omega

/-- From the real __qsort_r entry through the first sift return, including
the branch that selects its call site on the release array. -/
theorem firstSift (c : Call) (stk : Stack c) (a : Args c) {keys L}
    (d : Vocab c c.mem keys L) (df : c.args[22].get 1=0) :
    let root : Tree := ⟨0,1⟩
    let t := header c
    let z := siftMem t root (loopMem c) false
    ∃ (start : Thread KernelData) (w : Regs) (o : Output Value KernelData Reg.count) (last : Tree) (p : List Nat),
      Thread.enterFn image "__qsort_r" c.args c.mem [] = some start ∧
      StepsLe image (26598+462*L) start (block 5 Fn.__qsort_r.b5 o.values o.store []) ∧
      o.values[22]=c.args[22] ∧ Path root last p ∧
      let sc := siftChild t root keys w z
      Sift.Descent sc.table root last ∧ KeptBytes z o.store (sc.writes 1328 p) ∧ Sift.Rotated sc p o.store := by
  let root : Tree := ⟨0,1⟩
  let m := loopMem c
  let t := header c
  have small : root.endIdx < 32000 := by decide
  obtain ⟨start,v,entry,steps,live,sizes,dir,_⟩ := enter c stk a
  obtain ⟨x,head,lx,dx,_⟩ := headTest v m [] live d.read.1 (Nat.le_of_lt small)
  rw [ite_eq_left small] at head
  obtain ⟨y,pair,ly,dy,_⟩ := pairTest x m [] lx seed
  rw [ite_eq_right (by decide)] at pair
  obtain ⟨u,choice,lu,_,du,_⟩ := choose y m [] ly seed (by decide) small sizes
  rw [ite_eq_left (by decide)] at choice
  have direction := du.trans (dy.trans (dx.trans dir))
  obtain ⟨w,o,last,p,call_,_,_,outDF,tree,descent,frame,rot⟩ :=
    runSift false [] stk (initialFrame c stk) (initialFixed c stk) (initialVocab d stk)
      sizes seed (Nat.le_of_lt small) lu (direction ▸ df)
  have g₁ := StepsLe.blockAt lookup head (by decide : max 1 (Fn.__qsort_r.counts 9).length ≤ 2)
  have g₂ := StepsLe.blockAt lookup pair (by decide : max 1 (Fn.__qsort_r.counts 10).length ≤ 4)
  have g₃ := StepsLe.blockAt lookup choice (by decide : max 1 (Fn.__qsort_r.counts 11).length ≤ 6)
  exact ⟨start,w,o,last,p,entry,((((steps.trans g₁).trans g₂).trans g₃).trans call_).mono (by omega),
    outDF.trans direction,tree,descent,frame,rot⟩

end ProvableZdr.Llama2c.Qsort
