import ProvableZdr.Llama2c.Musl.Fn.QsortSiftEffects

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- The caller writes its head, rank and two mask words in bytes 32..63.
Nested calls also write below the local RSP and in the vocabulary. -/
def loopWrites (c : Call) : List Range :=
  [(bottom c,1400),((header c).sp+32,32),((header c).base,512000)]

structure Locals (c : Call) (m : KernelData) : Prop where
  fixed : Fixed c m
  sizes : Sizes (header c) m
  maskRead : Readable m ((header c).sp+24) 8
  maskPtr : memLoad m ((header c).sp+24) 64=(header c).sp+48

theorem initialLocals (c : Call) (s : Stack c) : Locals c (loopMem c) := by
  have tab := (initialSizes c s).2
  have keep := initialFrame c s
  refine ⟨initialFixed c s,(initialSizes c s).1,keep.readable (s.localRead 24 8 (by decide)),?_⟩
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _
    (tab.writable ((setupFrame c).writable (s.localWrite 24 8 (by decide))))

private theorem fixedAway {c m keys L} (stk : Stack c) (d : Vocab c m keys L) {p n}
    (low : c.rsp.toNat-888 ≤ p.toNat) (high : p.toNat+n ≤ c.rsp.toNat+8)
    (dis : p.toNat+n ≤ c.rsp.toNat-856 ∨ c.rsp.toNat-824 ≤ p.toNat) :
    ∀ r ∈ loopWrites c, r.1.toNat+r.2 ≤ Memory.userLimit ∧ NumDisjoint (p,n) r := by
  intro r hr
  have sp := stk.bot; have lo := stk.low; have lim := stk.read.1
  have local_ : ((header c).sp+32).toNat=c.rsp.toNat-888+32 := stk.localNat (by decide : 32 ≤ 888)
  have sep : (header c).base.toNat+512000 ≤ (bottom c).toNat ∨ (bottom c).toNat+2296 ≤ (header c).base.toNat := d.away
  simp only [loopWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · dsimp only [NumDisjoint]; omega
  · dsimp only [NumDisjoint]; omega
  · exact ⟨d.read.1,by dsimp only [NumDisjoint]; omega⟩

theorem Locals.keep {c m out keys L} (locals : Locals c m) (stk : Stack c) (d : Vocab c m keys L)
    (inj : AllInjective m) (frame : KeptBytes m out (loopWrites c)) : Locals c out := by
  have lo := stk.low
  have kept {p n} (low : c.rsp.toNat-888 ≤ p.toNat) (high : p.toNat+n/8 ≤ c.rsp.toNat+8)
      (dis : p.toNat+n/8 ≤ c.rsp.toNat-856 ∨ c.rsp.toNat-824 ≤ p.toNat) (rd : Readable m p (n/8)) :
      memLoad out p n=memLoad m p n :=
    frame.load_disj inj rd.1 (fixedAway stk d low high dis)
  have ptr : ((header c).sp+24).toNat=c.rsp.toNat-888+24 := stk.localNat (by decide : 24 ≤ 888)
  refine ⟨?_,?_,frame.readable locals.maskRead,(kept (n:=64) (by omega) (by omega) (by omega) locals.maskRead).trans locals.maskPtr⟩
  · intro i hi
    have rd := (locals.fixed i hi).1
    have pos := stk.slotNat i
    unfold fixedSlot at hi
    exact ⟨frame.readable rd,(kept (n:=64) (p:=slot c i) (by omega) (by omega) (by omega) rd).trans (locals.fixed i hi).2⟩
  · intro i hi
    obtain ⟨rd,value⟩ := locals.sizes i hi
    have tab : ((header c).sp+64).toNat=c.rsp.toNat-888+64 := stk.localNat (by decide : 64 ≤ 888)
    have loc : ((header c).sizeSlot i).toNat=((header c).sp+64).toNat+8*i :=
      toNat_add_ofNat stk.tableRead.1 (by omega : 8*i<176)
    exact ⟨frame.readable rd,(kept (n:=64) (p:=(header c).sizeSlot i) (by omega) (by omega) (by omega) rd).trans value⟩

/-- Both sift call sites fit the write ranges common to every iteration. In
particular the size table and the three dispatch pointers remain readable. -/
theorem siftLoopFrame {c u keys L v w m out pair last p} (s : Stack c) (d : Vocab c m keys L)
    (end_ : u.endIdx ≤ 32000) (tree : Path u last p)
    (args : SiftDispatch (header c) u keys v w (siftMem (header c) u m pair))
    (changes : KeptBytes (siftMem (header c) u m pair) out
      ((siftChild (header c) u keys w (siftMem (header c) u m pair)).writes 1328 p)) :
    KeptBytes m out (loopWrites c) := by
  let t := header c
  let z := siftMem t u m pair
  let sc := siftChild t u keys w z
  have bot := s.bot; have lo := s.low; have cap := s.write.1
  have a : (t.sp+44).toNat=c.rsp.toNat-888+44 := s.localNat (by decide : 44 ≤ 888)
  have b : (t.sp+32).toNat=c.rsp.toNat-888+32 := s.localNat (by decide : 32 ≤ 888)
  have pc : (t.sp-8).toNat=c.rsp.toNat-896 := by
    rw [show t.sp-8 = slot c (112:Slot) by change c.rsp-888-8=c.rsp-896; bv_omega]
    exact s.slotNat 112
  have init := (KeptBytes.refl m (loopWrites c)).absorb (siftFrame t u m pair) (by
    intro r hr; simp only [siftStores,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ⟨_,.tail _ (.head _),show (t.sp+32).toNat ≤ (t.sp+44).toNat by omega,
        show (t.sp+44).toNat+4 ≤ (t.sp+32).toNat+32 by omega,show (t.sp+32).toNat+32 ≤ Memory.userLimit by omega⟩
    · exact ⟨_,.tail _ (.head _),Nat.le_refl _,show (t.sp+32).toNat+8 ≤ (t.sp+32).toNat+32 by omega,
        show (t.sp+32).toNat+32 ≤ Memory.userLimit by omega⟩
    · exact ⟨_,.head _,show (bottom c).toNat ≤ (t.sp-8).toNat by omega,
        show (t.sp-8).toNat+8 ≤ (bottom c).toNat+1400 by omega,show (bottom c).toNat+1400 ≤ Memory.userLimit by omega⟩)
  apply init.absorb changes
  intro r hr; change r ∈ sc.writes 1328 p at hr
  simp only [Sift.SiftCall.writes,List.mem_cons,List.mem_map,List.mem_range] at hr
  rcases hr with rfl | ⟨j,hj,rfl⟩
  · have sb : sc.bottom.toNat=c.rsp.toNat-2224 := siftStackLocation s args.sp
    exact ⟨_,.head _,show (bottom c).toNat ≤ sc.bottom.toNat by omega,
      show sc.bottom.toNat+1328 ≤ (bottom c).toNat+1400 by omega,show (bottom c).toNat+1400 ≤ Memory.userLimit by omega⟩
  · have valid := Nat.lt_of_lt_of_le (Sift.path_inside tree hj).2 end_
    have loc := d.cellNat valid
    exact ⟨_,.tail _ (.tail _ (.head _)),show (header c).base.toNat ≤ (cell (header c).base (Sift.pathIndex p j)).toNat by omega,
      show (cell (header c).base (Sift.pathIndex p j)).toNat+16 ≤ (header c).base.toNat+512000 by omega,d.read.1⟩

end ProvableZdr.Llama2c.Qsort
