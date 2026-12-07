import ProvableZdr.Llama2c.Musl.Fn.QsortSizes
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals476
import ProvableZdr.Llama2c.Img.Evals477

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

def header (c : Call) : Header := ⟨word c.args 7,c.rsp-888⟩
def bottom (c : Call) := c.rsp-2288
abbrev Slot := Fin 287

/-- The second trusted trinkle is called while the first call's two arguments
are still present. Its deepest scratch lies 2,288 bytes below the qsort_r return PC. -/
structure Stack (c : Call) : Prop where
  low : 2288 ≤ c.rsp.toNat
  read : Readable c.mem (bottom c) 2296
  write : Writable code c.mem (bottom c) 2288
  injective : AllInjective c.mem
  aligned : (c.rsp.toNat % 16)=8

theorem Stack.bot {c} (s : Stack c) : (bottom c).toNat=c.rsp.toNat-2288 := rsp_sub_toNat s.low

theorem Stack.slotNat {c} (s : Stack c) (i : Slot) : (slot c i).toNat=c.rsp.toNat-8*i.val :=
  rsp_sub_toNat (by have := s.low; have := i.isLt; omega)

theorem Stack.slotInside {c} (s : Stack c) (i : Slot) :
    (bottom c).toNat ≤ (slot c i).toNat ∧ (slot c i).toNat+8 ≤ (bottom c).toNat+2296 := by
  rw [s.bot,s.slotNat]; have := i.isLt; have := s.low; omega

theorem Stack.room {c} (s : Stack c) : Room 286 c := by
  have read (i : Slot) := s.read.sub (s.slotInside i).1 (s.slotInside i).2
  refine ⟨read,?_,?_⟩
  · intro i pos
    apply s.write.sub (s.slotInside i).1
    have ne : i.val≠0 := fun eq => pos (Fin.ext eq)
    rw [s.bot,s.slotNat]; have := s.low; have := i.isLt; omega
  · intro i j diff
    apply s.injective.apart (read i).1 (read j).1
    change (slot c i).toNat+8 ≤ (slot c j).toNat ∨ (slot c j).toNat+8 ≤ (slot c i).toNat
    simp only [s.slotNat]
    have ne : i.val≠j.val := fun eq => diff (Fin.ext eq)
    have := i.isLt; have := j.isLt; have := s.low; omega

theorem localSlot (c : Call) (o : Nat) (i : Slot) (eq : o+8*i.val=888) :
    (header c).sp+BitVec.ofNat 64 o=slot c i := by
  have totals := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at totals
  change c.rsp-888+_=c.rsp-_; bv_omega

def initWords (c : Call) : List (Slot × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),
   (5,word c.args 5),(6,word c.args 3),(110,0x40c08c),(109,0x401560)]

structure Args (c : Call) : Prop where
  count : word c.args 6=32000
  width : word c.args 2=16
  cmp : word c.args 1=0x40c08c
  ctx : word c.args 8=0x401560

def setupMem (c : Call) := save c (initWords c) c.mem
def loopMem (c : Call) := memStore (tableMem (header c) (setupMem c)) ((header c).sp+24) ((header c).sp+48)

set_option maxRecDepth 8192 in
private theorem enterSetup (c : Call) (s : Stack c) (a : Args c) :
    ∃ v, (block 0 Fn.__qsort_r.b0 c.args c.mem []).blockStep image = .next (block 1 Fn.__qsort_r.b1 v (setupMem c) []) ∧
      word v 4=(header c).sp ∧ word v 7=(header c).base ∧ word v 2=16 ∧ word v 6=512000 ∧
      v[22]=c.args[22] ∧ savedControls v=savedControls c.args := by
  have wr (i : Slot) (nz : i≠0) := s.room.write i nz
  have count : c.args[6].get 64=32000 := a.count
  have width : c.args[2].get 64=16 := a.width
  have cmp : c.args[1].get 64=0x40c08c := a.cmp
  have ctx : c.args[8].get 64=0x401560 := a.ctx
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b0_eval]
  dsimp only
  simp only [image_code,writable_memStore_iff,count,width,cmp,ctx]
  erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
    ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide)),
    ite_eq_left (wr 110 (by decide)),ite_eq_left (wr 109 (by decide))]
  have test : ((testFlags ((32000:BitVec 64)*16 &&& 32000*16)).ZF.getD false)=false := by decide
  simp only [test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
    Fn.__qsort_r.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,rfl,rfl,a.width,rfl,rfl,rfl⟩

theorem Stack.localNat {c : Call} (s : Stack c) {o : Nat} (inside : o ≤ 888) :
    ((header c).sp+BitVec.ofNat 64 o).toNat=c.rsp.toNat-888+o := by
  have lo := s.low; have b := s.bot; have cap := s.read.1
  have sp : (header c).sp.toNat=c.rsp.toNat-888 := rsp_sub_toNat (by omega : 888 ≤ c.rsp.toNat)
  rw [toNat_add_ofNat (n:=889) (by omega) (by omega),sp]

theorem Stack.tableRead {c : Call} (s : Stack c) : Readable c.mem ((header c).sp+64) 176 := by
  have loc := s.localNat (show 64 ≤ 888 by decide); have lo := s.low; have b := s.bot
  change ((header c).sp+64).toNat=c.rsp.toNat-888+64 at loc
  apply s.read.sub <;> omega

theorem Stack.tableWrite {c : Call} (s : Stack c) : Writable code c.mem ((header c).sp+64) 176 := by
  have loc := s.localNat (show 64 ≤ 888 by decide); have lo := s.low; have b := s.bot
  change ((header c).sp+64).toNat=c.rsp.toNat-888+64 at loc
  apply s.write.sub <;> omega

theorem Stack.tableAligned {c : Call} (s : Stack c) : Nat.mod ((header c).sp+64).toNat 16=0 := by
  have loc := s.localNat (show 64 ≤ 888 by decide); have lo := s.low; have alignment := s.aligned
  change ((header c).sp+64).toNat=c.rsp.toNat-888+64 at loc
  change HMod.hMod ((header c).sp+64).toNat 16=0
  omega

theorem setupFrame (c : Call) : KeptBytes c.mem (setupMem c) (ranges c (initWords c)) := save_kept ..

theorem initialSizes (c : Call) (s : Stack c) :
    Sizes (header c) (loopMem c) ∧
      KeptBytes (setupMem c) (tableMem (header c) (setupMem c)) [((header c).sp+64,176)] := by
  let t := header c
  have k := setupFrame c
  obtain ⟨sizes,frame⟩ := sizeTable t (setupMem c) (k.readable s.tableRead) (k.writable s.tableWrite)
    (AllInjective.of_space k.space s.injective)
  refine ⟨?_,frame⟩
  have store := KeptBytes.store (tableMem t (setupMem c)) (t.sp+24) (t.sp+48)
  have inj := AllInjective.of_space frame.space (AllInjective.of_space k.space s.injective)
  have addr : (t.sp+24).toNat=c.rsp.toNat-888+24 := s.localNat (by decide : 24 ≤ 888)
  have base : (t.sp+64).toNat=c.rsp.toNat-888+64 := s.localNat (by decide : 64 ≤ 888)
  intro i hi
  obtain ⟨read,value⟩ := sizes i hi
  have index : (t.sizeSlot i).toNat=(t.sp+64).toNat+8*i := toNat_add_ofNat s.tableRead.1 (by omega : 8*i<176)
  refine ⟨store.readable read,(store.load_disj inj read.1 ?_).trans value⟩
  intro r hr; rw [List.mem_singleton] at hr; subst r
  refine ⟨?_,Or.inr (show (t.sp+24).toNat+8 ≤ (t.sizeSlot i).toNat by omega)⟩
  change (t.sp+24).toNat+8 ≤ Memory.userLimit; have lim : (t.sp+64).toNat+176 ≤ Memory.userLimit := s.tableRead.1; omega

/-- Setup, both Leonardo seeds, twenty size-table iterations, and the first
outer-loop header. The width and count are the frozen 16 and 32,000. -/
theorem enter (c : Call) (s : Stack c) (a : Args c) :
    ∃ start w, Thread.enterFn image "__qsort_r" c.args c.mem []=some start ∧
      StepsLe image 191 start (block 9 Fn.__qsort_r.b9 w (loopMem c) []) ∧
      Live (header c) ⟨0,1⟩ 1 w ∧ Sizes (header c) (loopMem c) ∧
      w[22]=c.args[22] ∧ savedControls w=savedControls c.args := by
  obtain ⟨v,open_,sp,base,width,total,df,ctrl⟩ := enterSetup c s a
  let t := header c
  let m := tableMem t (setupMem c)
  have frame := setupFrame c
  have rd := frame.readable s.tableRead
  have wr := frame.writable s.tableWrite
  obtain ⟨u,fill,h⟩ := Leonardo.release_table v (setupMem c) [] width total (sp ▸ wr) (sp ▸ s.tableAligned)
  rw [sp] at fill
  have use : StepsLe image 172 (block 1 Fn.__qsort_r.b1 v (setupMem c) []) (block 3 Fn.__qsort_r.b3 u m []) := fill
  have us : u[4].get 64=t.sp := (congrArg (Value.get 64) h.stack).trans sp
  have ub : word u 7=t.base := (congrArg (Value.get 64) h.base).trans base
  have top : word u 5=cell t.base 31999 := h.lastElement.trans (by rw [base]; rfl)
  have init := initialSizes c s
  have slotW : Writable code m (t.sp+24) 8 := by
    rw [show t.sp+24=slot c (108:Slot) from localSlot c 24 108 (by decide)]
    exact init.2.writable (frame.writable (s.room.write 108 (by decide)))
  have final_ : ∃ w, (block 3 Fn.__qsort_r.b3 u m []).blockStep image = .next (block 9 Fn.__qsort_r.b9 w (loopMem c) []) ∧
      Live t ⟨0,1⟩ 1 w ∧ w[22]=u[22] ∧ savedControls w=savedControls u := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b3_eval]
    simp only [us,image_code,slotW,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨us,?_,top,rfl,rfl,rfl,h.width,rfl⟩,rfl,rfl⟩
    exact ub.trans (by change t.base=t.base+BitVec.ofNat 64 0; exact (BitVec.add_zero _).symm)
  obtain ⟨w,step,live,dw,cw⟩ := final_
  refine ⟨block 0 Fn.__qsort_r.b0 c.args c.mem [],w,?_,?_,live,init.1,dw.trans (h.df.trans df),cw.trans (h.controls.trans ctrl)⟩
  · rw [Thread.enterFn_of_func lookup]; rfl
  · exact ((StepsLe.blockAt lookup open_ (by decide : max 1 (Fn.__qsort_r.counts 0).length ≤ 12)).trans use).trans
      (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__qsort_r.counts 3).length ≤ 7))

end ProvableZdr.Llama2c.Qsort
