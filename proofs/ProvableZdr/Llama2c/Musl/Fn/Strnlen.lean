import ProvableZdr.Llama2c.Musl.Fn.MemchrSearch
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals346

/-! Bounded execution of the musl strnlen wrapper and its real memchr call. -/

namespace ProvableZdr.Llama2c.Strnlen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
private theorem lookup : image.func "strnlen" = some (Fn.strnlen.ir place_strnlen) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.strnlen.fn,place_strnlen⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strnlen")) rfl

private noncomputable abbrev block (i : Nat) (f : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"strnlen",i,0,⟨v,f place_strnlen,m⟩,[]⟩

structure Context extends Call where
  stop : Nat

abbrev Slot := Fin 6
abbrev count (c : Context) := (word c.args 6).toNat
abbrev start (c : Context) := word c.args 7
abbrev returnPC : BitVec 64 := 0x40c483
def spills (c : Context) : List (Slot × BitVec 64) := [(1,word c.args 5),(2,word c.args 3),(4,returnPC)]
def initial (c : Context) := save c.toCall (spills c) c.mem
def finalSpills (c : Context) (extra : Bool) := if extra then spills c ++ [(5,word c.args 6)] else spills c

/-- The conditional move selects the pointer difference when the returned pointer is non-null. -/
def result (c : Context) : BitVec 64 :=
  if Memchr.answer (start c) (count c) c.stop = 0 then word c.args 6 else BitVec.ofNat 64 c.stop

theorem result_length (c : Context) (limit : c.stop ≤ count c)
    (nonnull : c.stop < count c → start c+BitVec.ofNat 64 c.stop ≠ 0) :
    result c = BitVec.ofNat 64 c.stop := by
  by_cases found : c.stop < count c
  · rw [result,Memchr.answer,ite_eq_left found,ite_eq_right (nonnull found)]
  · have eq : c.stop = count c := by omega
    simp [result,Memchr.answer,eq]

structure Data (c : Context) : Prop where
  span : Memchr.Span c.mem (start c) (count c) c.stop 0
  apart : ∀ i ≤ c.stop, i < count c → ∀ j ∈ ([1,2,4] : List Slot),
    Apart c.mem (start c + BitVec.ofNat 64 i) 1 (slot c.toCall j) 8
  scratch : ∀ j < c.stop, Memchr.aligned (start c+BitVec.ofNat 64 j) →
    ∀ i, j ≤ i → i ≤ c.stop → i < count c →
      Apart c.mem (start c+BitVec.ofNat 64 i) 1 (slot c.toCall (5 : Slot)) 8

private structure Args (c : Context) (u : Regs) : Prop where
  ptr : word u 7 = start c
  byte : word u 6 = 0
  len : word u 2 = word c.args 6
  bx : word u 3 = word c.args 6
  bp : word u 5 = start c
  sp : word u 4 = slot c.toCall (4 : Slot)
  r12 : word u 12 = word c.args 12
  r13 : word u 13 = word c.args 13
  r14 : word u 14 = word c.args 14
  r15 : word u 15 = word c.args 15
  ctrl : savedControls u = savedControls c.args

private theorem enter (c : Context) (room : Room 5 c.toCall) :
    ∃ u, (block 0 Fn.strnlen.b0 c.args c.mem).blockStep image = .ofOption (Thread.enterFn image "memchr" u (initial c)
      [.call "strnlen" 1 (some ⟨64,returnPC⟩)]) ∧ Args c u := by
  have wr (i : Slot) (h : i ≠ 0) := room.write i h
  rw [Thread.blockStep_enter lookup,Fn.strnlen.b0_eval]
  dsimp only
  simp only [image_code,writable_memStore_iff]
  erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 4 (by decide))]
  simp only [Thread.transfer_call_fn]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private def child (c : Context) (u : Regs) : Memchr.SearchCall := ⟨⟨u,initial c⟩,c.stop⟩

private theorem withScratch (c : Context) : save c.toCall (finalSpills c true) c.mem =
    memStore (initial c) (slot c.toCall (5 : Slot)) (word c.args 6) := by
  change save c.toCall (spills c ++ [(5,word c.args 6)]) c.mem = _
  rw [save_append]
  rfl

private theorem savedLoad (c : Context) (room : Room 5 c.toCall) (extra : Bool) (i : Slot) :
    memLoad (save c.toCall (finalSpills c extra) c.mem) (slot c.toCall i) 64 =
      readSaved i (finalSpills c extra) (memLoad c.mem (slot c.toCall i) 64) := by
  apply save_load _ room _ _ _ rfl
  intro pair mem
  cases extra
  · simp only [finalSpills,spills,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> dsimp only <;> decide
  · simp only [finalSpills,spills,↓reduceIte,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> dsimp only <;> decide

private theorem savedPC (c : Context) (room : Room 5 c.toCall) :
    memLoad (initial c) (slot c.toCall (4 : Slot)) 64 = returnPC := by
  exact savedLoad c room false 4

private theorem pre (c : Context) (u : Regs) (room : Room 5 c.toCall) (data : Data c) (a : Args c u) :
    Memchr.searchSpec.pre (child c u) u (initial c) := by
  have frame := save_kept c.toCall (spills c) c.mem
  have cnt : (child c u).count = count c := congrArg BitVec.toNat a.len
  have byte : (child c u).byte = 0 := by change (word u 6).setWidth 8 = 0; rw [a.byte]; rfl
  have sp : (child c u).rsp = slot c.toCall (4 : Slot) := a.sp
  have low : (child c u).ret = returnPC := by change memLoad (initial c) (word u 4) 64 = _; rw [a.sp,savedPC c room]
  have ret : (child c u).Returnable := ⟨sp ▸ frame.readable (room.read 4),by rw [low]; decide⟩
  have apart : ∀ i ≤ c.stop, i < count c → ∀ w ∈ ranges c.toCall (spills c),
      Apart c.mem (start c+BitVec.ofNat 64 i) 1 w.1 w.2 := by
    intro i hi inside w hw
    simp only [ranges,spills,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> apply data.apart i hi inside <;> decide
  refine ⟨⟨rfl,rfl⟩,?_,?_⟩
  · rw [cnt,byte,a.ptr]; exact data.span.kept frame apart
  · rw [cnt,a.ptr]
    have below : (child c u).rsp - 8 = slot c.toCall (5 : Slot) := by rw [sp]; change c.rsp-32-8 = c.rsp-40; bv_omega
    refine ⟨ret,?_⟩
    intro j hj aln
    refine ⟨⟨ret,?_,?_,?_⟩,?_⟩
    · rw [below]; exact frame.readable (room.read 5)
    · rw [below]; exact frame.writable (room.write 5 (by decide))
    · rw [below,sp]; exact Apart.of_space' frame.space (room.apart 4 5 (by decide))
    · intro i later hi inside
      rw [below]; exact Apart.of_space' frame.space (data.scratch j hj aln i later hi inside)


private theorem finish (c : Context) (v : Regs) (extra : Bool) (room : Room 5 c.toCall) (ret : c.Returnable)
    (sp : word v 4 = c.rsp-24) (ax : word v 0 = Memchr.answer (start c) (count c) c.stop)
    (bx : word v 3 = word c.args 6) (bp : word v 5 = start c)
    (r12 : word v 12 = word c.args 12) (r13 : word v 13 = word c.args 13)
    (r14 : word v 14 = word c.args 14) (r15 : word v 15 = word c.args 15) (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 9 (block 1 Fn.strnlen.b1 v (save c.toCall (finalSpills c extra) c.mem)) o ∧
      c.Returns o ∧ word o.values 0 = result c ∧ o.store = save c.toCall (finalSpills c extra) c.mem := by
  let m := save c.toCall (finalSpills c extra) c.mem
  have rd (i : Slot) : Readable m (slot c.toCall i) 8 :=
    (save_kept c.toCall (finalSpills c extra) c.mem).readable (room.read i)
  have target : memLoad m (slot c.toCall (0 : Slot)) 64 = c.ret := by
    dsimp only [m]
    rw [savedLoad c room extra 0]
    have z : c.rsp-0 = c.rsp := by bv_omega
    cases extra <;> change memLoad c.mem (c.rsp-0) 64 = c.ret <;> rw [z] <;> rfl
  have savedBX : memLoad m (slot c.toCall (2 : Slot)) 64 = word c.args 3 := by
    dsimp only [m]
    rw [savedLoad c room extra 2]
    cases extra <;> rfl
  have savedBP : memLoad m (slot c.toCall (1 : Slot)) 64 = word c.args 5 := by
    dsimp only [m]
    rw [savedLoad c room extra 1]
    cases extra <;> rfl
  have addr (j : Nat) (i : Slot) (eq : j+8*i.val=24) :
      Value.get 64 v[4]+BitVec.ofNat 64 j = slot c.toCall i := by
    change word v 4+BitVec.ofNat 64 j = _; rw [sp,slot]
    have combine := congrArg (BitVec.ofNat 64) eq
    rw [BitVec.ofNat_add] at combine
    bv_omega
  have endSP : Value.get 64 v[4]+32 = c.rsp+8 := by change word v 4+32 = _; rw [sp]; bv_omega
  have out : (if word v 0 ≠ 0 then word v 0 - word v 5 else word v 3) = result c := by
    rw [ax,bp,bx,result]
    by_cases found : c.stop < count c
    · rw [Memchr.answer,ite_eq_left found]
      by_cases z : start c+BitVec.ofNat 64 c.stop = 0
      · rw [ite_eq_right (not_not_intro z),ite_eq_left z]
      · rw [ite_eq_left z,ite_eq_right z]; bv_omega
    · rw [Memchr.answer,ite_eq_right found]; simp
  have done_ : ∃ o, (block 1 Fn.strnlen.b1 v m).blockStep image = .done o ∧ c.Returns o ∧ word o.values 0 = result c ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup,Fn.strnlen.b1_eval]
    erw [addr 8 2 (by decide),addr 16 1 (by decide),addr 24 0 (by decide)]
    rw [ite_eq_left (rd 2),ite_eq_left (rd 1),target,ite_eq_left (And.intro (rd 0) ret.2)]
    simp only [Thread.transfer_returned,Thread.ret_nil,BitVec.and_self,Refine.testFlags_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
    exact ⟨_,rfl,⟨rfl,endSP,savedBX,savedBP,r12,r13,r14,r15,ctrl⟩,out,rfl⟩
  obtain ⟨o,done_,post⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide : (Fn.strnlen.counts 1).length ≤ 9),post⟩

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Room 5 c.toCall ∧ Data c
  post c o := c.Returns o ∧ word o.values 0 = result c ∧ ∃ extra, o.store = save c.toCall (finalSpills c extra) c.mem

/-- The direct call to memchr includes its guarded return to 0x40c483. The
wrapper returns the limit on a miss and the distance to a non-null match. -/
theorem within : SatisfiesWithin image "strnlen" spec (fun c => 9*c.stop+71) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,room,data⟩
  change Context at c
  have entered : Thread.enterFn image "strnlen" c.args c.mem [] = some (block 0 Fn.strnlen.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  obtain ⟨u,edge,a⟩ := enter c room
  have before := pre c u room data a
  obtain ⟨o,⟨callee,mem,ax⟩,resume⟩ := StepsLe.call Memchr.search_within lookup edge before
  have pc : (child c u).ret = returnPC := by change memLoad (initial c) (word u 4) 64 = _; rw [a.sp,savedPC c room]
  have accepted : Frame.accepts (some ⟨64,returnPC⟩) o.tag = true := by rw [callee.1,pc]; rfl
  have here : Thread.enter image "strnlen" 1 o.values o.store [] = some (block 1 Fn.strnlen.b1 o.values o.store) := by
    simp [Thread.enter_of_func lookup,Fn.strnlen.ir]
  have path := resume _ accepted here
  obtain ⟨_,rsp,bx,bp,r12,r13,r14,r15,control⟩ := callee
  have sp : word o.values 4 = c.rsp-24 := by
    change word o.values 4 = word u 4+8 at rsp
    rw [rsp,a.sp]; change c.rsp-32+8 = _; bv_omega
  have output : word o.values 0 = Memchr.answer (start c) (count c) c.stop := by
    change word o.values 0 = Memchr.answer (word u 7) (word u 2).toNat c.stop at ax
    simpa only [a.ptr,a.len] using ax
  have writes : ∃ extra, o.store = save c.toCall (finalSpills c extra) c.mem := by
    rcases mem with m|m
    · exact ⟨false,m⟩
    · refine ⟨true,m.trans ?_⟩
      rw [withScratch]
      change memStore (initial c) (word u 4-8) (word u 3) = _
      have below : word u 4-8 = slot c.toCall (5 : Slot) := by rw [a.sp]; change c.rsp-32-8 = c.rsp-40; bv_omega
      rw [a.bx,below]
  obtain ⟨extra,stored⟩ := writes
  rw [stored] at path
  obtain ⟨z,ex,ret,val,mem⟩ := finish c o.values extra room ret sp output (bx.trans a.bx) (bp.trans a.bp)
    (r12.trans a.r12) (r13.trans a.r13) (r14.trans a.r14) (r15.trans a.r15) (control.trans a.ctrl)
  refine ⟨_,z,entered,(path.exec ex).mono ?_,ret,val,extra,mem⟩
  change 8 + (9*c.stop+53+1) + 9 ≤ 9*c.stop+71
  omega


end ProvableZdr.Llama2c.Strnlen
