import ProvableZdr.Llama2c.Musl.Fn.Strchrnul
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals342

/-! The public strchr wrapper tests the byte returned by its guarded __strchrnul call. -/

namespace ProvableZdr.Llama2c.Strchr
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords
open Strchrnul (Context Ptr Offset needle start)

set_option maxRecDepth 8192 in
private theorem lookup : image.func "strchr" = some (Fn.strchr.ir place_strchr) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.strchr.fn,place_strchr⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strchr")) rfl

private noncomputable abbrev block (i : Nat) (f : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"strchr",i,0,⟨v,f place_strchr,m⟩,[]⟩

abbrev Slot := Fin 5
abbrev returnPC : Ptr := 0x40c280
abbrev address (c : Context) := Offset (start c) c.stop
abbrev argument (c : Context) := ((word c.args 6).setWidth 32).setWidth 64
def result (c : Context) := if memLoad c.mem (address c) 8 = needle c then address c else 0

def initialSlots (c : Context) : List (Slot × Ptr) := [(1,word c.args 3),(2,returnPC)]
def childSlots (c : Context) : List (Slot × Ptr) :=
  (3,argument c) :: (if needle c = 0 then [(4,Strchrnul.returnPC)] else [])
def finalSlots (c : Context) := initialSlots c ++ childSlots c
def initial (c : Context) := save c.toCall (initialSlots c) c.mem
def finalStore (c : Context) := save c.toCall (finalSlots c) c.mem

/-- Only the stack slots written for this needle require physical separation from the scanned bytes. -/
structure Data (c : Context) : Prop where
  span : Strchrnul.Span c.mem (start c) c.stop (needle c)
  apart : ∀ i ≤ c.stop, ∀ k ∈ finalSlots c, Apart c.mem (Offset (start c) i) 1 (slot c.toCall k.1) 8

private structure Args (c : Context) (u : Regs) : Prop where
  ptr : word u 7 = start c
  key : word u 6 = word c.args 6
  bx : word u 3 = argument c
  sp : word u 4 = slot c.toCall (2 : Slot)
  bp : word u 5 = word c.args 5
  r12 : word u 12 = word c.args 12
  r13 : word u 13 = word c.args 13
  r14 : word u 14 = word c.args 14
  r15 : word u 15 = word c.args 15
  ctrl : savedControls u = savedControls c.args

private theorem enter (c : Context) (room : Room 4 c.toCall) :
    ∃ u, (block 0 Fn.strchr.b0 c.args c.mem).blockStep image =
      .ofOption (Thread.enterFn image "__strchrnul" u (initial c) [.call "strchr" 1 (some ⟨64,returnPC⟩)]) ∧ Args c u := by
  rw [Thread.blockStep_enter lookup,Fn.strchr.b0_eval]
  dsimp only
  simp only [image_code,writable_memStore_iff]
  erw [ite_eq_left (room.write 1 (by decide)),ite_eq_left (room.write 2 (by decide))]
  simp only [Thread.transfer_call_fn]
  exact ⟨_,rfl,⟨rfl,rfl,BitVec.setWidth_eq _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private def child (c : Context) (u : Regs) : Context := ⟨⟨u,initial c⟩,c.stop⟩

private theorem nonzeroSlots (c : Context) : ∀ k ∈ finalSlots c, k.1 ≠ 0 := by
  intro k hk
  by_cases z : needle c = 0 <;> simp only [finalSlots,initialSlots,childSlots,z,↓reduceIte,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hk
  · rcases hk with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  · rcases hk with rfl|rfl|rfl <;> dsimp only <;> decide

private theorem pcValue (c : Context) (room : Room 4 c.toCall) : memLoad (initial c) (slot c.toCall (2 : Slot)) 64 = returnPC := by
  have ok : ∀ k ∈ initialSlots c, k.1 ≠ 0 := fun k hk => nonzeroSlots c k (List.mem_append_left _ hk)
  exact save_load c.toCall room 2 (initialSlots c) c.mem rfl ok

private theorem pre (c : Context) (u : Regs) (a : Args c u) (room : Room 4 c.toCall) (data : Data c) :
    Strchrnul.spec.pre (child c u) u (initial c) := by
  have frame : KeptBytes c.mem (initial c) (ranges c.toCall (initialSlots c)) := save_kept c.toCall _ c.mem
  have ptr : start (child c u) = start c := a.ptr
  have byte : needle (child c u) = needle c := congrArg (BitVec.setWidth 8) a.key
  have sp : (child c u).rsp = slot c.toCall (2 : Slot) := a.sp
  have pc : (child c u).ret = returnPC := by change memLoad (initial c) (word u 4) 64 = _; rw [a.sp,pcValue c room]
  have ret : (child c u).Returnable := ⟨sp ▸ frame.readable (room.read 2),by rw [pc]; decide⟩
  have below : (child c u).rsp-8 = slot c.toCall (3 : Slot) := by rw [sp]; change c.rsp-16-8 = c.rsp-24; bv_omega
  have nested : (child c u).rsp-16 = slot c.toCall (4 : Slot) := by rw [sp]; change c.rsp-16-16 = c.rsp-32; bv_omega
  have pc3 : (3,argument c) ∈ finalSlots c := List.mem_append_right _ List.mem_cons_self
  refine ⟨⟨rfl,rfl⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [ptr,byte]
    apply data.span.kept frame
    intro i hi r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact data.apart i hi k (List.mem_append_left _ hk)
  · refine ⟨ret,?_,?_,?_⟩
    · rw [below]; exact frame.readable (room.read 3)
    · rw [below]; exact frame.writable (room.write 3 (by decide))
    · rw [below,sp]; exact Apart.of_space' frame.space (room.apart 2 3 (by decide))
  · intro i hi; rw [ptr,below]
    change Apart (initial c) (Offset (start c) i) 1 (slot c.toCall (3 : Slot)) 8
    exact Apart.of_space' frame.space (data.apart i hi (3,argument c) pc3)
  · intro z; rw [byte] at z
    have pc4 : (4,Strchrnul.returnPC) ∈ finalSlots c := by simp [finalSlots,childSlots,z]
    rw [nested,below,sp,ptr]
    exact ⟨frame.readable (room.read 4),frame.writable (room.write 4 (by decide)),
      Apart.of_space' frame.space (room.apart 2 4 (by decide)),Apart.of_space' frame.space (room.apart 3 4 (by decide)),
      fun i hi => Apart.of_space' frame.space (data.apart i hi (4,Strchrnul.returnPC) pc4)⟩

private theorem childStore (c : Context) (u : Regs) (a : Args c u) : Strchrnul.store (child c u) = finalStore c := by
  have byte : needle (child c u) = needle c := congrArg (BitVec.setWidth 8) a.key
  have below : (child c u).rsp-8 = slot c.toCall (3 : Slot) := by change word u 4-8 = _; rw [a.sp]; change c.rsp-16-8 = c.rsp-24; bv_omega
  have nested : (child c u).rsp-16 = slot c.toCall (4 : Slot) := by change word u 4-16 = _; rw [a.sp]; change c.rsp-16-16 = c.rsp-32; bv_omega
  have pushed : Strchrnul.pushed (child c u) = memStore (initial c) (slot c.toCall (3 : Slot)) (argument c) := by
    unfold Strchrnul.pushed; rw [below]; change memStore (initial c) _ (word u 3) = _; rw [a.bx]
  rw [Strchrnul.store,byte,pushed,finalStore,finalSlots,save_append]
  by_cases z : needle c = 0 <;> simp only [childSlots,z,↓reduceIte,save]
  · rw [nested]; rfl
  · rfl

private theorem epilogue (c : Context) (v : Regs) (room : Room 4 c.toCall) (ret : c.Returnable) (data : Data c)
    (sp : word v 4 = slot c.toCall (1 : Slot)) (ax : word v 0 = address c) (bx : word v 3 = argument c)
    (bp : word v 5 = word c.args 5) (r12 : word v 12 = word c.args 12) (r13 : word v 13 = word c.args 13)
    (r14 : word v 14 = word c.args 14) (r15 : word v 15 = word c.args 15) (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 5 (block 1 Fn.strchr.b1 v (finalStore c)) o ∧ c.Returns o ∧ word o.values 0 = result c ∧ o.store = finalStore c := by
  have k := save_kept c.toCall (finalSlots c) c.mem
  have last := data.span.byte c.stop (Nat.le_refl _)
  have load : memLoad (finalStore c) (address c) 8 = memLoad c.mem (address c) 8 := by
    apply k.load last.1
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    exact data.apart _ (Nat.le_refl _) w hw
  have saved (i : Slot) := save_load c.toCall room i (finalSlots c) c.mem rfl (nonzeroSlots c)
  have oldBX : memLoad (finalStore c) (slot c.toCall (1 : Slot)) 64 = word c.args 3 := by
    rw [finalStore,saved]; by_cases z : needle c = 0 <;> simp only [finalSlots,initialSlots,childSlots,z,↓reduceIte] <;> rfl
  have top : memLoad (finalStore c) c.rsp 64 = c.ret := by
    have z0 : slot c.toCall (0 : Slot) = c.rsp := by change c.rsp-0 = _; bv_omega
    have h := saved 0
    rw [z0] at h
    refine h.trans ?_
    by_cases z : needle c = 0 <;> simp only [finalSlots,initialSlots,childSlots,z,↓reduceIte] <;> rfl
  have plus : Value.get 64 v[4]+8 = c.rsp := by change word v 4+8 = _; rw [sp]; change c.rsp-8+8 = _; bv_omega
  have b : (Value.get 64 v[3]).setWidth 8 = needle c := by change (word v 3).setWidth 8 = _; rw [bx]; simp [argument,needle]
  have rd : Readable (finalStore c) (address c) 1 := k.readable last
  have scratch : Readable (finalStore c) (slot c.toCall (1 : Slot)) 8 := k.readable (room.read 1)
  have outer : Readable (finalStore c) c.rsp 8 := k.readable ret.1
  have done_ : ∃ o, (block 1 Fn.strchr.b1 v (finalStore c)).blockStep image = .done o ∧ c.Returns o ∧ word o.values 0 = result c ∧ o.store = finalStore c := by
    rw [Thread.blockStep_enter lookup,Fn.strchr.b1_eval]
    unfold word at ax sp
    rw [plus,sp,ax,b,ite_eq_left rd,ite_eq_left scratch,top,ite_eq_left (And.intro outer ret.2),load]
    simp only [Thread.transfer_returned,Thread.ret_nil,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
    refine ⟨_,rfl,⟨rfl,?_,oldBX,bp,r12,r13,r14,r15,ctrl⟩,?_,rfl⟩
    · change slot c.toCall (1 : Slot)+16 = c.rsp+8; change c.rsp-8+16 = _; bv_omega
    · exact BitVec.setWidth_eq _
  obtain ⟨o,done_,post⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide : (Fn.strchr.counts 1).length ≤ 5),post⟩

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Room 4 c.toCall ∧ Data c
  post c o := c.Returns o ∧ word o.values 0 = result c ∧ o.store = finalStore c

/-- The public wrapper returns the matching address and null on exhaustion. -/
theorem within : SatisfiesWithin image "strchr" spec (fun c => 9*c.stop+48) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,room,data⟩
  change Context at c
  have startEntry : Thread.enterFn image "strchr" c.args c.mem [] = some (block 0 Fn.strchr.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  obtain ⟨u,step,a⟩ := enter c room
  obtain ⟨o,⟨callee,ax,mem⟩,resume⟩ := StepsLe.call Strchrnul.within lookup step (pre c u a room data)
  have pc : (child c u).ret = returnPC := by change memLoad (initial c) (word u 4) 64 = _; rw [a.sp,pcValue c room]
  have accepted : Frame.accepts (some ⟨64,returnPC⟩) o.tag = true := by rw [callee.1,pc]; rfl
  have here : Thread.enter image "strchr" 1 o.values o.store [] = some (block 1 Fn.strchr.b1 o.values o.store) := by
    simp [Thread.enter_of_func lookup,Fn.strchr.ir]
  have path := resume _ accepted here
  obtain ⟨_,sp,bx,bp,r12,r13,r14,r15,ctrl⟩ := callee
  have sp' : word o.values 4 = slot c.toCall (1 : Slot) := by
    change word o.values 4 = word u 4+8 at sp; rw [sp,a.sp]; change c.rsp-16+8 = c.rsp-8; bv_omega
  have ax' : word o.values 0 = address c := by change word o.values 0 = Offset (word u 7) c.stop at ax; rw [ax,a.ptr]
  rw [mem.trans (childStore c u a)] at path
  obtain ⟨z,ex,post⟩ := epilogue c o.values room ret data sp' ax' (bx.trans a.bx) (bp.trans a.bp)
    (r12.trans a.r12) (r13.trans a.r13) (r14.trans a.r14) (r15.trans a.r15) (ctrl.trans a.ctrl)
  refine ⟨_,z,startEntry,(path.exec ex).mono ?_,post⟩
  change 3+(9*c.stop+39+1)+5 ≤ 9*c.stop+48
  omega

end ProvableZdr.Llama2c.Strchr
