import ProvableZdr.Llama2c.Img.Evals230
import ProvableZdr.Llama2c.Img.Evals231
import ProvableZdr.Llama2c.Img.Evals232
import ProvableZdr.Llama2c.Img.Evals233
import ProvableZdr.Llama2c.Musl.Stdio.UflowRead

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "fgets" = some (Fn.fgets.ir place_fgets) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.fgets.fn,place_fgets⟩)
    (i := entries.findIdx (fun e => e.fn.name == "fgets")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs) (k : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"fgets",b,0,⟨v,body place_fgets,k⟩,s⟩

abbrev Slot := Fin 11
abbrev dest (c : Call) := word c.args 7

def spills (c : Call) : List (Slot × Ptr) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),(5,word c.args 5),(6,word c.args 3)]

def pushed (c : Call) := save c (spills c) c.mem
def called (c : Call) := memStore (pushed c) (slot c (10 : Slot)) (0x408786 : Ptr)
def frames (s : List (Frame KernelData)) := Frame.call "fgets" 29 (some ⟨64,0x408786⟩) :: s

structure EntryLayout (c : Call) : Prop where
  ptr : word c.args 2 = stdin
  file : FileAccess c.mem stdin
  rep : FileRep c.mem stdin .stdin
  room : Room 10 c
  apart : ∀ i : Slot, Apart c.mem (slot c i) 8 stdin fileBytes
  count : (word c.args 6).setWidth 32 = 512

structure Entry (c : Call) : Prop extends EntryLayout c where
  drained : field c.mem stdin 8 64 = field c.mem stdin 16 64

/-- Registers shared by the read loop, its nested call, and its return. -/
structure Registers (c : Call) (v : Regs) : Prop where
  file : word v 3 = stdin
  sp : word v 4 = c.rsp-72
  dest : word v 13 = dest c
  lock : word v 14 = 0
  ctrl : savedControls v = savedControls c.args

theorem pushed_frame (c : Call) : KeptBytes c.mem (pushed c) (ranges c (spills c)) := save_kept c (spills c) c.mem

theorem EntryLayout.kept {c : Call} (e : EntryLayout c) (off bits : Nat) (hi : off+bits/8 ≤ fileBytes) (nz : 0 < bits/8) :
    field (pushed c) stdin off bits = field c.mem stdin off bits := by
  apply (pushed_frame c).load (e.file.readAt off _ hi nz).1
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  exact (e.file.apartFrame (e.apart q.1) off _ hi nz).symm

/-- Retain the existing qualified name for callers with the full entry record. -/
theorem Entry.kept {c : Call} (e : Entry c) (off bits : Nat) (hi : off+bits/8 ≤ fileBytes) (nz : 0 < bits/8) :
    field (pushed c) stdin off bits = field c.mem stdin off bits :=
  e.toEntryLayout.kept off bits hi nz

/-- With the release count 512 and a negative stdin lock, entry runs the
unlocked branch and reserves room for a terminating NUL. -/
theorem enter (c : Call) (e : EntryLayout c) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "fgets" c.args c.mem s = some t ∧
      StepsLe image 19 t (block 17 Fn.fgets.b17 v (pushed c) s) ∧
      Registers c v ∧ word v 12 = dest c ∧ word v 15 = 511 := by
  let m := pushed c
  have start : Thread.enterFn image "fgets" c.args c.mem s = some (block 0 Fn.fgets.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have lock : memLoad m (stdin+140) 32 = -1 := (e.kept 140 32 (by decide) (by decide)).trans e.rep.lock
  have rd := (pushed_frame c).readable (e.file.readAt 140 4 (by decide) (by decide))
  have first : ∃ v, (block 0 Fn.fgets.b0 c.args c.mem s).blockStep image = .next (block 1 Fn.fgets.b1 v m s) ∧
      word v 3 = stdin ∧ word v 4 = c.rsp-72 ∧ word v 13 = dest c ∧ savedControls v = savedControls c.args ∧
      (word v 6).setWidth 32 = 512 ∧ word v 15 = 512 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    have wr (i : Slot) (h : i ≠ 0) := e.room.write i h
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide))]
    have ptr : Value.get 64 c.args[2] = stdin := e.ptr
    rw [ptr]
    erw [ite_eq_left rd]
    erw [lock]
    change ∃ v, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,e.count,?_⟩
    exact congrArg (BitVec.setWidth 64) e.count
  obtain ⟨v,first,bx,sp,d,ctrl,n,edx⟩ := first
  have second : ∃ w, (block 1 Fn.fgets.b1 v m s).blockStep image = .next (block 2 Fn.fgets.b2 w m s) ∧
      Registers c w ∧ word w 15 = 512 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b1_eval]
    unfold word at n
    rw [n]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨bx,sp,d,rfl,ctrl⟩,edx⟩
  obtain ⟨w,second,regs,n⟩ := second
  have third : ∃ x, (block 2 Fn.fgets.b2 w m s).blockStep image = .next (block 17 Fn.fgets.b17 x m s) ∧
      Registers c x ∧ word x 12 = dest c ∧ word x 15 = 511 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b2_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,regs.dest,?_⟩
    change ((word w 15).setWidth 32 - 1).setWidth 64 = 511
    rw [n]; rfl
  obtain ⟨x,third,result⟩ := third
  refine ⟨_,x,start,?_,result⟩
  exact ((StepsLe.blockAt lookup first (by decide : max 1 (Fn.fgets.counts 0).length ≤ 13)).trans
    (StepsLe.blockAt lookup second (by decide : max 1 (Fn.fgets.counts 1).length ≤ 3))).trans
    (StepsLe.blockAt lookup third (by decide : max 1 (Fn.fgets.counts 2).length ≤ 3))

structure Child (c inner : Call) : Prop where
  file : word inner.args 7 = stdin
  sp : inner.rsp = slot c (10 : Slot)
  bx : word inner.args 3 = stdin
  pos : word inner.args 12 = dest c
  dest : word inner.args 13 = dest c
  lock : word inner.args 14 = 0
  left : word inner.args 15 = 511
  ctrl : savedControls inner.args = savedControls c.args
  mem : inner.mem = called c

/-- A drained release stdin goes directly from the first loop test to the
actual __uflow call. This is the common path for both prompts and VEOF. -/
theorem toUflow (c : Call) (e : Entry c) (s : List (Frame KernelData)) :
    ∃ t inner child, Thread.enterFn image "fgets" c.args c.mem s = some t ∧ Child c inner ∧
      Thread.enterFn image "__uflow" inner.args inner.mem (frames s) = some child ∧ StepsLe image 25 t child := by
  obtain ⟨t,v,entry,path,regs,pos,left⟩ := enter c e.toEntryLayout s
  let m := pushed c
  have drained : memLoad m (stdin+8) 64 = memLoad m (stdin+16) 64 :=
    (e.kept 8 64 (by decide) (by decide)).trans (e.drained.trans (e.kept 16 64 (by decide) (by decide)).symm)
  have test_ : ∃ w, (block 17 Fn.fgets.b17 v m s).blockStep image = .next (block 28 Fn.fgets.b28 w m s) ∧
      Registers c w ∧ word w 12 = dest c ∧ word w 15 = 511 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b17_eval]
    have bx : Value.get 64 v[3] = stdin := regs.file
    have rd (i : Nat) (b : i+8 ≤ 232) := (pushed_frame c).readable (e.file.readAt i 8 b (by decide))
    rw [bx]; erw [ite_eq_left (rd 8 (by decide)),ite_eq_left (rd 16 (by decide))]
    simp only [drained,cmpSpec_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,pos,left⟩
  obtain ⟨w,test_,wf,p,r⟩ := test_
  have called_ : ∃ args, (block 28 Fn.fgets.b28 w m s).blockStep image =
      .ofOption (Thread.enterFn image "__uflow" args (called c) (frames s)) ∧ Child c ⟨args,called c⟩ := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b28_eval]
    dsimp only
    have addr : Value.get 64 w[4]-8 = slot c (10 : Slot) := by change word w 4-8=_; rw [wf.sp]; unfold slot; dsimp; bv_omega
    rw [addr,image_code,ite_eq_left ((pushed_frame c).writable (e.room.write 10 (by decide))),Thread.transfer_call_fn]
    exact ⟨_,rfl,wf.file,rfl,wf.file,p,wf.dest,wf.lock,r,wf.ctrl,rfl⟩
  obtain ⟨args,called_,inner⟩ := called_
  obtain ⟨u,ent⟩ : ∃ u, Thread.enterFn image "__uflow" args (called c) (frames s) = some u := by
    rw [Thread.enterFn_of_func Uflow.lookup___uflow]; exact ⟨_,rfl⟩
  rw [ent] at called_
  exact ⟨t,_,u,entry,inner,ent,(path.trans (StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fgets.counts 17).length ≤ 4))).trans
    (StepsLe.blockAt lookup called_ (by decide : max 1 (Fn.fgets.counts 28).length ≤ 2))⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
