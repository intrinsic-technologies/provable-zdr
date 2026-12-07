import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Entry

/-! The indirect call to the checkpoint seek callback at block 5: the write window is cleared
(`wend`, `wpos`, `wbase`), and `__stdio_seek` receives the FILE, the offset and SEEK_END. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

abbrev seekPC : Ptr := 0x408a48
abbrev seekSlot (c : Call) := StackWords.slot c (4 : Fflush.Slot)
abbrev frames (s : List (Frame KernelData)) := Frame.call "__fseeko_unlocked" 6 (some ⟨64,seekPC⟩)::s

def cleared (c : Call) := memStore (memStore (Fflush.pushed c) (fp c+32) (0 : BitVec 128)) (fp c+56) (0 : BitVec 64)
def linked (c : Call) := memStore (cleared c) (seekSlot c) seekPC
abbrev writes (c : Call) : List Range :=
  ranges c (Fflush.spills c)++[(fp c+32,16)]++[(fp c+56,8)]++[(seekSlot c,8)]
theorem linkedFrame (c : Call) : KeptBytes c.mem (linked c) (writes c) :=
  (((Fflush.pushFrame c).trans (KeptBytes.store _ (fp c+32) (0 : BitVec 128))).trans
    (KeptBytes.store _ (fp c+56) (0 : BitVec 64))).trans (KeptBytes.store (cleared c) (seekSlot c) seekPC)

theorem retLinked : place___fseeko_unlocked.pc Fn.__fseeko_unlocked.code 25+3=seekPC := by decide +kernel

structure Child (c : Call) (v : Regs) (inner : Call) : Prop where
  stack : inner.rsp=seekSlot c
  file : word inner.args 7=fp c
  offset : word inner.args 6=word c.args 6
  mode : (word inner.args 2).setWidth 32=(word c.args 2).setWidth 32
  saved : CalleeSavedKept v inner.args
  memory : inner.mem=linked c

/-- Fields outside the cleared write window are those of the entry. -/
theorem clearedField {c} (h : Fflush.Entry c) (off bits : Nat) (hi : off+bits/8≤Musl.Stdio.fileBytes) (lo : 0<bits/8)
    (away : off+bits/8≤32 ∨ 64≤off) :
    field (cleared c) (fp c) off bits=field c.mem (fp c) off bits := by
  have pf := Fflush.pushFrame c
  have f₁ := WriteRequest.fileAccessOfSpace h.file pf.space
  have s₁ := KeptBytes.store (Fflush.pushed c) (fp c+32) (0 : BitVec 128)
  have f₂ := WriteRequest.fileAccessOfSpace f₁ s₁.space
  have s₂ := KeptBytes.store (memStore (Fflush.pushed c) (fp c+32) (0 : BitVec 128)) (fp c+56) (0 : BitVec 64)
  unfold cleared field
  rw [s₂.load (f₂.readAt off _ hi lo).1 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact f₂.apartAt off _ 56 8 hi (by decide) lo (by decide) (by omega)),
    s₁.load (f₁.readAt off _ hi lo).1 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact f₁.apartAt off _ 32 16 hi (by decide) lo (by decide) (by omega))]
  exact Fflush.pushedField h off bits hi lo

set_option maxHeartbeats 650000 in
theorem dispatch {c v} (h : Fflush.Entry c) (rep : FileRep c.mem (fp c) .checkpoint) (r : Live c v)
    (s : List (Frame KernelData)) :
    ∃ inner, Child c v inner ∧ (block 5 Fn.__fseeko_unlocked.b5 v (Fflush.pushed c) s).blockStep image=
      .ofOption (Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames s)) := by
  have file : Value.get 64 v[3]=fp c := r.file
  have sp : Value.get 64 v[4]-8=seekSlot c := by
    change word v 4-8=_; rw [r.sp]; unfold seekSlot StackWords.slot; dsimp; bv_omega
  have pf := Fflush.pushFrame c
  have f₁ := WriteRequest.fileAccessOfSpace h.file pf.space
  have w32 : Writable image.code (Fflush.pushed c) (fp c+32) 16 := f₁.writeAt 32 16 (by decide) (by decide)
  have s₁ := KeptBytes.store (Fflush.pushed c) (fp c+32) (0 : BitVec 128)
  have f₂ := WriteRequest.fileAccessOfSpace f₁ s₁.space
  have w56 : Writable image.code (memStore (Fflush.pushed c) (fp c+32) (0 : BitVec 128)) (fp c+56) 8 :=
    f₂.writeAt 56 8 (by decide) (by decide)
  have s₂ := KeptBytes.store (memStore (Fflush.pushed c) (fp c+32) (0 : BitVec 128)) (fp c+56) (0 : BitVec 64)
  have mid : KeptBytes (Fflush.pushed c) (cleared c) _ := s₁.trans s₂
  have wslot : Writable image.code (cleared c) (seekSlot c) 8 := mid.writable (pf.writable (h.room.write 4 (by decide)))
  have f₃ := WriteRequest.fileAccessOfSpace f₂ s₂.space
  have r80 : Readable (cleared c) (fp c+80) 8 := f₃.readAt 80 8 (by decide) (by decide)
  have target : memLoad (cleared c) (fp c+80) 64=link "__stdio_seek" :=
    (clearedField h 80 64 (by decide) (by decide) (.inr (by decide))).trans rep.callbacks.2.1
  have low : (link "__stdio_seek").toNat<Memory.userLimit := by decide +kernel
  have found {n} (args : Vector (Fin n) Reg.count) :
      List.lookup (link "__stdio_seek").toNat (functionEdges place___fseeko_unlocked ["__stdio_seek"] args)=
        some ⟨.fn "__stdio_seek",args⟩ := rfl
  have key : (dialect (σ:=KernelData) code).key ⟨64,link "__stdio_seek"⟩=(link "__stdio_seek").toNat := rfl
  rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b5_eval,file]
  dsimp only
  have hc : memStore (memStore (Fflush.pushed c) (fp c+32) (0 : BitVec 128)) (fp c+56) (0 : BitVec 64)=cleared c := rfl
  rw [hc]
  rw [sp,target,ite_eq_left w32,ite_eq_left w56]
  have wslot' : Writable code (cleared c) (seekSlot c) 8 := wslot
  simp only [image_code,low,wslot',r80,and_self,↓reduceIte,key,found,CFG.Edge.eval,retLinked]
  rw [Thread.transfer_call_fn_of (hk:=rfl)]
  have last {k} (xs : Vector Value k) (x : Value) : (xs.push x)[Fin.last k]=x := Vector.getElem_push_eq
  simp only [CFG.Cont.eval,Option.map_some,last]
  generalize eq : Values.select _ _ = args
  refine ⟨⟨args,_⟩,?_,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · unfold Call.rsp word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 69)[66])=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 69)[61])=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 69)[59])=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> exact r.offset
  · unfold word; rw [←eq,Values.getElem_select]
    change BitVec.setWidth 32 (Value.get 64 ((_ : Vector Value 69)[57]))=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
    change BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (word v 5)))=_
    have w5 := r.whence
    change BitVec.setWidth 32 (word v 5)=BitVec.setWidth 32 (Value.get 64 c.args[2]) at w5
    rw [← w5]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 69)[3])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 69)[5])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 69)[12])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 69)[13])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 69)[14])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 69)[15])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · apply savedControls_of_eq
      · rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 69)[53])=_
        simp (disch := decide) only [Vector.getElem_push_lt]
      · rw [←eq,Values.getElem_select]
        change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 69)[39]))=_
        simp (disch := decide) only [Vector.getElem_push_lt]

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek
