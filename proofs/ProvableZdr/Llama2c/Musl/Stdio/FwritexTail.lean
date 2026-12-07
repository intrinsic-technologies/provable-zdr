import ProvableZdr.Llama2c.Musl.Stdio.FwritexReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def writer (first : Bool) : Sym := if first then "__stdout_write" else "__stdio_write"

theorem foundWriter {n} (first : Bool) (a : Vector (Fin n) Reg.count) :
    List.lookup (link (writer first)).toNat (functionEdges place___fwritex ["__stdio_write","__stdout_write","sn_write"] a)=
      some ⟨.fn (writer first),a⟩ := by cases first <;> rfl

structure TailChild (c inner : Call) (m : KernelData) : Prop where
  memory : inner.mem=m
  stack : inner.rsp=c.rsp
  file : word inner.args 7=fp c
  source : word inner.args 6=src c
  count : word inner.args 2=Fwritex.count c
  saved : CalleeSavedKept c.args inner.args
  df : inner.args[22]=c.args[22]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The insufficient-room branch restores the five callee-saved words and
tail-jumps through FILE.write with the original caller return address. -/
theorem tail {c v m} (r : Registers c v) (e : ExitFrame c m) (f : FileAccess m (fp c)) (first : Bool)
    (ptr : field m (fp c) 72 64=link (writer first)) (s : List (Frame KernelData)) :
    ∃ inner, TailChild c inner m ∧ (block 10 Fn.__fwritex.b10 v m s).blockStep image=
      .ofOption (Thread.enterFn image (writer first) inner.args inner.mem s) := by
  have linkPc : memLoad m (fp c+72) 64=link (writer first) := ptr
  have rd := f.readAt 72 8 (by decide) (by decide)
  change Readable m (fp c+72) 8 at rd
  have file : Value.get 64 v[12]=fp c := r.file
  have low : (link (writer first)).toNat<Memory.userLimit := by cases first <;> decide +kernel
  have a5 : Value.get 64 v[4]=slot c (5 : Slot) := by simpa using stackAt r.sp 5 0 (by decide)
  have a4 : Value.get 64 v[4]+8=slot c (4 : Slot) := stackAt r.sp 4 8 (by decide)
  have a3 : Value.get 64 v[4]+16=slot c (3 : Slot) := stackAt r.sp 3 16 (by decide)
  have a2 : Value.get 64 v[4]+24=slot c (2 : Slot) := stackAt r.sp 2 24 (by decide)
  have a1 : Value.get 64 v[4]+32=slot c (1 : Slot) := stackAt r.sp 1 32 (by decide)
  have bk (i : Slot) (hi : i.val≤5) := e.saved i hi
  have key : (dialect (σ:=KernelData) image.code).key ⟨64,link (writer first)⟩=(link (writer first)).toNat := rfl
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b10_eval,file,linkPc,a4,a3,a2,a1]
  simp only [a5,e.read 5 (by decide),rd,e.read 4 (by decide),e.read 3 (by decide),e.read 2 (by decide),e.read 1 (by decide),
    low,↓reduceIte,key,foundWriter,CFG.Edge.eval,Thread.transfer_jump_fn]
  generalize argsEq : Values.select _ _ = args
  refine ⟨⟨args,m⟩,?_,rfl⟩
  refine ⟨rfl,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold Call.rsp word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[76]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (change slot c (5 : Slot)+40=c.rsp; unfold slot; dsimp; bv_omega)
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[64]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[62]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact r.source)
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[60]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact r.len)
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[55]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact bk 5 (by decide))
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[66]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact bk 4 (by decide))
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[69]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact bk 3 (by decide))
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[72]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact bk 2 (by decide))
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[75]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> (exact bk 1 (by decide))
  · unfold word; rw [←argsEq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 80)[15]) = _
    simp (disch := decide) only [Vector.getElem_push_lt] <;> exact r.high
  · apply Eq.trans _ r.ctrl
    apply savedControls_of_eq
    · rw [←argsEq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 80)[53]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · rw [←argsEq,Values.getElem_select]
      change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 80)[39])) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
  · rw [←argsEq,Values.getElem_select]
    change (_ : Vector Value 80)[22] = _
    simp (disch := decide) only [Vector.getElem_push_lt]
    exact r.df

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
