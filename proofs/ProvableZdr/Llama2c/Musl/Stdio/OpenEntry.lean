import ProvableZdr.Llama2c.Musl.Stdio.ModeFrame
import ProvableZdr.Llama2c.Img.Evals234
import ProvableZdr.Llama2c.Img.Evals418

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Ptr := BitVec 64
def name (fd : Bool) : Sym := if fd then "__fdopen" else "fopen"
noncomputable abbrev ir (fd : Bool) := if fd then Fn.__fdopen.ir place___fdopen else Fn.fopen.ir place_fopen

set_option maxRecDepth 8192 in
theorem lookup (fd : Bool) : image.func (name fd)=some (ir fd) := by
  cases fd
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fopen.fn,place_fopen⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="fopen")) rfl
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fdopen.fn,place___fdopen⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="__fdopen")) rfl

noncomputable abbrev block (fd : Bool) (i : Nat) (f d : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨name fd,i,0,⟨v,if fd then d place___fdopen else f place_fopen,m⟩,s⟩

noncomputable abbrev startBlock (fd : Bool) := block fd 0 Fn.fopen.b0 Fn.__fdopen.b0
noncomputable abbrev verifyBlock (fd : Bool) := block fd 1 Fn.fopen.b1 Fn.__fdopen.b1
noncomputable abbrev nextBlock (fd : Bool) := block fd 2 Fn.fopen.b2 Fn.__fdopen.b2

abbrev returnPC (fd : Bool) : Ptr := if fd then 0x40ebbe else 0x4087d8
abbrev Slot := Fin 11
abbrev mode (c : Call) := word c.args 6
abbrev pushed (c : Call) (fd : Bool) : List (Slot × Ptr) :=
  if fd then [(1,word c.args 12),(2,word c.args 5),(3,word c.args 3)]
  else [(1,word c.args 13),(2,word c.args 12),(3,word c.args 5),(4,word c.args 3)]
abbrev spills (c : Call) (fd : Bool) := pushed c fd ++ [(6,returnPC fd)]
abbrev linked (c : Call) (fd : Bool) := save c (spills c fd) c.mem
abbrev Entry (c : Call) := ModeSearch.Layout 10 c (mode c)
abbrev bx (c : Call) (fd : Bool) := if fd then word c.args 3 else mode c
abbrev bp (c : Call) (fd : Bool) := if fd then mode c else word c.args 7
abbrev r12 (c : Call) (fd : Bool) := if fd then ((word c.args 7).setWidth 32).setWidth 64 else word c.args 12
abbrev searched (c : Call) (fd : Bool) : List (Slot × Ptr) :=
  spills c fd ++ [(7,bx c fd),(8,Strchr.returnPC),(9,114)]

structure Saved (c : Call) (fd : Bool) (v : Regs) : Prop where
  bx : word v 3=OpenEntry.bx c fd
  bp : word v 5=OpenEntry.bp c fd
  r12 : word v 12=OpenEntry.r12 c fd
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem Saved.kept {c fd v w} (h : Saved c fd v) (k : CalleeSavedKept v w) : Saved c fd w :=
  ⟨k.1.trans h.bx,k.2.1.trans h.bp,k.2.2.1.trans h.r12,k.2.2.2.1.trans h.r13,
   k.2.2.2.2.1.trans h.r14,k.2.2.2.2.2.1.trans h.r15,k.2.2.2.2.2.2.trans h.ctrl⟩

theorem push {c} (h : Entry c) (fd : Bool) (s : List (Frame KernelData)) :
    ∃ v, (startBlock fd c.args c.mem s).blockStep image = .ofOption
        (Thread.enterFn image "strchr" v (linked c fd) (.call (name fd) 1 (some ⟨64,returnPC fd⟩)::s)) ∧
      word v 4=slot c (6 : Slot) ∧ word v 7=ModeSearch.allowed ∧ word v 6=114 ∧ Saved c fd v := by
  have literals := h.savedLiterals (pushed c fd)
  have rd : Readable c.mem (mode c) 1 := h.literals.modeRead.sub (Nat.le_refl _) (by omega)
  cases fd
  all_goals rw [Thread.blockStep_enter (lookup _)]
  all_goals simp only [Bool.false_eq_true,↓reduceIte]
  · rw [Fn.fopen.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),
      ite_eq_left (h.room.write 3 (by decide)),ite_eq_left (h.room.write 4 (by decide)),ite_eq_left rd,
      ite_eq_left (h.room.write 6 (by decide))]
    change ∃ v, _ ∧ _ ∧ _ ∧ _ ∧ _
    exact ⟨_,rfl,rfl,rfl,by change (((memLoad (save c (pushed c false) c.mem) (mode c) 8).signExtend 32).setWidth 64)=114; rw [literals.readMode]; rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · rw [Fn.__fdopen.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),
      ite_eq_left (h.room.write 3 (by decide)),ite_eq_left rd,ite_eq_left (h.room.write 6 (by decide))]
    exact ⟨_,rfl,rfl,rfl,by change (((memLoad (save c (pushed c true) c.mem) (mode c) 8).signExtend 32).setWidth 64)=114; rw [literals.readMode]; rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
