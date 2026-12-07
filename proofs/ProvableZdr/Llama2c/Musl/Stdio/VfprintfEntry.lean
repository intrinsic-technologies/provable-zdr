import ProvableZdr.Llama2c.Musl.Stdio.PrintStack
import ProvableZdr.Llama2c.Img.Evals330

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "vfprintf"=some (Fn.vfprintf.ir place_vfprintf) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.vfprintf.fn,place_vfprintf⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="vfprintf")) rfl

noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"vfprintf",i,0,⟨v,b place_vfprintf,m⟩,s⟩

abbrev Slot := Fin 53
abbrev base (c : Call) := c.rsp-408
abbrev copy (c : Call) := base c+40
abbrev types (c : Call) := base c+64
abbrev args (c : Call) := base c+192
abbrev coreSlot (c : Call) := base c-8
abbrev dryPC : Ptr := 0x40bd61
abbrev frame (i : Nat) (pc : Ptr) : Frame KernelData := .call "vfprintf" i (some ⟨64,pc⟩)

def spills (c : Call) : List (Slot × Ptr) := [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),
  (4,word c.args 12),(5,word c.args 5),(6,word c.args 3),(49,word c.args 6)]
abbrev pushed (c : Call) := save c (spills c) c.mem

structure Prepared (c : Call) (v : Regs) : Prop where
  sp : word v 4=base c
  stream : word v 3=word c.args 7
  zero : word v 7=0
  fmt : word v 6=word c.args 6
  ap : word v 2=word c.args 2
  copyPtr : word v 12=copy c
  typePtr : word v 14=types c
  xmm : Value.get 128 v[23]=0
  ctrl : savedControls v=savedControls c.args

/-- Save the six callee-saved registers and format pointer, allocate the
360-byte local frame, and form the two stack pointers used by the dry run. -/
theorem enter {c} (room : StackWords.Room 52 c) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "vfprintf" c.args c.mem s=some t ∧
      StepsLe image 13 t (block 1 Fn.vfprintf.b1 v (pushed c) s) ∧ Prepared c v := by
  have start : Thread.enterFn image "vfprintf" c.args c.mem s=some (block 0 Fn.vfprintf.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have run : ∃ v, (block 0 Fn.vfprintf.b0 c.args c.mem s).blockStep image=.next (block 1 Fn.vfprintf.b1 v (pushed c) s) ∧ Prepared c v := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b0_eval]; dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (room.write 1 (by decide)),ite_eq_left (room.write 2 (by decide)),
      ite_eq_left (room.write 3 (by decide)),ite_eq_left (room.write 4 (by decide)),ite_eq_left (room.write 5 (by decide)),
      ite_eq_left (room.write 6 (by decide)),ite_eq_left (room.write 49 (by decide))]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl⟩⟩
    · change c.rsp-368=c.rsp-408+40; bv_omega
    · change c.rsp-344=c.rsp-408+64; bv_omega
  obtain ⟨v,step,live⟩ := run
  exact ⟨_,v,start,StepsLe.blockAt lookup step (by decide),live⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
