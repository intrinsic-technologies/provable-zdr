import ProvableZdr.Llama2c.Musl.Stdio.ExitFileEntry
import ProvableZdr.Llama2c.Musl.Stdio.OpenList
import ProvableZdr.Llama2c.Musl.Stdio.ListAddFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "__stdio_exit"=some (Fn.__stdio_exit.ir place___stdio_exit) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_exit.fn,place___stdio_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_exit")) rfl

noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__stdio_exit",i,0,⟨v,b place___stdio_exit,m⟩,s⟩

abbrev Slot := Fin 5
abbrev childSlot (c : Call) := slot c (2 : Slot)
abbrev frame (i : Nat) (pc : Ptr) : Frame KernelData := .call "__stdio_exit" i (some ⟨64,pc⟩)
abbrev lockPC : Ptr := 0x411b1c
def spills (c : Call) : List (Slot × Ptr) := [(1,word c.args 3),(2,lockPC),(4,0x408d79)]
abbrev locked (c : Call) := save c (spills c) c.mem
abbrev lockFrame (c : Call) := save_kept c (spills c) c.mem

structure Entry (c : Call) : Prop where
  room : StackWords.Room 4 c
  flag : Readable c.mem ListAdd.need 1 ∧ memLoad c.mem ListAdd.need 8=0
  apart : ∀ i : Slot, Apart c.mem ListAdd.need 1 (slot c i) 8

structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-8
  bp : word v 5=word c.args 5
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem Live.kept {c v w} (r : Live c v) (sp : word w 4=word v 4) (abi : CalleeSavedKept v w) : Live c w :=
  ⟨sp.trans r.sp,abi.2.1.trans r.bp,abi.2.2.1.trans r.r12,abi.2.2.2.1.trans r.r13,
    abi.2.2.2.2.1.trans r.r14,abi.2.2.2.2.2.1.trans r.r15,abi.2.2.2.2.2.2.trans r.ctrl⟩

/-- The exit entry acquires the list under musl's single-thread lock fast
path. RAX points at ofl_head; three stack words contain the exact spills. -/
theorem enter {c} (h : Entry c) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "__stdio_exit" c.args c.mem s=some t ∧
      StepsLe image 14 t (block 1 Fn.__stdio_exit.b1 v (locked c) s) ∧ Live c v ∧ word v 0=ListAdd.head := by
  have start : Thread.enterFn image "__stdio_exit" c.args c.mem s=some (block 0 Fn.__stdio_exit.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  let xs : List (Slot × Ptr) := [(1,word c.args 3),(2,lockPC)]
  let m := save c xs c.mem
  have fr := save_kept c xs c.mem
  have raw : ∃ args, (block 0 Fn.__stdio_exit.b0 c.args c.mem s).blockStep image=.ofOption
      (Thread.enterFn image "__ofl_lock" args m (frame 1 lockPC::s)) ∧ word args 4=childSlot c ∧ CalleeSavedKept c.args args := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_exit.b0_eval]; dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide))]
    exact ⟨_,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨args,call,sp,abi⟩ := raw
  let inner : Call := ⟨args,m⟩
  have pc : inner.ret=lockPC := by
    change memLoad m (word args 4) 64=lockPC; rw [sp]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((KeptBytes.store c.mem _ (word c.args 3)).writable (h.room.write 2 (by decide)))
  have other : inner.rsp-16=slot c (4 : Slot) := by change word args 4-16=_; rw [sp]; unfold childSlot slot; dsimp; bv_omega
  have pre : OpenList.spec.pre inner args m := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [pc]; decide⟩,?_,?_,?_,fr.readable h.flag.1,?_,?_⟩
    · change Readable m (word args 4) 8; rw [sp]; exact fr.readable (h.room.read 2)
    · rw [other]; exact fr.readable (h.room.read 4)
    · rw [other]; exact fr.writable (h.room.write 4 (by decide))
    · rw [other]; change Apart m (word args 4) 8 _ _; rw [sp]; exact Apart.of_space' fr.space (h.room.apart 2 4 (by decide))
    · apply (fr.load h.flag.1.1 ?_).trans h.flag.2
      intro w hw; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw; exact h.apart p.1
    · rw [other]; exact Apart.of_space' fr.space (h.apart 4)
  obtain ⟨o,⟨ret,mem,ax⟩,resume⟩ := StepsLe.call OpenList.within (c:=inner) lookup call pre
  have accept : Frame.accepts (some ⟨64,lockPC⟩) o.tag=true := by rw [ret.1,pc]; decide
  have here : Thread.enter image "__stdio_exit" 1 o.values o.store s=some (block 1 Fn.__stdio_exit.b1 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have run := resume _ accept here
  have store : o.store=locked c := by rw [mem,OpenList.saved,other]; rfl
  rw [store] at run
  have reg := abi.trans ret.2.2
  exact ⟨_,_,start,run,⟨by rw [ret.2.1]; change word args 4+8=_; rw [sp]; unfold childSlot slot; dsimp; bv_omega,
    reg.2.1,reg.2.2.1,reg.2.2.2.1,reg.2.2.2.2.1,reg.2.2.2.2.2.1,reg.2.2.2.2.2.2⟩,ax⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
