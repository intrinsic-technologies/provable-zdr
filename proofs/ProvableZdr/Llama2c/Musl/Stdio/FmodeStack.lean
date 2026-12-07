import ProvableZdr.Llama2c.Musl.Stdio.ModeFrame
import ProvableZdr.Llama2c.Img.Evals421
import ProvableZdr.Llama2c.Img.Evals422

namespace ProvableZdr.Llama2c.Musl.Stdio.Fmode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Ptr := BitVec 64
set_option maxRecDepth 8192 in
theorem lookup : image.func "__fmodeflags"=some (Fn.__fmodeflags.ir place___fmodeflags) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fmodeflags.fn,place___fmodeflags⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__fmodeflags")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__fmodeflags",i,0,⟨v,body place___fmodeflags,m⟩,s⟩

abbrev Slot := Fin 9
abbrev mode (c : Call) := word c.args 7
abbrev Layout (c : Call) := ModeSearch.Layout 8 c (mode c)
inductive Site where | plus | exclusive | cloexec

def Site.key : Site → ModeSearch.Key
  | .plus => .plus | .exclusive => .exclusive | .cloexec => .cloexec
def Site.pc : Site → Ptr
  | .plus => 0x40ed43 | .exclusive => 0x40ed55 | .cloexec => 0x40ed6f
def Site.label : Site → Nat
  | .plus => 0 | .exclusive => 2 | .cloexec => 3
def Site.next : Site → Nat
  | .plus => 1 | .exclusive => 3 | .cloexec => 4
noncomputable def Site.body : Site → Placement → Body KernelData
  | .plus => Fn.__fmodeflags.b0 | .exclusive => Fn.__fmodeflags.b2 | .cloexec => Fn.__fmodeflags.b3
noncomputable def Site.cont : Site → Placement → Body KernelData
  | .plus => Fn.__fmodeflags.b1 | .exclusive => Fn.__fmodeflags.b3 | .cloexec => Fn.__fmodeflags.b4

def Site.bx : Site → Ptr
  | .plus => 2 | _ => 0
abbrev initial (c : Call) : List (Slot × Ptr) := [(1,word c.args 5),(2,word c.args 3)]
abbrev stores (k : Site) : List (Slot × Ptr) :=
  [(4,k.pc),(5,k.bx),(6,Strchr.returnPC),(7,k.key.char)]
def before (c : Call) : Site → List (Slot × Ptr)
  | .plus => initial c
  | .exclusive => initial c ++ stores .plus
  | .cloexec => (initial c ++ stores .plus) ++ stores .exclusive
abbrev linked (c : Call) (k : Site) := before c k ++ [(4,k.pc)]
abbrev afterSearch (c : Call) (k : Site) := before c k ++ stores k
abbrev afterMem (c : Call) (k : Site) := save c (afterSearch c k) c.mem
abbrev frame (k : Site) : Frame KernelData := .call "__fmodeflags" k.next (some ⟨64,k.pc⟩)

structure Saved (c : Call) (k : Site) (v : Regs) : Prop where
  bx : word v 3=k.bx
  bp : word v 5=mode c
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem Saved.kept {c k v w} (h : Saved c k v) (p : CalleeSavedKept v w) : Saved c k w :=
  ⟨p.1.trans h.bx,p.2.1.trans h.bp,p.2.2.1.trans h.r12,p.2.2.2.1.trans h.r13,
   p.2.2.2.2.1.trans h.r14,p.2.2.2.2.2.1.trans h.r15,p.2.2.2.2.2.2.trans h.ctrl⟩

/-- Discharge a real strchr entry and resume at its exact instruction continuation.
The callee scratch words are now addressed relative to __fmodeflags' frame. -/
theorem search {c} (h : Layout c) (k : Site) (v args : Regs) (m : KernelData) (s : List (Frame KernelData))
    (call_ : (block k.label k.body v m s).blockStep image=.ofOption (Thread.enterFn image "strchr" args
      (save c (linked c k) c.mem) (frame k::s)))
    (stack : word args 4=slot c (4 : Slot)) (ptr : word args 7=mode c)
    (char : word args 6=k.key.char) (regs : Saved c k args) :
    ∃ w, StepsLe image (max 1 (Fn.__fmodeflags.counts k.label).length+67)
      (block k.label k.body v m s) (block k.next k.cont w (afterMem c k) s) ∧
      word w 4=slot c (3 : Slot) ∧ word w 0=0 ∧ Saved c k w := by
  let inner : ModeSearch.Context := ⟨⟨args,save c (linked c k) c.mem⟩,mode c,k.key⟩
  have sp : inner.rsp=c.rsp-32 := stack
  have pc : inner.ret=k.pc := by
    change memLoad (save c (linked c k) c.mem) (word args 4) 64=_
    rw [stack,save_append]
    apply memLoad_memStore_kernel code _ _ (by decide) (by decide)
    exact (save_kept c (before c k) c.mem).writable (h.room.write 4 (by decide))
  have pre : ModeSearch.spec.pre inner args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,h.ready (linked c k) args k.key 4 (by decide) stack ?_ char ?_⟩
    · cases k <;> exact ptr
    · change inner.ret.toNat<Memory.userLimit; rw [pc]; cases k <;> decide
  obtain ⟨o,post,resume⟩ := StepsLe.call ModeSearch.within (c:=inner) lookup call_ pre
  obtain ⟨ret,ax,mem⟩ := post
  have accepted : Frame.accepts (some ⟨64,k.pc⟩) o.tag=true := by rw [ret.1,pc]; cases k <;> decide
  have enter : Thread.enter image "__fmodeflags" k.next o.values o.store s=some (block k.next k.cont o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; cases k <;> rfl
  have walk := resume _ accepted enter
  have equal : o.store=afterMem c k := by
    rw [mem,afterMem,afterSearch,save_append,ModeSearch.savedShift c inner.toCall 4 (n:=8) (by decide) sp]
    change save c [(5,word args 3),(6,Strchr.returnPC),(7,k.key.char)] (save c (linked c k) c.mem)=_
    rw [regs.bx,linked,save_append]; rfl
  rw [equal] at walk
  refine ⟨_,walk.mono ?_,?_,?_,regs.kept ret.2.2⟩
  · change max 1 (Fn.__fmodeflags.counts k.label).length+(9*k.key.stop+48+1)≤_; cases k <;> decide
  · rw [ret.2.1,sp]; unfold slot; dsimp; bv_omega
  · change word o.values 0=k.key.answer at ax; cases k <;> exact ax

end ProvableZdr.Llama2c.Musl.Stdio.Fmode
