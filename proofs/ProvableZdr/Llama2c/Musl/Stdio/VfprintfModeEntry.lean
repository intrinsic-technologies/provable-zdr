import ProvableZdr.Llama2c.Musl.Stdio.VfprintfBuffered
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def OutputSite.modeIndex : OutputSite → Nat | .temporary => 5 | .buffered => 20
def OutputSite.modePC : OutputSite → Ptr | .temporary => 0x40bdcc | .buffered => 0x40be92
noncomputable def OutputSite.modeBlock : OutputSite → Placement → Body KernelData
  | .temporary => Fn.vfprintf.b5 | .buffered => Fn.vfprintf.b20
noncomputable def OutputSite.afterMode : OutputSite → Placement → Body KernelData
  | .temporary => Fn.vfprintf.b6 | .buffered => Fn.vfprintf.b21

abbrev oldBuffer (c : Call) := base c+24
abbrev scratchBuffer (c : Call) := base c+112

abbrev temporary (c : Call) (m : KernelData) :=
  let p := stream c
  let a := memStore m (p+96) (80 : Ptr)
  let b := memStore a (p+56) (0 : Ptr)
  let d := memStore b (oldBuffer c) (field m p 88 64)
  memStore (memStore d (p+88) (scratchBuffer c)) (p+32) (0 : BitVec 128)

def modeBefore (site : OutputSite) (c : Call) (m : KernelData) := match site with
  | .temporary => temporary c m | .buffered => m
abbrev modeLink (site : OutputSite) (c : Call) (m : KernelData) := memStore (modeBefore site c m) (coreSlot c) site.modePC
abbrev modeResult (site : OutputSite) (c : Call) (m : KernelData) := Towrite.win (modeLink site c m) (stream c)

structure ModeChild (c inner : Call) : Prop where
  sp : inner.rsp=coreSlot c
  file : word inner.args 7=stream c
  lock : word inner.args 5=0
  bx : word inner.args 3=stream c
  r12 : word inner.args 12=copy c
  r13 : word inner.args 13=args c
  r14 : word inner.args 14=types c
  ctrl : savedControls inner.args=savedControls c.args

structure ModeRoom (site : OutputSite) (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (stream c)
  linkRead : Readable m (coreSlot c) 8
  link : Writable code m (coreSlot c) 8
  old : site=.temporary → Writable code m (oldBuffer c) 8
  apart : Apart m (coreSlot c) 8 (stream c) fileBytes
  allowed : Towrite.denied (memLoad (modeLink site c m) (stream c) 32)=false

theorem temporaryFrame (c : Call) (m : KernelData) : KeptBytes m (temporary c m)
    [(stream c+96,8),(stream c+56,8),(oldBuffer c,8),(stream c+88,8),(stream c+32,16)] :=
  ((((KeptBytes.store m (stream c+96) (80 : Ptr)).trans (KeptBytes.store _ (stream c+56) (0 : Ptr))).trans
    (KeptBytes.store _ (oldBuffer c) (field m (stream c) 88 64))).trans (KeptBytes.store _ (stream c+88) (scratchBuffer c))).trans
    (KeptBytes.store _ (stream c+32) (0 : BitVec 128))

set_option maxRecDepth 8192 in
theorem modeView (site : OutputSite) (c : Call) (m : KernelData) : Memory.space (modeBefore site c m)=Memory.space m := by
  cases site; exact (temporaryFrame c m).space; rfl

set_option maxRecDepth 8192 in
theorem modeEnter (site : OutputSite) {c m v} (r : Live c v) (bp : word v 5=0) (h : ModeRoom site c m) (s : List (Frame KernelData)) :
    ∃ inner, ModeChild c inner ∧ inner.mem=modeLink site c m ∧
      (block site.modeIndex site.modeBlock v m s).blockStep image=.ofOption
        (Thread.enterFn image "__towrite" inner.args inner.mem (frame (site.modeIndex+1) site.modePC::s)) := by
  have sp : Value.get 64 v[4]=base c := r.sp
  have ptr : Value.get 64 v[3]=stream c := r.stream
  cases site with
  | temporary =>
    have rd : Readable m (stream c+88) 8 := h.file.readAt 88 8 (by decide) (by decide)
    have size : Writable code m (stream c+96) 8 := h.file.writeAt 96 8 (by decide) (by decide)
    have wb : Writable code m (stream c+56) 8 := h.file.writeAt 56 8 (by decide) (by decide)
    have buf : Writable code m (stream c+88) 8 := h.file.writeAt 88 8 (by decide) (by decide)
    have win : Writable code m (stream c+32) 16 := h.file.writeAt 32 16 (by decide) (by decide)
    have old : Writable code m (base c+24) 8 := h.old rfl
    have link : Writable code m (base c-8) 8 := h.link
    rw [Thread.blockStep_enter lookup,show OutputSite.modeBlock .temporary=Fn.vfprintf.b5 from rfl,Fn.vfprintf.b5_eval]
    dsimp only; simp only [ptr,sp,image_code,writable_memStore_iff,ite_eq_left rd,ite_eq_left size,ite_eq_left wb,ite_eq_left buf,ite_eq_left win,
      ite_eq_left old,ite_eq_left link,Thread.transfer_call_fn]
    refine ⟨(⟨_,_⟩ : Call),?_,?_,rfl⟩
    · exact ⟨rfl,rfl,bp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩
    · rfl
  | buffered =>
    have link : Writable code m (base c-8) 8 := h.link
    rw [Thread.blockStep_enter lookup,show OutputSite.modeBlock .buffered=Fn.vfprintf.b20 from rfl,Fn.vfprintf.b20_eval]
    dsimp only; simp only [ptr,sp,image_code,ite_eq_left link,Thread.transfer_call_fn]
    refine ⟨(⟨_,_⟩ : Call),?_,?_,rfl⟩
    · exact ⟨rfl,rfl,bp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩
    · rfl

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
