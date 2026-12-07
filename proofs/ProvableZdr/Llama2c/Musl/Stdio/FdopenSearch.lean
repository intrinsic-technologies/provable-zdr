import ProvableZdr.Llama2c.Musl.Stdio.FdopenClear
import ProvableZdr.Llama2c.Musl.Stdio.ModeSubframe
import ProvableZdr.Llama2c.Img.Evals419

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

inductive Search where | plus | cloexec

def Search.key : Search → ModeSearch.Key
  | .plus => .plus | .cloexec => .cloexec
def Search.pc : Search → Ptr
  | .plus => 0x40ebf9 | .cloexec => 0x40ec0f
def Search.label : Search → Nat
  | .plus => 5 | .cloexec => 7
def Search.next : Search → Nat
  | .plus => 6 | .cloexec => 8
noncomputable def Search.body : Search → Placement → Body KernelData
  | .plus => Fn.__fdopen.b5 | .cloexec => Fn.__fdopen.b7
noncomputable def Search.cont : Search → Placement → Body KernelData
  | .plus => Fn.__fdopen.b6 | .cloexec => Fn.__fdopen.b8

abbrev Search.spills (k : Search) (p : Ptr) : List (Fin 6 × Ptr) :=
  [(1,k.pc),(2,p),(3,Strchr.returnPC),(4,k.key.char)]
abbrev Search.frame (k : Search) : Frame KernelData := .call "__fdopen" k.next (some ⟨64,k.pc⟩)

/-- The two strchr calls in __fdopen return null on "rb". Both preserve the
FILE, descriptor and mode registers and write exactly the four stack words. -/
theorem findFlag {c m p v} (g : ModeSearch.Layout 5 ⟨v,m⟩ (mode c)) (r : Registers c v)
    (bx : word v 3=p) (k : Search) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 70 (block k.label k.body v m s) (block k.next k.cont w (save ⟨v,m⟩ (k.spills p) m) s) ∧
      word w 0=0 ∧ Registers c w ∧ word w 3=p := by
  let base : Call := ⟨v,m⟩
  let xs : List (Fin 6 × Ptr) := [(1,k.pc)]
  have wr := g.room.write (1 : Fin 6) (by decide)
  change Writable code m (Value.get 64 v[4]-8) 8 at wr
  have call_ : ∃ args, (block k.label k.body v m s).blockStep image=.ofOption
      (Thread.enterFn image "strchr" args (save base xs m) (k.frame::s)) ∧ word args 4=base.rsp-8 ∧
      word args 7=mode c ∧ word args 6=k.key.char ∧ CalleeSavedKept v args := by
    cases k <;> rw [Thread.blockStep_enter lookup] <;> simp only [Search.body]
    · rw [Fn.__fdopen.b5_eval]; dsimp only; rw [image_code,ite_eq_left wr]
      exact ⟨_,rfl,rfl,r.mode,rfl,CalleeSavedKept.refl _⟩
    · rw [Fn.__fdopen.b7_eval]; dsimp only; rw [image_code,ite_eq_left wr]
      exact ⟨_,rfl,rfl,r.mode,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨args,step,sp,ptr,char,saved⟩ := call_
  let inner : ModeSearch.Context := ⟨⟨args,save base xs m⟩,mode c,k.key⟩
  have pc : inner.ret=k.pc := by
    change memLoad (memStore m (slot base (1 : Fin 6)) k.pc) (word args 4) 64=_
    rw [sp]; apply memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have pre : ModeSearch.spec.pre inner args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,g.ready xs args k.key 1 (by decide) sp ?_ char ?_⟩
    · cases k <;> exact ptr
    · change inner.ret.toNat<Memory.userLimit; rw [pc]; cases k <;> decide
  obtain ⟨o,post,resume⟩ := StepsLe.call ModeSearch.within (c:=inner) lookup step pre
  obtain ⟨ret,ax,mem⟩ := post
  have accepted : Frame.accepts (some ⟨64,k.pc⟩) o.tag=true := by rw [ret.1,pc]; cases k <;> decide
  have entry : Thread.enter image "__fdopen" k.next o.values o.store s=some (block k.next k.cont o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; cases k <;> rfl
  have walk := resume _ accepted entry
  have equal : o.store=save base (k.spills p) m := by
    rw [mem,ModeSearch.savedShift base inner.toCall 1 (n:=5) (by decide) sp]
    change save base [(2,word args 3),(3,Strchr.returnPC),(4,k.key.char)] (save base xs m)=_
    rw [saved.1,bx]; rfl
  rw [equal] at walk
  have kept := saved.trans ret.2.2
  refine ⟨_,walk.mono ?_,?_,r.kept kept ?_,kept.1.trans bx⟩
  · change max 1 (Fn.__fdopen.counts k.label).length+(9*k.key.stop+48+1)≤70; cases k <;> decide
  · change word o.values 0=k.key.answer at ax; cases k <;> exact ax
  · rw [ret.2.1]; change word args 4+8=_; rw [sp]; change word v 4-8+8=_; rw [r.sp]; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
