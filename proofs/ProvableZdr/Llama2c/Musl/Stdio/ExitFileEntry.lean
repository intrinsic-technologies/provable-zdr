import ProvableZdr.Llama2c.Musl.Stdio.FflushWindow
import ProvableZdr.Llama2c.Img.Evals522
import ProvableZdr.Llama2c.Img.Evals523

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem lookup : image.func "close_file"=some (Fn.close_file.ir place_close_file) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.close_file.fn,place_close_file⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="close_file")) rfl

noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"close_file",i,0,⟨v,b place_close_file,m⟩,s⟩

abbrev fp := Fflush.fp
def pushed (c : Call) := memStore c.mem (c.rsp-8) (word c.args 3)
abbrev pushFrame (c : Call) := KeptBytes.store c.mem (c.rsp-8) (word c.args 3)

structure Room (c : Call) : Prop where
  access : FileAccess c.mem (fp c)
  nonnull : fp c≠0
  lock : field c.mem (fp c) 140 32= -1
  write : Writable code c.mem (c.rsp-8) 8
  apart : Apart c.mem (c.rsp-8) 8 (fp c) fileBytes

theorem Room.pushedField {c} (g : Room c) (off bits : Nat) (hi : off+bits/8≤fileBytes) (lo : 0<bits/8) :
    field (pushed c) (fp c) off bits=field c.mem (fp c) off bits := by
  apply (pushFrame c).load (g.access.readAt off _ hi lo).1
  intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (g.access.apartFrame g.apart off _ hi lo).symm

structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-8
  pointer : word v 3=fp c
  bp : word v 5=word c.args 5
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem enter {c} (g : Room c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "close_file" c.args c.mem s=some t ∧ StepsLe image 7 t (block 2 Fn.close_file.b2 w (pushed c) s) ∧ Live c w := by
  have start : Thread.enterFn image "close_file" c.args c.mem s=some (block 0 Fn.close_file.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have first : ∃ v, (block 0 Fn.close_file.b0 c.args c.mem s).blockStep image=.next (block 1 Fn.close_file.b1 v c.mem s) ∧
      word v 4=c.rsp ∧ word v 7=fp c ∧ CalleeSavedKept c.args v := by
    have live : c.args[7].get 64≠0 := g.nonnull
    rw [Thread.blockStep_enter lookup,Fn.close_file.b0_eval]
    simp only [Refine.testFlags_ZF,BitVec.and_self,beq_iff_eq,live,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.close_file.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨v,go,sp,di,keep⟩ := first
  have read := (pushFrame c).readable (g.access.readAt 140 4 (by decide) (by decide))
  have eq : memLoad (pushed c) (fp c+140) 32= -1 := (g.pushedField 140 32 (by decide) (by decide)).trans g.lock
  have second : ∃ w, (block 1 Fn.close_file.b1 v c.mem s).blockStep image=.next (block 2 Fn.close_file.b2 w (pushed c) s) ∧ Live c w := by
    have bx := keep.1; unfold word at bx sp di
    rw [Thread.blockStep_enter lookup,Fn.close_file.b1_eval,sp,bx,di,image_code,ite_eq_left g.write]
    change Readable (pushed c) (fp c+140) 4 at read
    unfold pushed word at read eq
    rw [ite_eq_left read,eq]
    exact ⟨_,rfl,⟨rfl,rfl,keep.2.1,keep.2.2.1,keep.2.2.2.1,keep.2.2.2.2.1,keep.2.2.2.2.2.1,keep.2.2.2.2.2.2⟩⟩
  obtain ⟨w,branch,reg⟩ := second
  exact ⟨_,w,start,(StepsLe.blockAt lookup go (n:=2) (by decide)).trans (StepsLe.blockAt lookup branch (n:=5) (by decide)),reg⟩

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
