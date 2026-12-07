import ProvableZdr.Llama2c.Musl.Stdio.HeapTail
import ProvableZdr.Llama2c.Img.Evals162
import ProvableZdr.Llama2c.Img.Evals166

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem freeLookup : image.func "__libc_free"=some (Fn.__libc_free.ir place___libc_free) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__libc_free.fn,place___libc_free⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__libc_free")) rfl

private noncomputable abbrev freeBlock (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"__libc_free",i,0,⟨v,b place___libc_free,m⟩,[]⟩

def nullSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ word v 7=0
  post c o := c.Returns o ∧ o.store=c.mem

/-- fclose's getln buffer is null. The public free trampoline and its null
branch return in four instructions, preserving all heap and kernel state. -/
theorem nullWithin : SatisfiesWithin image "free" nullSpec (fun _ => 4) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,null⟩
  have enter : Thread.enterFn image "__libc_free" c.args c.mem []=some (freeBlock 0 Fn.__libc_free.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func freeLookup]; rfl
  obtain ⟨t,ent,start⟩ := FileHeap.jump true c.args c.mem []
  have path := start _ enter
  have branch : ∃ v, (freeBlock 0 Fn.__libc_free.b0 c.args c.mem).blockStep image=.next (freeBlock 38 Fn.__libc_free.b38 v c.mem) ∧
      word v 4=c.rsp ∧ CalleeSavedKept c.args v := by
    unfold word at null
    rw [Thread.blockStep_enter freeLookup,Fn.__libc_free.b0_eval,null]
    exact ⟨_,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨v,branch,sp,abi⟩ := branch
  have finish : ∃ o, (freeBlock 38 Fn.__libc_free.b38 v c.mem).blockStep image=.done o ∧ c.Returns o ∧ o.store=c.mem := by
    unfold word at sp
    rw [Thread.blockStep_enter freeLookup,Fn.__libc_free.b38_eval,sp]
    have tag : memLoad c.mem c.rsp 64=c.ret := rfl
    simp only [ret.1,tag,ret.2,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,abi⟩,rfl⟩
  obtain ⟨o,done_,post⟩ := finish
  exact ⟨t,o,ent,(path.exec ((StepsLe.blockAt freeLookup branch (n:=2) (by decide)).exec
    (ExecWithin.doneAt freeLookup done_ (n:=1) (by decide)))).mono (by change 1+(2+1)≤4; decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
