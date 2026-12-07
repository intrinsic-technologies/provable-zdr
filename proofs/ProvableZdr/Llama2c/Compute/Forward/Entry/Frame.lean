import ProvableZdr.Llama2c.Compute.Forward.StackSlots
import ProvableZdr.Llama2c.Compute.Forward.Return

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

def sp (c : Call) := c.rsp-360
def pushes (c : Call) : List Slot :=
  [⟨352,64,word c.args 15⟩,⟨344,64,word c.args 14⟩,⟨336,64,word c.args 13⟩,
   ⟨328,64,word c.args 12⟩,⟨320,64,word c.args 5⟩,⟨312,64,word c.args 3⟩]
def entrySlots (c : Call) := pushes c ++ [⟨56,64,word c.args 7⟩]
def initialStore (c : Call) := Slot.record (sp c) c.mem (entrySlots c)

/-- The six concrete push slots establish exactly the save area consumed by
    forward's epilogue. The transformer spill and the return word are separate. -/
theorem saved {c : Call} (p : Musl.Fmt.Region c.mem (sp c) 368) (ret : c.Returnable) :
    Return.Saved c (initialStore c) (sp c) := by
  have rsp : sp c+360=c.rsp := BitVec.sub_add_cancel ..
  have spill := Slot.frame (sp c) c.mem (entrySlots c)
  have read (off : Nat) (fit : Fits off 8 368)
      (ok : (entrySlots c).all (fun s => decide (Slot.Valid 368 off 64 s))=true) :=
    Slot.load p (bits:=64) fit (entrySlots c) (fun s hs => of_decide_eq_true ((List.all_eq_true.mp ok) s hs))
  refine ⟨spill.readable (p.readAt 312 56 (by decide) (by decide)),rsp,?_,?_,?_,?_,?_,?_,?_,ret.2⟩
  · exact read 312 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid])
  · exact read 320 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid])
  · exact read 328 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid])
  · exact read 336 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid])
  · exact read 344 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid])
  · exact read 352 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid])
  · apply Eq.trans (read 360 ⟨by decide,by decide⟩ (by simp [entrySlots,pushes,Slot.Valid]))
    change memLoad c.mem (sp c+360) 64=c.ret
    rw [rsp]; rfl

theorem modelPtr {c : Call} (p : Musl.Fmt.Region c.mem (sp c) 368) :
    memLoad (initialStore c) (sp c+56) 64=word c.args 7 := by
  apply Slot.load p (bits:=64) (⟨by decide,by decide⟩ : Fits 56 8 368) (entrySlots c)
  intro s hs
  simp only [entrySlots,pushes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h|h <;> subst s <;> simp [Slot.Valid]

end ProvableZdr.Llama2c.Compute.Forward.Entry
