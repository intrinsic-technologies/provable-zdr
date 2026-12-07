import ProvableZdr.Llama2c.Musl.Stdio.WriteBoundary
import ProvableZdr.Llama2c.Musl.Stdio.StdoutCall

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem WriteRequest.Post.amount {a o rs} (p : WriteRequest.Post a o rs) :
    word o.values 0=0 ∨ word o.values 0=WriteRequest.count a.caller := by
  obtain ⟨_,_,_,_,_,_,v,_,_,_,_,_,_,_,_,back⟩ := p
  have val := back.result
  split at val
  · exact .inl val
  · exact .inr val

theorem StdoutWrite.Post.amount {a o rs} (p : StdoutWrite.Post a o rs) :
    word o.values 0=0 ∨ word o.values 0=word a.caller.args 2 := by
  obtain ⟨_,_,_,_,_,_,_,inner,mid,_,_,_,_,child,body,val,_⟩ := p
  rw [val]
  rcases body.amount with zero|count
  · exact .inl zero
  · exact .inr (count.trans child.count)

namespace WriterCase

/-- The permanent stdout callback performs one ioctl on its first write.
All later stdout writes and every stderr write use the ordinary callback. -/
abbrev Activation (first : Bool) := if first then StdoutWrite.Activation else WriteRequest.Activation

def caller : (first : Bool) → Activation first → Call
  | false,a => a.caller
  | true,a => a.caller

def spec : (first : Bool) → CallsSpec true
  | false => WriteRequest.spec
  | true => StdoutWrite.spec

def ready : (first : Bool) → Activation first → Prop
  | false,a => WriteRequest.Ready a
  | true,a => StdoutWrite.Ready a

def post : (first : Bool) → Activation first → CFG.Output Value KernelData Reg.count → List (KernelState × Decision) → Prop
  | false,a => WriteRequest.Post a
  | true,a => StdoutWrite.Post a

def name (first : Bool) : Sym := if first then "__stdout_write" else "__stdio_write"

theorem budget (first : Bool) : ∀ N, CallsBudgetAt image (name first) (spec first) N (if first then 95 else 71) := by
  cases first
  · exact WriteRequest.budget
  · exact StdoutWrite.budget

def uniform (first : Bool) : CallsSpec true where
  Ctx := Activation first
  pre a v m := (caller first a).Holds v m ∧ ready first a
  post a := post first a

theorem uniformBudget (first : Bool) : ∀ N, CallsBudgetAt image (name first) (uniform first) N (if first then 95 else 71) := by
  cases first
  · intro N a v m sz hp s
    exact WriteRequest.budget N a v m sz ⟨hp.1.1,hp.1.2,hp.2⟩ s
  · exact StdoutWrite.budget

theorem postReturn {first a o rs} (r : ready first a) (p : post first a o rs) :
    (caller first a).Returns o ∧ (word o.values 0=0 ∨ word o.values 0=word (caller first a).args 2) ∧ NoArmedTimer o.store := by
  cases first with
  | false =>
    change WriteRequest.Post _ _ _ at p
    exact ⟨(p.boundary r).1,p.amount,(p.boundary r).2.2.1⟩
  | true =>
    change StdoutWrite.Post _ _ _ at p
    have abi := p.1
    have val := p.amount
    obtain ⟨_,_,_,_,_,_,_,inner,mid,_,_,_,io,child,body,_,store⟩ := p
    have innerReady := (show StdoutWrite.Ready _ from r).child _ _ _ _ _ io inner child
    exact ⟨abi,val,store ▸ (body.boundary innerReady.1).2.2.1⟩

end WriterCase
end ProvableZdr.Llama2c.Musl.Stdio
