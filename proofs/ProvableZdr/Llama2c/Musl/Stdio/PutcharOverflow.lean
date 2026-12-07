import ProvableZdr.Llama2c.Musl.Stdio.PutcharTail
import ProvableZdr.Llama2c.Musl.Stdio.OverflowWrite
import ProvableZdr.Llama2c.Musl.Stdio.OverflowBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio.Putchar
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure SlowRoom (c : Call) : Prop where
  file : FileAccess c.mem stdout
  rep : FileRep c.mem stdout .stdout
  slow : line c ∨ pos c=last c

theorem Tail.returnByte {c inner} (h : Tail c inner) : Overflow.value inner=value c := by
  unfold Overflow.value Overflow.byte; rw [h.arg]; unfold value byte; bv_omega

structure SlowBuffer (c : Call) : Prop extends SlowRoom c where
  core : ∀ inner, Tail c inner → Overflow.BufferedRoom inner

def slowBufferSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ SlowBuffer c
  post c o := c.Returns o ∧ word o.values 0=value c ∧ ∃ inner, Tail c inner ∧ Overflow.BufferedPost inner o

/-- A previously unoriented stdout can buffer the character after __towrite
establishes its write window, even though putchar entered __overflow. -/
theorem slowBufferWithin : SatisfiesWithin image "putchar" slowBufferSpec (fun _ => 57) := by
  intro c v m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,inner,start,child,go⟩ := dispatch h.file h.rep h.slow []
  obtain ⟨u,o,entered,path,post⟩ := Overflow.bufferedWithin inner _ _ ⟨⟨rfl,rfl⟩,h.core inner child⟩
  exact ⟨t,o,start,(go u entered).exec path,child.returned post.abi,post.result.trans child.returnByte,inner,child,post⟩

structure SlowWrite (c : Call) (first : Bool) : Prop extends SlowRoom c where
  core : ∀ inner, Tail c inner → Overflow.WriteRoom inner first

def WritePost (c : Call) (first : Bool) (o : Overflow.Out) (rs : Overflow.History) : Prop :=
  c.Returns o ∧ (word o.values 0=value c ∨ word o.values 0=0xffffffff) ∧
    ∃ inner, Tail c inner ∧ Overflow.WritePost inner first o rs

def writeSpec : CallsSpec true where
  Ctx := Call × Bool
  pre a v m := a.1.Holds v m ∧ SlowWrite a.1 a.2
  post a := WritePost a.1 a.2

theorem finishWrite {c inner first o rs} (child : Tail c inner) (body : Overflow.WritePost inner first o rs) :
    WritePost c first o rs := by
  refine ⟨child.returned body.1,?_,inner,child,body⟩
  obtain ⟨_,_,_,_,mid,_,_,_,_,_,_,val⟩ := body
  split at val
  · exact .inl (val.trans child.returnByte)
  · exact .inr val

theorem writeBudget : ∀ N, CallsBudgetAt image "putchar" writeSpec N 157 := by
  intro lim a v m _ pre s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,inner,start,child,go⟩ := dispatch h.file h.rep h.slow s
  obtain ⟨u,entered,body⟩ := Overflow.writeBudget 0 (inner,first) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core inner child⟩ s
  obtain ⟨j,cap,path⟩ := go u entered
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid := child.memory ▸ (show CallsTaskEntry c.mem tid from ⟨cur,only⟩)
  have segment := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
    (Q:=fun observed u => CallsEnd image writeSpec (c,first) s tid obs acc observed u K) (by
      intro observed end_ endpoint
      rcases endpoint with ((⟨F,o,rs,found,last,stack,what,post,log⟩|⟨_,_,impossible,_⟩)|⟨_,_,impossible,_⟩)
      · exact CallsEnd.of_returnThread ⟨F,found,last,stack,what⟩ (finishWrite child post) log
      · exact impossible.elim
      · exact impossible.elim)
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path segment).mono (by omega)

theorem writeContract : SatisfiesCalls image "putchar" writeSpec := fun N => ⟨157,writeBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Putchar
