import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup
import ProvableZdr.Llama2c.Musl.Stdio.FwritexTail
import ProvableZdr.Llama2c.Musl.Stdio.WriterCase

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure DirectReady (c : Call) (first : Bool) : Prop where
  entry : Entry c
  ret : c.Returnable
  allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false
  overflow : (field (setup c) (fp c) 32 64-writePos c (setup c)).toNat < (count c).toNat
  target : field (setup c) (fp c) 72 64=link (writer first)
  callback : ∀ inner, TailChild c inner (setup c) → ∃ a : WriterCase.Activation first, WriterCase.caller first a=inner ∧ WriterCase.ready first a

abbrev Out := CFG.Output Value KernelData Reg.count
abbrev Log := List (KernelState × Decision)

def DirectPost (c : Call) (first : Bool) (o : Out) (rs : Log) : Prop :=
  c.Returns o ∧ (word o.values 0=0 ∨ word o.values 0=count c) ∧ NoArmedTimer o.store ∧
    ∃ a : WriterCase.Activation first, TailChild c (WriterCase.caller first a) (setup c) ∧ WriterCase.ready first a ∧ WriterCase.post first a o rs

def directSpec : CallsSpec true where
  Ctx := Call × Bool
  pre a v m := a.1.Holds v m ∧ DirectReady a.1 a.2
  post a := DirectPost a.1 a.2

theorem TailChild.returned {c inner m} (h : TailChild c inner m) (e : ExitFrame c m) {o} (abi : inner.Returns o) : c.Returns o := by
  have pc : inner.ret=c.ret := by
    unfold Call.ret; rw [h.memory,h.stack]
    simpa [spills,StackWords.readSaved,StackWords.slot] using e.saved 0 (by decide)
  exact ⟨abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc),abi.2.1.trans (congrArg (·+8) h.stack),h.saved.trans abi.2.2⟩

private theorem route {c first} (h : DirectReady c first) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "__fwritex" c.args c.mem s=some t ∧ TailChild c inner (setup c) ∧
      ∀ u, Thread.enterFn image (writer first) inner.args inner.mem s=some u → StepsLe image 55 t u := by
  obtain ⟨t,v,start,front,regs,rax⟩ := setupEntry h.entry h.allowed s
  have file := WriteRequest.fileAccessOfSpace h.entry.file (setupFrame c).space
  obtain ⟨w,test,wr,_⟩ := choose regs file s
  rw [rax,ite_eq_left h.overflow] at test
  obtain ⟨inner,child,go⟩ := tail wr (h.entry.exitSetup h.ret) file first h.target s
  refine ⟨t,inner,start,child,?_⟩; intro u entered
  rw [entered] at go
  exact ((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 1).length≤4))).trans
    (StepsLe.blockAt lookup go (by decide : max 1 (Fn.__fwritex.counts 10).length≤10))).mono (by decide)

private theorem outcome {c first o rs} (h : DirectReady c first) {a : WriterCase.Activation first}
    (child : TailChild c (WriterCase.caller first a) (setup c)) (ready : WriterCase.ready first a) (post : WriterCase.post first a o rs) :
    DirectPost c first o rs := by
  obtain ⟨abi,val,nt⟩ := WriterCase.postReturn ready post
  refine ⟨child.returned (h.entry.exitSetup h.ret) abi,?_,nt,a,child,ready,post⟩
  exact val.imp id (fun eq => eq.trans child.count)

theorem directBudget : ∀ N, CallsBudgetAt image "__fwritex" directSpec N 150 := by
  intro N a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  rcases a with ⟨c,first⟩
  obtain ⟨t,inner,start,child,go⟩ := route h s
  obtain ⟨a,innerEq,ready⟩ := h.callback inner child
  subst inner
  have before := (setupFrame c).eq
  obtain ⟨b,store⟩ := before
  have input := child.memory.trans store
  obtain ⟨u,ent,body⟩ := WriterCase.uniformBudget first 0 a _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ s
  obtain ⟨j,cap,path⟩ := go u ent
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry (WriterCase.caller first a).mem tid :=
    (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have segment := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
    (Q:=fun observed u => CallsEnd image directSpec (c,first) s tid obs acc observed u K) (by
      intro observed end_ endpoint
      rcases endpoint with ((⟨F,o,rs,found,last,stack,what,post,log⟩|⟨_,_,impossible,_⟩)|⟨_,_,impossible,_⟩)
      · exact CallsEnd.of_returnThread ⟨F,found,last,stack,what⟩ (outcome h child ready post) log
      · exact impossible.elim
      · exact impossible.elim)
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) path segment).mono
  split <;> omega

theorem directContract : SatisfiesCalls image "__fwritex" directSpec := fun N => ⟨_,directBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
