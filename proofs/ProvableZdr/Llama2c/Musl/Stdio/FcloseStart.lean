import ProvableZdr.Llama2c.Musl.Stdio.FcloseCallback
import ProvableZdr.Llama2c.Musl.Stdio.FcloseFree
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- At both ordinary release closes the FILE has consumed its read window.
The checkpoint has just sought to the end and the tokenizer has read the
last vocabulary entry. The caller supplies that cursor equality. -/
structure StartRoom (c : Call) : Prop where
  entry : Fflush.Entry c
  flush : ∀ inner, Child c inner (pushed c) flushPC → Fflush.EmptyRoom inner
  callback : ∀ inner, Child c inner (pushed c) flushPC →
    FileAccess (Fflush.emptyStore inner) (fp c) ∧ field (Fflush.emptyStore inner) (fp c) 24 64=link "__stdio_close" ∧
    Writable code (Fflush.emptyStore inner) (childSlot c) 8

/-- The linked fclose flushes all cursors and enters its close callback
with the flush result zero in RBP. -/
theorem start {c} (h : StartRoom c) (s : List (Frame KernelData)) :
    ∃ t inner a u, Thread.enterFn image "fclose" c.args c.mem s=some t ∧
      Thread.enterFn image "__stdio_close" a.args a.mem (frame 3 closePC::s)=some u ∧
      StepsLe image 41 t u ∧ Child c inner (pushed c) flushPC ∧
      Child c a (Fflush.emptyStore inner) closePC ∧ word a.args 5=0 := by
  obtain ⟨t,v,ent,first,r,di⟩ := enter h.entry s
  obtain ⟨inner,g,childEnt,second,child⟩ := flush h.entry r di s
  have pre : Fflush.emptySpec.pre inner inner.args inner.mem := ⟨⟨rfl,rfl⟩,h.flush inner child⟩
  obtain ⟨o,post,j,n,z,entry,cap,walk,done_⟩ := Fflush.emptyWithin.under pre (frame 2 flushPC::s)
  have same := Option.some.inj (childEnt.symm.trans entry); subst j
  have pc := child.guard ((Fflush.pushFrame c).writable (h.entry.room.write 4 (by decide)))
  have ret : z.step image=.next (block 2 Fn.fclose.b2 o.values o.store s) := by
    have accept : Frame.accepts (some ⟨64,flushPC⟩) o.tag=true := by rw [post.1.1,pc]; decide
    rw [done_,Thread.ret_call_of_accepts accept,Thread.enter_of_func lookup]; rfl
  have flushed : StepsLe image 30 g (block 2 Fn.fclose.b2 o.values o.store s) :=
    ⟨n+1,by change n≤29 at cap; omega,walk.trans (.succ ret (.zero _))⟩
  obtain ⟨access,cb,wr⟩ := h.callback inner child
  have store : o.store=Fflush.emptyStore inner := post.2.2.1
  rw [store] at flushed
  obtain ⟨a,u,closeEnt,path,args,bp⟩ := close (child.live post.1) access cb wr s
  have zero : word o.values 0=0 := post.2.1
  rw [zero] at bp
  exact ⟨t,inner,a,u,ent,closeEnt,((first.trans second).trans flushed).trans path,child,args,bp⟩

/-- `start` with the direction flag: `__stdio_close` is entered with the caller's DF. -/
theorem startDF {c} (h : StartRoom c) (s : List (Frame KernelData)) :
    ∃ t inner a u, Thread.enterFn image "fclose" c.args c.mem s=some t ∧
      Thread.enterFn image "__stdio_close" a.args a.mem (frame 3 closePC::s)=some u ∧
      StepsLe image 41 t u ∧ Child c inner (pushed c) flushPC ∧
      Child c a (Fflush.emptyStore inner) closePC ∧ word a.args 5=0 ∧ a.args[22]=c.args[22] := by
  obtain ⟨t,inner,a,u,ent,closeEnt,path,child,args,bp⟩ := start h []
  obtain ⟨t',u',ent',closeEnt',path',df⟩ :=
    Direction.nestedPrefix (f:="fclose") (g:="__stdio_close") (by decide) ent closeEnt path s
  exact ⟨t',inner,a,u',ent',closeEnt',path',child,args,bp,df⟩

theorem Child.closeResume {c a m o} (h : Child c a m closePC) (wr : Writable code m (childSlot c) 8) (ret : a.Returns o)
    (s : List (Frame KernelData)) : Thread.ret image (frame 3 closePC::s) o=.next (block 3 Fn.fclose.b3 o.values o.store s) := by
  have accept : Frame.accepts (some ⟨64,closePC⟩) o.tag=true := by rw [ret.1,h.guard wr]; decide
  rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func lookup]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
