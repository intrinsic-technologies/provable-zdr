import ProvableZdr.Llama2c.Musl.Stdio.FgetsMarker
import LinuxUserProofs.VM.PureCallBound

namespace ProvableZdr.Llama2c.ChatLoop.FgetsSticky
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio StackWords

def childWrites (c : Call) : List Range :=
  [(c.rsp-88,8),(c.rsp-112,8),(c.rsp-120,8),(stdin,fileBytes)]

def writes (c : Call) := ranges c (Fgets.allSpills c) ++ childWrites c

structure Layout (c : Call) (files : List OpenFileSlot) : Prop where
  entry : Fgets.Entry c
  ret : c.Returnable
  stack : StackApart c.mem files (ranges c (Fgets.allSpills c))
  child : ∀ inner, Fgets.Child c inner → Uflow.Room inner stdin ∧ Uflow.Retained inner files
  saved : ∀ i : Fgets.Slot, i.val ≤ 6 → ∀ r ∈ childWrites c, Apart c.mem (slot c i) 8 r.1 r.2

structure Result (c : Call) (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot)
    (o : Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  null : word o.values 0 = 0
  df : o.values[22] = c.args[22]
  streams : StdioInv s (FileHeap.owns H) files .eof o.store
  frame : KeptBytes c.mem o.store (writes c)

def pureSpec (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Layout c files ∧ StdioInv s (FileHeap.owns H) files .eof m
  post c := Result c s H files

theorem footprint {c inner : Call} (child : Fgets.Child c inner) :
    Uflow.writes inner (word inner.args 7) = childWrites c := by
  have sp : inner.rsp = c.rsp-80 := child.sp
  simp only [Uflow.writes,Uflow.slot,child.file,sp,childWrites,Musl.Stdio.fileBytes]
  rw [show c.rsp-80-8#64=c.rsp-88 by bv_omega,show c.rsp-80-32#64=c.rsp-112 by bv_omega,
    show c.rsp-80-40#64=c.rsp-120 by bv_omega]

private theorem restored {c inner o files} (layout : Layout c files) (child : Fgets.Child c inner)
    (frame : KeptBytes inner.mem o.store (childWrites c)) (abi : inner.Returns o) :
    Fgets.ExitFrame c o.store ∧ Fgets.Registers c o.values ∧ word o.values 12=Fgets.dest c := by
  have push : KeptBytes c.mem inner.mem (ranges c (Fgets.allSpills c)) := child.mem ▸ Fgets.called_frame c
  have nz : ∀ x ∈ Fgets.allSpills c, x.1 ≠ 0 := by
    intro x hx
    simp only [Fgets.allSpills,Fgets.spills,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  obtain ⟨_,sp,bx,_,r12,r13,r14,_,control⟩ := abi
  refine ⟨⟨fun i _ => frame.readable (push.readable (layout.entry.room.read i)),?_,layout.ret.2⟩,
    ⟨bx.trans child.bx,?_,r13.trans child.dest,r14.trans child.lock,control.trans child.ctrl⟩,r12.trans child.pos⟩
  · intro i hi
    rw [frame.load (layout.entry.room.read i).1 (fun r hr => Apart.of_space' push.space (layout.saved i hi r hr)),
      child.mem,Fgets.called_save]
    exact save_load c layout.entry.room i _ _ rfl nz
  · rw [sp,child.sp]; unfold slot; dsimp; bv_omega

/-- A 512-byte read on drained stdin after VEOF is syscall-free. It returns
    null and keeps the previous user buffer and saved slots outside its writes. -/
theorem within (s H files) : SatisfiesWithin Img.image "fgets" (pureSpec s H files) (fun _ => 79) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,layout,inv⟩
  obtain ⟨t,inner,called,entry,child,innerEntry,front⟩ := Fgets.toUflow c layout.entry []
  have stream := child.invariant inv layout.stack
  obtain ⟨room,retained⟩ := layout.child inner child
  have ret : inner.Returnable := by
    refine ⟨?_,?_⟩
    · rw [child.sp,child.mem]; exact (Fgets.called_frame c).readable (layout.entry.room.read 10)
    · rw [child.guard layout.entry]; decide
  obtain ⟨u,o,start,path,abi,value,frame⟩ := Uflow.sticky_within inner _ _
    (Uflow.stdin_pre inner ret room child.file stream)
  obtain ⟨u',o',start',⟨_,_,_,steps',done'⟩,_,_,post⟩ := Uflow.sticky_invariant s H files inner _ _
    ⟨⟨rfl,rfl⟩,ret,room,child.file,stream,retained⟩
  obtain rfl := Option.some.inj (start.symm.trans start')
  have same : o=o' := by
    obtain ⟨_,_,_,steps,done_⟩ := path
    exact StepsN.done_unique steps done_ steps' done'
  subst o'
  rw [footprint child] at frame
  obtain ⟨saved,regs,pos⟩ := restored layout child frame abi
  obtain ⟨out,tail_,returned,null,mem⟩ := Fgets.markerReturn saved regs pos value
  obtain ⟨j,x,hj,body,back⟩ := path.under (Thread.enterFn_stack_eq start) (Fgets.frames [])
  rw [Thread.enterFn_stack (stack:=[]) _,start] at innerEntry
  obtain rfl := Option.some.inj innerEntry
  have tag := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) (child.guard layout.entry))
  rw [Fgets.hardwareReturn o [] tag] at back
  have resume : StepsLe Img.image 39 _ _ := ⟨j+1,by change j≤38 at hj; omega,body.trans (.succ back (.zero _))⟩
  have full := (front.trans resume).exec tail_
  have startBlock := entry
  rw [Thread.enterFn_of_func Fgets.lookup] at startBlock
  have df := Musl.Stdio.Direction.within (by decide) startBlock full
  have push : KeptBytes c.mem inner.mem (ranges c (Fgets.allSpills c)) := child.mem ▸ Fgets.called_frame c
  exact ⟨t,out,entry,full,returned,null,df,mem ▸ post,mem ▸ push.trans frame⟩

/-- The public every-reply formulation keeps exactly the incoming history.
    Release callers supply the absence of armed timers at entry. -/
def spec (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) : CallsSpec true where
  Ctx := Call
  pre c v m := (pureSpec s H files).pre c v m ∧ NoArmedTimer m
  post c o rs := Result c s H files o ∧ rs=[]

theorem budget (s H files limit) : CallsBudgetAt Img.image "fgets" (spec s H files) limit 79 := by
  intro c v m _ ⟨pre,quiet⟩ st
  obtain ⟨t,o,start,path,result⟩ := within s H files c v m pre
  have under : Thread.enterFn Img.image "fgets" v m st = some (t.withStack st) := by
    rw [Thread.enterFn_stack (stack:=[]) _,start]; rfl
  refine ⟨_,under,?_⟩
  intro K L tid _ _ α obs acc
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr start)
  apply CallReturn.segment path (Thread.enterFn_stack_eq start) st (store ▸ quiet) (fun loc => loc.enterFn start)
  intro u returned
  exact CallsEnd.of_returnThread (rs:=[]) returned ⟨result,rfl⟩ (by simp [callsObserved])

theorem contract (s H files) : SatisfiesCalls Img.image "fgets" (spec s H files) :=
  fun limit => ⟨79,budget s H files limit⟩

end ProvableZdr.Llama2c.ChatLoop.FgetsSticky
