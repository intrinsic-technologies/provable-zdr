import ProvableZdr.Llama2c.Musl.Stdio.FgetsMarker
import ProvableZdr.Llama2c.Musl.Stdio.FgetsString

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Prompt where
  caller : Call
  id : TtyId
  tty : Tty
  space : AddressSpace
  suffix : List Tty.Input

abbrev Prompt.op (a : Prompt) (body : List UInt8) := Uflow.Input.line a.id a.tty a.space body a.suffix

theorem Child.space {c inner op o rs} (child : Child c inner) (ready : Uflow.Ready ⟨inner,op⟩)
    (post : Uflow.Post ⟨inner,op⟩ o rs) : Memory.space o.store = Memory.space c.mem :=
  (post.boundary ready).1.trans (child.mem ▸ (called_frame c).space)

structure BlankRoom (c : Call) (m : KernelData) : Prop where
  nonnull : dest c ≠ 0
  write : Writable code m (dest c) 1
  term : Writable code m (dest c+1) 1
  separate : Apart m (dest c) 1 (dest c+1) 1
  stack : ∀ i : Slot, i.val ≤ 6 → Apart m (slot c i) 8 (dest c) 1 ∧ Apart m (slot c i) 8 (dest c+1) 1

theorem BlankRoom.ofSpace {c k m} (h : BlankRoom c k) (hs : Memory.space m = Memory.space k) : BlankRoom c m := by
  have wr {p : Ptr} (hw : Writable code k p 1) : Writable code m p 1 :=
    ⟨hw.1,Accessible.of_space' hs hw.2.1,fun x hx => Apart.of_space' hs (hw.2.2 x hx)⟩
  exact ⟨h.nonnull,wr h.write,wr h.term,Apart.of_space' hs h.separate,fun i hi =>
    ⟨Apart.of_space' hs (h.stack i hi).1,Apart.of_space' hs (h.stack i hi).2⟩⟩

def blankBytes (c : Call) : List Range := [(dest c,1),(dest c+1,1)]

theorem blankReturn {c v m} (f : ExitFrame c m) (r : Registers c v) (pos : word v 12 = dest c)
    (len : word v 15 = 511) (val : word v 0 = 10) (room : BlankRoom c m) :
    ∃ o, ExecWithin image 25 (block 29 Fn.fgets.b29 v m) o ∧ c.Returns o ∧ word o.values 0 = dest c ∧
      memLoad o.store (dest c) 8 = 10 ∧ memLoad o.store (dest c+1) 8 = 0 ∧ KeptBytes m o.store (blankBytes c) := by
  let firstStore := memStore m (dest c) (10 : BitVec 8)
  have one : KeptBytes m firstStore [(dest c,1)] := KeptBytes.store ..
  obtain ⟨w,toLF,regs,nx,_⟩ := head r pos len 10 val room.write
  simp only [↓reduceIte] at toLF
  have frame := f.kept one (fun i hi _ hw => by obtain rfl := List.mem_singleton.mp hw; exact (room.stack i hi).1)
  have wr := one.writable room.term
  obtain ⟨o,path,abi,rc,mem⟩ := terminate regs frame room.nonnull (dest c+1) nx wr
    (fun i hi => Apart.of_space' one.space (room.stack i hi).2)
  refine ⟨o,toLF.exec path,abi,rc,?_⟩
  rw [mem]
  have two := KeptBytes.store firstStore (dest c+1) (0 : BitVec 8)
  have firstByte : memLoad firstStore (dest c) 8 = 10 :=
    memLoad_memStore_kernel code m _ (by decide) (by decide) _ room.write
  refine ⟨(two.load room.write.1 (fun w hw => ?_)).trans firstByte,
    memLoad_memStore_kernel code firstStore _ (by decide) (by decide) _ wr,one.trans two⟩
  obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' one.space room.separate

def blankSpec : CallsSpec true where
  Ctx := Prompt
  pre a v m := a.caller.Holds v m ∧ Entry a.caller ∧ a.caller.Returnable ∧ BlankRoom a.caller m ∧
    ∀ inner, Child a.caller inner → Resume a.caller (a.op []) inner
  post a o rs := a.caller.Returns o ∧ word o.values 0 = dest a.caller ∧ memLoad o.store (dest a.caller) 8 = 10 ∧
    memLoad o.store (dest a.caller+1) 8 = 0 ∧ ∃ inner out,
      Child a.caller inner ∧ Uflow.Post ⟨inner,a.op []⟩ out rs ∧ KeptBytes out.store o.store (blankBytes a.caller)

theorem blank_budget : ∀ limit, CallsBudgetAt image "fgets" blankSpec limit 166 := by
  apply singleRefill blankSpec 25
  rintro a _ _ ⟨⟨rfl,rfl⟩,entry,ret,room,h⟩
  refine ⟨a.caller,a.op [],⟨rfl,rfl⟩,entry,?_⟩
  intro inner child _
  have resume := h inner child
  refine ⟨resume.ready,?_⟩
  intro out rs post
  obtain ⟨frame,saved,pos,len⟩ := child.restore entry ret resume post
  obtain ⟨o,path,abi,val,lf,nul,kept⟩ := blankReturn frame saved pos len post.2.1 (room.ofSpace (child.space resume.ready post))
  exact ⟨o,path,abi,val,lf,nul,inner,out,child,post,kept⟩

theorem blank_contract : SatisfiesCalls image "fgets" blankSpec := fun limit => ⟨166,blank_budget limit⟩

theorem blank_preserve {a o rs s H files old new} (post : blankSpec.post a o rs)
    (pre : blankSpec.pre a a.caller.args a.caller.mem)
    (inv : StdioInv s (FileHeap.owns H) files old a.caller.mem)
    (advance : Uflow.Transition s (a.op []) old new)
    (stack : StackApart a.caller.mem files (ranges a.caller (allSpills a.caller)))
    (destApart : StackApart a.caller.mem files (blankBytes a.caller))
    (nested : ∀ inner, Child a.caller inner → Uflow.Retained inner files ∧
      ∀ v m, Uflow.AfterToread inner v m → ∀ reader, Uflow.Reader inner m reader → (a.op []).Retained reader files) :
    StdioInv s (FileHeap.owns H) files new o.store := by
  obtain ⟨_,_,_,_,inner,out,child,returned,kept⟩ := post
  obtain ⟨away,callback⟩ := nested inner child
  have ready := (pre.2.2.2.2 inner child).ready
  exact (returned.preserve ready (child.invariant inv stack) advance away callback).afterStack kept
    (destApart.restrict (child.space ready returned) (fun _ h => h))

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
