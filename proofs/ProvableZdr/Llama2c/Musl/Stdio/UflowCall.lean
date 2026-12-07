import ProvableZdr.Llama2c.Musl.Stdio.UflowInput
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.Uflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Activation where
  caller : Call
  input : Input

structure Ready (a : Activation) : Prop where
  ptr : word a.caller.args 7 = stdin
  file : FileRep a.caller.mem stdin .stdin
  live : memLoad a.caller.mem stdin 32 &&& 16 = 0
  ret : a.caller.Returnable
  room : Room a.caller stdin
  byte : Readable a.caller.mem (slot a.caller 9) 1
  child : ∀ v m, AfterToread a.caller v m → ∀ inner, Reader a.caller m inner →
    a.input.Pre inner ∧ ∀ d ∈ ([0,8] : List Nat), ∀ w ∈ a.input.writes inner,
      Apart inner.mem (slot a.caller d) 8 w.1 w.2

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0 = a.input.value ∧ o.values[22] = a.caller.args[22] ∧
    ∃ v m inner childOut, AfterToread a.caller v m ∧ Reader a.caller m inner ∧
      a.input.Post inner childOut rs ∧ o.store = childOut.store

def liveSpec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post := Post

private theorem childFrame {a v m inner} (ready : Ready a) (after : AfterToread a.caller v m)
    (child : Reader a.caller m inner) :
    inner.ret = readPC ∧ Memory.space inner.mem = Memory.space a.caller.mem ∧
    memLoad inner.mem (slot a.caller 8) 64 = word a.caller.args 3 ∧
    memLoad inner.mem a.caller.rsp 64 = a.caller.ret ∧ inner.mem.current = a.caller.mem.current ∧
    inner.mem.tasks = a.caller.mem.tasks := by
  let c := a.caller
  have link := KeptBytes.store m (slot c 32) readPC
  have kept (d : Nat) (hd : d ∈ depths) (ne : d ≠ 32) :
      memLoad inner.mem (slot c d) 64 = memLoad m (slot c d) 64 := by
    rw [child.memory]
    apply link.load (ready.room.read d hd).1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' after.frame.space (ready.room.separate d hd 32 (by decide) ne)
  have save := (kept 8 (by decide) (by decide)).trans after.savedRbx
  have ret := kept 0 (by decide) (by decide)
  rw [show slot c 0 = c.rsp by simp [slot]] at ret
  have total := after.frame.trans link
  obtain ⟨back,eq⟩ := total.eq
  have memory : inner.mem = {a.caller.mem with backing := back} := child.memory.trans eq
  refine ⟨?_,child.memory ▸ total.space,save,ret.trans after.returnWord,by rw [memory],by rw [memory]⟩
  change memLoad inner.mem inner.rsp 64 = readPC
  rw [child.stack,child.memory]
  exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (after.frame.writable (ready.room.write 32 (by decide) (by decide)))

private theorem complete {a v m inner o rs} (ready : Ready a) (after : AfterToread a.caller v m)
    (child : Reader a.caller m inner) (direction : inner.args[22] = a.caller.args[22]) (post : a.input.Post inner o rs) :
    ∃ final, ExecWithin image 7 (block 3 Fn.__uflow.b3 o.values o.store) final ∧ Post a final rs := by
  obtain ⟨pre,away⟩ := ready.child _ _ after _ child
  have res := a.input.result pre post
  obtain ⟨_,view,rbx,ret,_,_⟩ := childFrame ready after child
  have entire := res.space.trans view
  have read {p n} (h : Readable a.caller.mem p n) : Readable o.store p n := ⟨h.1,Accessible.of_space' entire h.2⟩
  have ax (d : Nat) (hd : d ∈ ([0,8] : List Nat)) (low : (slot a.caller d).toNat+8 ≤ Memory.userLimit) :=
    res.load (slot a.caller d) 64 low (away d hd)
  have skip : slot a.caller 0 = a.caller.rsp := by simp [slot]
  have restore := ax 0 (by decide) (skip ▸ ready.ret.1.1)
  rw [skip] at restore
  obtain ⟨_,sp,_,bp,r12,r13,r14,r15,ctrl⟩ := res.abi
  have saved : ReturnFrame a.caller o.values o.store :=
    ⟨⟨by rw [sp,child.stack]; unfold slot; bv_omega,bp.trans child.bp,r12.trans child.r12,
      r13.trans child.r13,r14.trans child.r14,r15.trans child.r15,ctrl.trans child.control⟩,
      read (ready.room.read 8 (by decide)),read ready.ret.1,(ax 8 (by decide) (ready.room.read 8 (by decide)).1).trans rbx,
      restore.trans ret,ready.ret.2⟩
  obtain ⟨final,path,abi,val,mem⟩ := finish saved (fun _ => read ready.byte)
  have byte : ReadReply.lastByte inner = slot a.caller 9 := by
    unfold ReadReply.lastByte slot; rw [child.dest,child.count]; bv_omega
  have value := res.value
  rw [byte] at value
  have enter : Thread.enter image "__uflow" 3 o.values o.store [] = some (block 3 Fn.__uflow.b3 o.values o.store) := by
    rw [Thread.enter_of_func lookup___uflow]; rfl
  have df := (Direction.within (by decide) enter path).trans (res.direction.trans direction)
  exact ⟨final,path,abi,val.trans value,df,v,m,inner,o,after,child,post,mem⟩

/-- Under every VM decision, a live __uflow on release stdin dispatches one
scalar read and returns either the unsigned head byte or C EOF. -/
theorem budget : ∀ limit, CallsBudgetAt image "__uflow" liveSpec limit 115 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  have rep : FileRep a.caller.mem (word a.caller.args 7) .stdin := h.ptr ▸ h.file
  have room : Room a.caller (word a.caller.args 7) := h.ptr ▸ h.room
  have flags : memLoad a.caller.mem (word a.caller.args 7) 32 &&& ~~~48 = 9 := by simpa [field,FileKind.baseFlags] using rep.flags
  obtain ⟨base,w,k,ent₀,path,after⟩ := toTest a.caller h.ret room (rep.noPendingWrite (by decide) (by decide))
    (Toread.permitsRead _ flags) []
  have live := after.result
  rw [Toread.eofBit,h.ptr,ite_eq_left h.live] at live
  obtain ⟨inner,inside₀,child,entered₀,route⟩ := dispatch after room live (after.target h.room h.ptr h.file) []
  obtain ⟨t,u,ent,entered,full,direction⟩ := Direction.nestedPrefix (by decide) ent₀ entered₀ (path.trans route) s
  change Thread.enterFn image "__stdio_read" inner.args inner.mem (frames s) = some u at entered
  obtain ⟨pre,_⟩ := h.child _ _ after _ child
  have size : a.input.callback.size (a.input.context inner) ≤ 0 := by cases a.input <;> exact Nat.le_refl 0
  obtain ⟨t',inside,body⟩ := a.input.budget (a.input.context inner) inner.args inner.mem size pre (frames s)
  rw [entered] at inside; cases inside
  obtain ⟨tag,_,_,_,cur,tasks⟩ := childFrame h after child
  obtain ⟨n,bound,steps⟩ := full
  refine ⟨t,ent,?_⟩
  intro K L tid current alone α obs acc
  have nested := (show CallsTaskEntry a.caller.mem tid from ⟨current,alone⟩).of_tasks cur tasks
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image liveSpec a s tid obs acc) (70+(7+1)) acc u := by
    apply Calls.resumeOrStop (body K L tid nested.current nested.alone α obs acc) (store ▸ nested)
    · intro out rs post _
      have result := a.input.result pre post
      have guard := result.abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) tag)
      refine ⟨_,hardwareReturn out s guard,?_⟩
      obtain ⟨final,done_,donePost⟩ := complete h after child direction post
      apply CallReturn.segment done_ rfl s result.unarmed (fun loc => loc "__uflow" _ 3 _ lookup___uflow rfl)
      intro x hx
      exact CallsEnd.of_returnThread hx donePost rfl
    · intro u rs stopped impossible; cases op : a.input <;> rw [op] at impossible <;> exact impossible.elim
    · intro u rs fault impossible; cases op : a.input <;> rw [op] at impossible <;> exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail).mono (by omega)

theorem contract : SatisfiesCalls image "__uflow" liveSpec := fun limit => ⟨115,budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.Uflow
