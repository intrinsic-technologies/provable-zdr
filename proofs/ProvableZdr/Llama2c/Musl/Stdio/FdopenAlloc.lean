import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Musl.Stdio.FdopenInstalled
import ProvableZdr.Llama2c.Musl.Stdio.HeapTail
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Context where
  caller : Call
  E : Mallocng.HeapEnv
  H : Mallocng.HeapState
  tp : Ptr
  keep : List Range
  kind : FileKind
  inode : FileId
  old : Ptr

abbrev Context.heap (a : Context) (v : Regs) : Mallocng.HeapCall :=
  ⟨⟨v,OpenEntry.callMem a.caller true⟩,a.E,a.H,a.tp,a.keep⟩

/-- The public malloc row for this task's permitted replies. -/
abbrev allocator (tid : Tid) : CallsSpec := Mallocng.mallocSpec (FileHeap.rule tid)

structure Ready (a : Context) : Prop where
  entry : OpenEntry.Entry a.caller
  returns : a.caller.Returnable
  codeEq : a.E.code=code
  quiet : NoArmedTimer a.caller.mem
  clear : a.caller.args[22].get 1=0
  regular : a.kind=.checkpoint ∨ a.kind=.tokenizer
  number : fd a.caller=BitVec.ofNat 32 a.kind.fd
  opened : DescriptorIs a.caller.mem a.kind.fd (.file a.inode)
  heap : ∀ v, OpenEntry.Live a.caller true v → v[22]=a.caller.args[22] → Mallocng.HeapPre (a.heap v) v (a.heap v).call.mem
  start : Mallocng.HeapInv a.E (OpenEntry.callMem a.caller true) a.H
  foreign : ∀ i : Slot, i.val≤3 → FileHeap.Foreign a.E (slot a.caller i) 8
  kept : ∀ i : Slot, i.val≤3 → (slot a.caller i,8)∈a.keep
  room : ∀ v, OpenEntry.Live a.caller true v → ∀ o H', Mallocng.HeapPost (a.heap v) o H' →
    ∀ p, word o.values 0=p → FileHeap.Storage o.store p → FileHeap.owns H' o.store p allocationBytes →
    H'.allocs=(p,allocationBytes)::a.H.allocs → Footer a.caller o.store →
    SuccessRoom a.caller p a.old ⟨o.values,o.store⟩

structure TimerReady (a : Context) : Prop where
  entry : OpenEntry.Entry a.caller
  returns : a.caller.Returnable
  codeEq : a.E.code=code
  clear : a.caller.args[22].get 1=0
  regular : a.kind=.checkpoint ∨ a.kind=.tokenizer
  number : fd a.caller=BitVec.ofNat 32 a.kind.fd
  opened : DescriptorIs a.caller.mem a.kind.fd (.file a.inode)
  heap : ∀ v, OpenEntry.Live a.caller true v → v[22]=a.caller.args[22] → Mallocng.HeapPre (a.heap v) v (a.heap v).call.mem
  start : Mallocng.HeapInv a.E (OpenEntry.callMem a.caller true) a.H
  foreign : ∀ i : Slot, i.val≤3 → FileHeap.Foreign a.E (slot a.caller i) 8
  kept : ∀ i : Slot, i.val≤3 → (slot a.caller i,8)∈a.keep
  room : ∀ v, OpenEntry.Live a.caller true v → ∀ o H', Mallocng.HeapPost (a.heap v) o H' →
    ∀ p, word o.values 0=p → FileHeap.Storage o.store p → FileHeap.owns H' o.store p allocationBytes →
    H'.allocs=(p,allocationBytes)::a.H.allocs → Footer a.caller o.store →
    SuccessRoom a.caller p a.old ⟨o.values,o.store⟩

theorem Ready.timer {a} (h : Ready a) : TimerReady a :=
  ⟨h.entry, h.returns, h.codeEq, h.clear, h.regular, h.number, h.opened, h.heap,
    h.start, h.foreign, h.kept, h.room⟩

theorem quietAfterHeap {a : Mallocng.HeapCall} {o H' depth request} (post : Mallocng.HeapPost a o H' depth request) (nt : NoArmedTimer a.call.mem) :
    NoArmedTimer o.store := by
  obtain ⟨t,task,phase,k,_,_,h,eq,_⟩ := post.frame.kernel
  -- `setTask` changes only the task table; `NoArmedTimer` reads only the open-file table.
  have same := CallReturn.expiry_eq (k := a.call.mem.setTask t { task with phase }) nt h
  change NoArmedTimer ({o.store with spaces:=k.spaces,backing:=k.backing} : KernelData)
  rw [eq,same]; exact nt

theorem Inserted.frame {c p old m k} (post : Inserted c p old m k) : ∃ xs, KeptBytes m k xs := by
  obtain ⟨child,_,_,mem,rfl⟩ := post
  have fr := ListAdd.frame child old (ListAdd.finishSpills child old) child.mem
  have push : KeptBytes m child.mem [(childSlot c,8)] := by rw [mem]; exact KeptBytes.store m (childSlot c) insertPC
  exact ⟨_,push.trans fr⟩

abbrev Out := CFG.Output Value KernelData Reg.count

/-- FILE initialization after a particular allocator output and heap witness. -/
def InitializedAt (a : Context) (mid o : Out) (H' : Mallocng.HeapState) : Prop :=
  word mid.values 0=word o.values 0 ∧ o.values[22].get 1=0 ∧
      let p := word o.values 0
      (p=0 ∧ H'.allocs=a.H.allocs ∧ o.store=mid.store) ∨
        (FileHeap.owns H' o.store p allocationBytes ∧ H'.allocs=(p,allocationBytes)::a.H.allocs ∧
         Opened o.store p a.old a.kind ∧ ∃ k xs, KeptBytes mid.store k xs ∧
           (∀ x∈xs, Allowed ⟨mid.values,mid.store⟩ p x) ∧ Inserted a.caller p a.old k o.store)

def Outcome (a : Context) (o : Out) (tid : Tid) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ Mallocng.HeapTrace (OpenEntry.callMem a.caller true).current (FileHeap.rule tid) rs ∧ DescriptorIs o.store a.kind.fd (.file a.inode) ∧
    ∃ v mid H', OpenEntry.Live a.caller true v ∧ Mallocng.HeapPost (a.heap v) mid H' ∧
      Mallocng.BytesKept (a.heap v).call.mem mid.store a.H.allocs ∧
      InitializedAt a mid o H'

theorem Outcome.df {a o tid rs} (h : Outcome a o tid rs) : o.values[22].get 1=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,clear,_⟩ := h
  exact clear

def spec (tid : Tid) : CallsSpec where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ Ready a ∧ a.caller.mem.current = some tid
  post := fun a o rs => Outcome a o tid rs

theorem initializeAt {a v mid H'} (h : TimerReady a) (r : OpenEntry.Live a.caller true v)
    (heap : Mallocng.HeapPost (a.heap v) mid H')
    (desc : DescriptorIs mid.store a.kind.fd (.file a.inode))
    (ans : let p := word mid.values 0
      (p=0 ∧ H'.allocs=a.H.allocs) ∨ (FileHeap.Storage mid.store p ∧
        FileHeap.owns H' mid.store p allocationBytes ∧ H'.allocs=(p,allocationBytes)::a.H.allocs)) :
    ∃ o, ExecWithin image 263 (block 3 Fn.__fdopen.b3 mid.values mid.store) o ∧
      a.caller.Returns o ∧ DescriptorIs o.store a.kind.fd (.file a.inode) ∧ InitializedAt a mid o H' := by
  have live := resumed r heap
  have ft := footerAfterMalloc h.entry (a:=a.heap v) rfl h.start heap h.foreign h.kept
  have flag {o n} (path : ExecWithin image n (block 3 Fn.__fdopen.b3 mid.values mid.store []) o) :
      o.values[22].get 1=0 := by
    have entry : Thread.enter image "__fdopen" 3 mid.values mid.store [] =
        some (block 3 Fn.__fdopen.b3 mid.values mid.store []) := by rw [Thread.enter_of_func lookup]; rfl
    rw [Direction.within (by decide) entry path]
    exact heap.df
  rcases ans with ⟨null,unchanged⟩ | ⟨file,own,allocs⟩
  · obtain ⟨o,done_,abi,ax,store⟩ := failed ft h.returns live.toRemain null
    exact ⟨o,done_.mono (by decide),abi,store ▸ desc,null.trans ax.symm,flag done_,.inl ⟨ax,unchanged,store⟩⟩
  · have geometry := h.room v r mid H' heap _ rfl file own allocs ft
    obtain ⟨o,done_,abi,ax,u,k,fresh,g,insert,xs,fr,writes⟩ := success geometry live rfl heap.df h.returns h.regular h.number
    have opened := insert.opened g fresh
    obtain ⟨ys,fr'⟩ := insert.frame
    obtain ⟨b,equal⟩ := (fr.trans fr').eq
    have descriptor : DescriptorIs o.store a.kind.fd (.file a.inode) := by rw [equal]; exact desc
    refine ⟨o,done_,abi,descriptor,ax.symm,flag done_,.inr ?_⟩
    change FileHeap.owns H' o.store (word o.values 0) _ ∧ _; rw [ax]
    exact ⟨own,allocs,opened,k,xs,fr,writes,insert⟩

theorem afterMallocTimer {tid a v mid rs} (h : TimerReady a) (r : OpenEntry.Live a.caller true v)
    (post : (allocator tid).post (a.heap v) mid rs) :
    ∃ o, ExecWithin image 263 (block 3 Fn.__fdopen.b3 mid.values mid.store) o ∧ Outcome a o tid rs := by
  have init := save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem
  obtain ⟨b,mem⟩ := init.eq
  have old : DescriptorIs (a.heap v).call.mem a.kind.fd (.file a.inode) := by
    change DescriptorIs (save _ _ _) _ _; rw [mem]; exact h.opened
  obtain ⟨_,H',heap,desc,kept,ans⟩ := FileHeap.fdopenMalloc old h.codeEq r.di post
  obtain ⟨o,path,abi,descriptor,initialized⟩ := initializeAt h r heap desc ans
  exact ⟨o,path,abi,post.1,descriptor,v,mid,H',r,heap,kept,initialized⟩

theorem afterMalloc {tid a v mid rs} (h : Ready a) (r : OpenEntry.Live a.caller true v)
    (post : (allocator tid).post (a.heap v) mid rs) :
    NoArmedTimer mid.store ∧ ∃ o, ExecWithin image 263 (block 3 Fn.__fdopen.b3 mid.values mid.store) o ∧ Outcome a o tid rs := by
  have savedPost := post
  obtain ⟨_, _, heap, _⟩ := savedPost
  have nt : NoArmedTimer (a.heap v).call.mem := by
    obtain ⟨_, mem⟩ := (save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem).eq
    change NoArmedTimer (save _ _ _)
    rw [mem]
    exact h.quiet
  exact ⟨quietAfterHeap heap nt, afterMallocTimer h.timer r post⟩

/-- Native fdopen over an arbitrary allocator invocation, with expiry histories
    carried from the nominal FILE initialization to its physical return. -/
def timerSpec (tid : Tid) : CallsSpec where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ TimerReady a ∧ a.caller.mem.current = some tid
  post a o rs := ∃ nominal, Outcome a nominal tid rs ∧ TimersExpired nominal.store o.store ∧
    o = {nominal with store := o.store}

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
