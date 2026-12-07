import ProvableZdr.Llama2c.Musl.Stdio.FclosePublic
import ProvableZdr.Llama2c.Musl.Stdio.CloseTimerCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Closed (a : Context) (tid : Tid) (mid : Out) (rs : Events) : Prop where
  calls : ∃ f cb, Child a.caller f (pushed a.caller) flushPC ∧ Child a.caller cb (Fflush.emptyStore f) closePC ∧
    word cb.args 5=0 ∧ Close.timerSpec.post (a.cb cb) mid rs
  record : ∃ e, rs=[e] ∧ CallRecord.Completed tid 3 ((BitVec.ofNat 32 a.kind.fd).signExtend 64) 0 e

structure Ready (a : Context) : Prop where
  start : StartRoom a.caller
  regular : a.kind=.checkpoint ∨ a.kind=.tokenizer
  owned : FileHeap.owns a.H a.caller.mem (fp a.caller) allocationBytes
  close : ∀ f cb, Child a.caller f (pushed a.caller) flushPC → Child a.caller cb (Fflush.emptyStore f) closePC →
    Close.TimerReady (a.cb cb)
  release : ∀ tid mid rs, Closed a tid mid rs → FileRep mid.store (fp a.caller) a.kind ∧
    ReleaseRoom a.caller mid.store a.previous a.next a.head
  heap : ∀ tid mid rs, Closed a tid mid rs → ∀ inner w, HookArgs .file a.caller (a.beforeFree mid) w inner →
    Live a.caller w → word w 5=0 → inner.args[22]=a.caller.args[22] →
    Mallocng.HeapPre (a.heap inner) inner.args inner.mem Mallocng.freeScratch none ∧ FreeRoom a.caller (a.heap inner) ∧
      KeepList a.caller mid.store a.previous a.next a.head (a.heap inner)

def Outcome (a : Context) (tid : Tid) (o : Out) (rs : Events) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧ (o.values[22].get 1=0 ∧ o.values[3].width=64) ∧
  ∃ mid records heapCalls w inner result H',
    rs=records++heapCalls ∧ Closed a tid mid records ∧ HookArgs .file a.caller (a.beforeFree mid) w inner ∧
    Mallocng.HeapPost (a.heap inner) result H' Mallocng.freeScratch none ∧ TimersExpired result.store o.store ∧ Repaired a.caller o.store a.previous a.next a.head ∧ Mallocng.BytesKept inner.mem o.store H'.allocs ∧
    (∀ p n, FileHeap.owns H' o.store p n ↔ FileHeap.owns a.H inner.mem p n ∧ p≠fp a.caller) ∧
    ∀ event∈heapCalls, FileHeap.rule tid event

/-- The direction flag is clear in the registers returned to the caller of fclose. -/
theorem Outcome.df {a tid o rs} (out : Outcome a tid o rs) : o.values[22].get 1=0 :=
  out.2.2.1.1

def spec (tid : Tid) : CallsSpec where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ a.caller.mem.current=some tid ∧ Ready a
  post := fun a o rs => Outcome a tid o rs


theorem Outcome.noFiles {a tid o rs} (out : Outcome a tid o rs)
    (head : a.head = fp a.caller) (next : a.next = 0) :
    memLoad o.store ListAdd.head 64 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fixed, _⟩ := out.2.2.2
  rw [fixed.head, head, ite_eq_left rfl, next]

private theorem callback {a o rs tid} (h : Close.TimerReady a)
    (post : Close.timerSpec.post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    a.caller.Returns o ∧ word o.values 0=0 ∧ o.values[22]=a.caller.args[22] ∧
    CallsTaskEntry o.store tid ∧ ∃ e, rs=[e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, _, _, _, result, back, _, _, _, _, _, store, record, df⟩ := nominalPost
  have initial := taskStore t (Close.spillFrame a.caller)
  have startTask := initial.of_tasks before.memory.2.2.1 before.memory.2.2.2
  have same := Option.some.inj (cur.symm.trans (phase.current.trans startTask.current)); subst id
  obtain ⟨_,saved⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (expiredNoKvm before (by rw [saved]; exact ⟨h.kvm.files,h.kvm.vms⟩))
  obtain ⟨current,tasks,_,_⟩ := result.kept nk
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),
    ((startTask.alone.phaseChanged phase).of_tasks tasks).phaseChanged back⟩
  have nominalTask : CallsTaskEntry nominal.store tid := by
    rw [store]; exact taskStore dst (KeptBytes.store _ _ _)
  refine ⟨?_,?_,?_,nominalTask.of_tasks after_.memory.2.2.1 after_.memory.2.2.2,_,log,record⟩
  all_goals rw [eq]; assumption

theorem releaseBudget {K : Knows} {L : Lifting image K} {tid limit n} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (s : List (Frame KernelData)) {a : Context} {mid rs}
    (free : CallsBudgetAt image "free" (Mallocng.freeSpec (FileHeap.rule tid)) limit n)
    (ok : 0≤limit) (h : Ready a) (closed : Closed a tid mid rs) (live : Live a.caller mid.values)
    (status : word mid.values 5=0) (ax : word mid.values 0=0) (dfMid : mid.values[22]=a.caller.args[22]) (tasks : CallsTaskEntry mid.store tid) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (n+64)
      (base++callsObserved obs rs) (block 3 Fn.fclose.b3 mid.values mid.store s) := by
  obtain ⟨rep,room⟩ := h.release tid mid rs closed
  obtain ⟨inner,w,t,enter,path,args,r,bp,flag⟩ := releasePathDF live rep h.regular ax room s
  rw [status] at bp
  obtain ⟨pre,footer,keep⟩ := h.heap tid mid rs closed inner w args r bp (flag.trans dfMid)
  have arg : word inner.args 7=fp a.caller := args.arg _ rfl
  have owned : FileHeap.owns a.H inner.mem (word inner.args 7) allocationBytes := by rw [arg]; exact h.owned
  have task := freeTask tasks args
  obtain ⟨g,ent,run⟩ := free (a.heap inner) inner.args inner.mem ok (FileHeap.free_pre pre task.current (.inr owned)) (frame 22 Hook.file.pc::s)
  have same := Option.some.inj (enter.symm.trans ent); subst g
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (n+7)
      (base++callsObserved obs rs) t := by
    apply (run K L tid task.current task.alone α obs (base++callsObserved obs rs)).thenNext (b:=7)
    intro events state boundary
    rcases boundary.returnOrStop with ⟨out,heapEvents,returned,post,rfl⟩|⟨_,_,stop,_⟩
    · obtain ⟨o,H',finish_,abi,result,store,width,heap,kept,removed_,allowed⟩ := afterFree footer pre.inv args r post
      have fixed := repairedAfterFree keep room.links args heap (store ▸ kept) (store ▸ removed_)
      have pc := args.guard room.free
      have resume : Thread.ret image (frame 22 Hook.file.pc::s) out=.next (block 22 Fn.fclose.b22 out.values out.store s) := by
        have tag : out.tag=some ⟨64,Hook.file.pc⟩ := heap.returns.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)
        rw [Thread.ret_call_of_accepts (guard:=some ⟨64,Hook.file.pc⟩) (by rw [tag]; decide),Thread.enter_of_func lookup]; rfl
      apply CallsStep.step (returned.step.trans resume)
      apply CallReturn.segmentReturning finish_ rfl s (fun loc => loc "fclose" _ 22 _ lookup rfl)
      intro z actual elapsed ending
      apply CallsEnd.of_returnThread (rs:=rs++heapEvents) ending
      · have start : Thread.enter image "fclose" 22 out.values out.store [] =
            some (block 22 Fn.fclose.b22 out.values out.store) := by
          rw [Thread.enter_of_func lookup]; rfl
        refine ⟨abi,by rw [result,bp]; rfl,⟨?_,width⟩,mid,rs,heapEvents,w,inner,out,H',rfl,closed,args,heap,
          store ▸ elapsed,?_,?_,removed_,allowed⟩
        · rw [Direction.within (by decide) start finish_]
          exact heap.df
        · have load := Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1
          rw [←store] at fixed
          exact ⟨(load _ _).trans fixed.head,fun hp => (load _ _).trans (fixed.previous hp),
            fun hn => (load _ _).trans (fixed.next hn)⟩
        · intro range member i hi
          rw [←kept range member i hi]
          unfold memByte
          simp only [PhysicalMemory.read, Machine.Platform.readByte, elapsed.memory.1, elapsed.memory.2.1]
      · simp [callsObserved,List.flatMap_append,List.append_assoc]
    · exact False.elim stop
  obtain ⟨j,cap,steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ lookup rfl) steps tail_).mono (by omega)

theorem budget {tid limit n} (free : CallsBudgetAt image "free" (Mallocng.freeSpec (FileHeap.rule tid)) limit n) :
    CallsBudgetAt image "fclose" (spec tid) limit (n+135) := by
  intro a v m bound pre s
  obtain ⟨⟨rfl,rfl⟩,current,h⟩ := pre
  obtain ⟨t,f,cb,u,ent,enter,path,flush,close,bp,dfCb⟩ := startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.timerSpec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl,rfl⟩,ready⟩
  obtain ⟨g,callee,run⟩ := Close.timerBudget limit (a.cb cb) cb.args cb.mem bound activation (frame 3 closePC::s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t,ent,?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur,alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (29+(n+65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b:=n+65)
    intro events state end_
    rcases end_ with ((⟨F,mid,rs,hf,last,stack,out_,post,rfl⟩ | ⟨_,_,stop,_⟩) | ⟨_,_,fault,_⟩)
    · have returned : ReturnThread image (frame 3 closePC::s) mid state := ⟨F,hf,last,stack,out_⟩
      have wr := (h.start.callback f flush).2.2
      obtain ⟨ret,zero,df,tasksAfter,record⟩ := callback ready post tasks
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have after_ := releaseBudget (L:=L) obs base s free bound h (show Closed a tid mid rs from ⟨⟨f,cb,flush,close,bp,post⟩,record⟩)
        reg status zero (df.trans dfCb) tasksAfter
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j,cap,steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

theorem contract {tid} (heap : Mallocng.HeapContracts image (FileHeap.rule tid)) :
    SatisfiesCalls image "fclose" (spec tid) := by
  intro limit; obtain ⟨n,run⟩ := FileHeap.freePublic heap limit; exact ⟨n+135,budget run⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose.Timer
