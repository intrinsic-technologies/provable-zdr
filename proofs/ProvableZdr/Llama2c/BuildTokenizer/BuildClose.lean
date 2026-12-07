import ProvableZdr.Llama2c.BuildTokenizer.BuildEdges
import ProvableZdr.Llama2c.BuildTokenizer.CloseDirection
import ProvableZdr.Llama2c.BuildTokenizer.BuildShutdown
import ProvableZdr.Llama2c.Calls.FcloseSite
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio Llama2c.Calls Mallocng

structure CloseEnv where
  streams : Session
  env : HeapEnv
  heap : HeapState
  tp : Ptr
  keep : List Range
  phase : InputPhase
  below : Nat
  above : Nat

def CloseEnv.context (e : CloseEnv) (c : Call) : Fclose.InvariantContext :=
  let a : Fclose.Context := ⟨c,.tokenizer,e.streams.tok,e.env,e.heap,e.tp,e.keep,0,0,Fclose.fp c⟩
  ⟨a,e.streams,[Fclose.victim a],[],.only rfl rfl rfl,e.phase⟩

abbrev closeCtx (v w : Regs) (m : KernelData) : Call := ⟨w,pushed v m 0x4044db⟩

structure CloseArgs (v w : Regs) : Prop where
  file : word w 7=word v 12
  stack : word w 4=slot v
  kept : RegistersKeptBut [4,7] v w

structure CloseRoom (e : CloseEnv) (c : Call) : Prop where
  geometry : FcloseCaller (e.context c).toContext e.below e.above
  stdio : StdioInv e.streams (FileHeap.owns e.heap) [⟨Fclose.fp c,.tokenizer⟩] e.phase c.mem

theorem closeSite {e c tid} (r : CloseRoom e c) (cur : c.mem.current=some tid) :
    (Fclose.invariantSpec tid).pre (e.context c) c.args c.mem :=
  fcloseSite r.geometry rfl ⟨rfl,rfl⟩ cur r.stdio

/-- The allocator proof's public release proves the close contract without a malloc premise. -/
theorem fcloseContract (tid : Tid) : SatisfiesCalls Img.image "fclose" (Llama2c.ReadCheckpoint.relax (Fclose.invariantSpec tid)) := by
  apply Llama2c.ReadCheckpoint.relax_satisfies
  intro limit
  obtain ⟨n,run⟩ := public_free_satisfies (FileHeap.rule tid) limit
  exact ⟨n+135,Fclose.invariantBudget run⟩

/-- The singleton FILE is closed and the builder returns across its own caller
    frame. The post retains fclose's entire history and the empty FILE list. -/
theorem closeGameWith {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (outer : Call) (e : CloseEnv)
    (v : Regs) (m : KernelData) (s : Frames) (limit budget : Nat)
    {post : Fclose.InvariantContext → Fclose.Out → Log → Prop}
    (run : CallsBudgetAt (mayFault:=true) Img.image "fclose" { Llama2c.ReadCheckpoint.relax (Fclose.invariantSpec tid) with post := post } limit budget)
    (original : ∀ a o rs, post a o rs → (Fclose.invariantSpec tid).post a o rs) (current : CallsTaskEntry m tid)
    (wr : Writable Img.image.code m (slot v) 8)
    (site : ∀ w, CloseArgs v w → let c := closeCtx v w m
      CloseRoom e c ∧ (Fclose.invariantSpec tid).size (e.context c)≤limit)
    (after : ∀ w, CloseArgs v w → ∀ o rs, post (e.context (closeCtx v w m)) o rs →
      EpilogueRoom outer o.values o.store ∧ NoArmedTimer o.store) :
    CallsSegment L tid obs (fun acc u => ∃ w mid o rs, CloseArgs v w ∧
      post (e.context (closeCtx v w m)) mid rs ∧
      acc=base++callsObserved obs rs ∧ ReturnThread Img.image s o u ∧ outer.Returns o ∧ o.store=mid.store ∧
      o.values[22]=mid.values[22])
      (2+(budget+(8+1))) base (block 20 b20 v m s) := by
  obtain ⟨w,call,file,sp,kept⟩ := closeCall v m s wr
  have args : CloseArgs v w := ⟨file,sp,kept⟩
  let c := closeCtx v w m
  obtain ⟨room,sz⟩ := site w args
  have enteredTask : CallsTaskEntry c.mem tid := taskPush current 0x4044db
  obtain ⟨u,entered,game⟩ := run (e.context c) w c.mem sz
    (closeSite room enteredTask.current) (frames 21 0x4044db s)
  rw [entered] at call
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup call
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tag : c.ret=0x4044db := by
    change memLoad c.mem (word w 4) 64=_
    rw [sp]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr
  apply CallsInvariant.steps (fun loc => loc "build_tokenizer" _ 20 _ lookup rfl) path
  apply Calls.resumeOrStop (game K L tid enteredTask.current enteredTask.alone α obs base) (store ▸ enteredTask)
  · intro o rs post task
    have guard := (original _ _ _ post).1.1.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩:Value)) tag)
    have next : Thread.ret Img.image (frames 21 0x4044db s) o=.next (block 21 b21 o.values o.store s) := by
      unfold frames; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]; rfl
    obtain ⟨live,quiet⟩ := after w args o rs post
    obtain ⟨out,last,abi,mem,df⟩ := epilogue outer o.values o.store live
    have ex := ExecWithin.doneAt (F:=ir Img.place_build_tokenizer) lookup last (by decide : (counts 21).length≤8)
    exact ⟨_,next,Musl.Stdio.CallReturn.segment ex rfl s quiet (fun loc => loc "build_tokenizer" _ 21 _ lookup rfl)
      (fun u end_ => ⟨w,o,out,rs,args,post,rfl,end_,abi,mem,df⟩)⟩
  · intro _ _ _ no; exact no.elim
  · intro _ _ _ no; exact no.elim

theorem closeGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (outer : Call) (e : CloseEnv)
    (v : Regs) (m : KernelData) (s : Frames) (limit budget : Nat)
    (run : CallsBudgetAt Img.image "fclose" (Llama2c.ReadCheckpoint.relax (Fclose.invariantSpec tid)) limit budget) (current : CallsTaskEntry m tid)
    (wr : Writable Img.image.code m (slot v) 8)
    (site : ∀ w, CloseArgs v w → let c := closeCtx v w m
      CloseRoom e c ∧ (Fclose.invariantSpec tid).size (e.context c)≤limit)
    (after : ∀ w, CloseArgs v w → ∀ o rs, (Fclose.invariantSpec tid).post (e.context (closeCtx v w m)) o rs →
      EpilogueRoom outer o.values o.store ∧ NoArmedTimer o.store) :
    CallsSegment L tid obs (fun acc u => ∃ w mid o rs, CloseArgs v w ∧
      (Fclose.invariantSpec tid).post (e.context (closeCtx v w m)) mid rs ∧
      acc=base++callsObserved obs rs ∧ ReturnThread Img.image s o u ∧ outer.Returns o ∧ o.store=mid.store ∧
      o.values[22]=mid.values[22])
      (2+(budget+(8+1))) base (block 20 b20 v m s) :=
  closeGameWith obs base outer e v m s limit budget run (fun _ _ _ post => post) current wr site after

end ProvableZdr.Llama2c.BuildTokenizer.Build
