import ProvableZdr.Llama2c.Main.Exit.FatalFileTable
import ProvableZdr.Llama2c.Main.Exit.InputPrefix
import ProvableZdr.Llama2c.Main.Exit.Handoff
import ProvableZdr.Llama2c.Basic.ReachableTimers

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Spec Composition Composition.CallLegs Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

/-- The event clause of PrefixConfined for a finite diagnostic suffix, relative to the
    original launch. Safety is retained if the decisions stop inside cleanup. -/
theorem ExitPath.terminalPrefix {l s n} (path : ExitPath l s n) (ds : List Decision) :
    let tr := Ladder.trace P s ds
    Llama2c.Safe l.initial tr.state l.tid l.ports ∧
      (tr.events=[] ∨ Llama2c.ExitPrefixAmong l.initial l.tid tr.events) := by
  obtain ⟨seg,k,bound,live⟩ := path.game
  clear path bound n
  induction ds generalizing s k with
  | nil =>
    obtain done_ | ⟨safe,_,_⟩ := seg.unfold live
    · exact done_.elim
    · exact ⟨safe,.inl rfl⟩
  | cons d ds ih =>
    obtain done_ | ⟨safe,_,decisions⟩ := seg.unfold live
    · exact done_.elim
    cases go : Engine.step P s d with
    | reject | gap | brokenInvariant => exact ⟨by simpa [Ladder.trace,go] using safe,.inl (by simp [Ladder.trace,go])⟩
    | next t es =>
      have turn := decisions d (noOutsidePipeActions_of_ne fun _ hid => by
        subst hid; exact engine_externalPipeEnd_ne_next go)
      cases closed : (Ladder.exitStatus? es).isSome with
      | true =>
        simp only [Composition.Step,go,closed,ite_true] at turn
        obtain ⟨_,_,exit_,final,_⟩ := turn
        simp only [Ladder.trace,go,closed,ite_true]
        exact ⟨final,.inr (.inr exit_)⟩
      | false =>
        simp only [Composition.Step,go,closed,Bool.false_eq_true,ite_false] at turn
        obtain ⟨_,_,emitted,j,next,_⟩ := turn
        obtain ⟨final,events⟩ := ih (s:=t) (k:=j) next
        simp only [Ladder.trace,go,closed,Bool.false_eq_true,ite_false]
        refine ⟨final,?_⟩
        rcases emitted with rfl|⟨t,found,traps⟩
        · simpa using events
        · apply Or.inr
          rcases events with empty|⟨u,hit,rest⟩|⟨u,st,rest,hit,ok,every,eq⟩
          · rw [empty,List.append_nil]; exact .inl ⟨t,found,traps⟩
          · exact .inl ⟨t,found,fun e h => (List.mem_append.mp h).elim (traps e) (rest e)⟩
          · exact .inr ⟨u,st,es++rest,hit,ok,fun e h => (List.mem_append.mp h).elim (traps e) (every e),
              by rw [eq,List.append_assoc]⟩

/-- The status is passed in RDI by each linked diagnostic caller. -/
theorem statusOfRdi {c : ExitCall} (codeAt : word c.args 7=0 ∨ word c.args 7=1) :
    c.code=0 ∨ c.code=1 := by
  have low : c.code = (word c.args 7).setWidth 32 :=
    (BitVec.setWidth_setWidth_of_le c.args[7].bits (by decide : 32 ≤ 64)).symm
  rcases codeAt with z|o
  · exact .inl (by rw [low,z]; rfl)
  · exact .inr (by rw [low,o]; rfl)

/-- The source caller's actual return stack is retained throughout libc's
    exit path. An empty list and one drained checkpoint or tokenizer FILE
    use the same three static close_file visits. -/
theorem statusExit (status : BitVec 64) {l : Launch} {x : State image} {c : ExitCall} {files frames u}
    (entered : Thread.enterFn image "exit" c.args c.mem frames = some u)
    (rdi : word c.args 7=status) (allowed : status=0 ∨ status=1)
    (entry : Exit.Entry c) (geo : Geometry files c) (slots : Slots c)
    (stack : StackApart c.mem files [(c.rsp-1024,1024)]) (table : ExitFileTable files c.mem)
    (reads : ExitReads c.mem) (tidWord : memLoad c.mem 0x4180a8 32=BitVec.ofNat 32 l.tid.val)
    (space : ∃ sp, c.mem.currentSpace?=some sp)
    (_timers : ReachableTimersQuiet x.machine l.tid)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (travel : TravelReady l x.machine) :
    ExitPath l x.machine (163+armedCount x.machine.external) := by
  have outcome : c.code=0 ∨ c.code=1 := statusOfRdi (by rw [rdi]; exact allowed)
  have start : Thread.enterFn image "exit" c.args c.mem frames =
      some (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames) := by rw [Thread.enterFn_of_func Llama2c.Exit.func_exit]; rfl
  cases Option.some.inj (entered.symm.trans start)
  have cur : c.mem.current=some l.tid := by
    obtain ⟨task,hit,phase⟩ := run.user
    have same := ((ag.tasks l.tid _ run.position).user hit phase).2.2.2.2.2
    change c.mem = x.machine.external at same
    rw [same]; exact run.current
  have words : EntryWords c.mem := by
    intro tid selected
    cases Option.some.inj (cur.symm.trans selected)
    exact ⟨reads,tidWord,space⟩
  obtain ⟨_,⟨w,m,rfl,hook⟩,front⟩ := (beforeFini words entry slots).endpoint
  let done_ := fun u => ∃ z k, u = exitAt 9 (Fn.exit.b9 place_exit) z k [] ∧ HookRegisters c z k
  obtain ⟨n,limit,walk⟩ := FiniRegion.walk (endAt:=done_) (k:=0) geo slots hook [] (fun z k h => .stop ⟨z,k,rfl,h⟩)
  obtain ⟨_,⟨z,k,rfl,held⟩,mid⟩ := walk.endpoint
  obtain ⟨parent,t,en,call,pre,ret,wr,saved⟩ := table.call geo slots stack held
  have short : files=[] ∨ ∃ f, files=[f] := table.list.imp_right fun ⟨f,mem,_⟩ => ⟨f,mem⟩
  obtain ⟨t',out,en',last,codeAt,slot⟩ := pre.walk short ret wr
  cases Option.some.inj (en.symm.trans en')
  have bx : out.values[3].get 32=c.code := by rw [codeAt,saved]; simp
  have all := (((front.trans mid).trans call).trans last).append frames
  change Span _ (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames)
    (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store frames) at all
  let endAt := fun (v : Thread KernelData) =>
    v=exitAt 10 (Fn.exit.b10 place_exit) out.values v.cursor.store frames ∧
    v.cursor.store.currentSpace? = out.store.currentSpace?
  obtain ⟨j,le,path⟩ := all.withTail (ShutdownWalk.stop (endAt:=endAt) ⟨rfl,rfl⟩)
  refine path.toCut (suffix:=10) ?_ ?_ ag run travel _ ?_
  · rintro v f st dl tm ⟨eq,space'⟩
    exact ⟨congrArg (fun t : Thread KernelData => t.withStore (expiredKernel v.cursor.store f st dl tm)) eq,space'⟩
  · rintro y v agrees running h ⟨eq,sp⟩
    exact finishAfterCleanupOfStatus outcome agrees (eq ▸ running) h bx
      (Musl.Stdio.Exit.writableOfSpace (congrArg (·.getD {}) sp) slot)
  · change 0+j+10+armedCount x.machine.external ≤ _
    omega

/-- Entry point for a physical diagnostic caller. The stack window, TLS word
    and separation of the live heap FILE discharge the allocator-independent
    geometry of exit and its destructors. -/
theorem statusFromCall (status : BitVec 64) {l : Launch} {x : State image} {caller : Call} {files frames u above}
    (entered : Thread.enterFn image "exit" caller.args caller.mem frames = some u)
    (rdi : word caller.args 7=status) (allowed : status=0 ∨ status=1)
    (table : ExitFileTable files caller.mem)
    (window : Llama2c.Calls.Window caller.mem caller.rsp 2208 above) (bottom : 0x419000≤caller.rsp.toNat-2208)
    (fs : word caller.args 53=0x418078)
    (tls : Readable caller.mem 0x418078 8 ∧ memLoad caller.mem 0x418078 64=0x418078)
    (separate : ∀ f∈files, ∀ z∈[(0x417328,4),(Crt.Dtor.completed,1),exitStack caller],
      NumDisjoint z (f.ptr,Musl.Stdio.fileBytes))
    (reads : ExitReads caller.mem) (tidWord : memLoad caller.mem 0x4180a8 32=BitVec.ofNat 32 l.tid.val)
    (space : ∃ sp, caller.mem.currentSpace?=some sp) (timers : ReachableTimersQuiet x.machine l.tid)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (travel : TravelReady l x.machine) :
    ExitPath l x.machine (163+armedCount x.machine.external) := by
  have atEntry : u=exitAt 0 (Fn.exit.b0 place_exit) caller.args caller.mem frames := by
    apply Option.some.inj
    rw [←entered,Thread.enterFn_of_func Llama2c.Exit.func_exit]; rfl
  obtain ⟨task,hit,phase⟩ := run.user
  have physical := ((ag.tasks l.tid _ run.position).user hit phase).2.2.2.2.2
  rw [atEntry] at physical
  change caller.mem = x.machine.external at physical
  have cells := cellsOfWords (l:=l) reads tidWord (physical ▸ run.current) window.injective table.headWritable
    (physical ▸ travel.exit)
  obtain ⟨⟨c,args,mem,entry,geometry⟩,apart⟩ := Llama2c.ReadCheckpoint.physicalExitFootprint window bottom fs tls cells separate (by
    intro f h; obtain ⟨_,obj⟩ := table.objects f.ptr (.inr (.inr (.inr ⟨f,h,rfl⟩))); exact obj.readable.1)
  have sp : c.rsp=caller.rsp := congrArg (fun v : Regs => word v 4) args
  have slots : Slots c := ⟨by rw [mem,sp]; exact window.readAt (k:=1024) (n:=1024) (by decide) (Nat.le_add_right ..),
    by rw [mem,sp]; exact window.writeAt (k:=1024) (by decide) (by decide),geometry.stackSlots⟩
  exact statusExit status (c:=c) (files:=files) (by simpa only [args,mem] using entered) (args ▸ rdi) allowed
    entry geometry slots (by rw [mem,sp]; exact apart) (mem ▸ table) (mem ▸ reads) (mem ▸ tidWord) (mem ▸ space)
    timers ag run travel

end ProvableZdr.Llama2c.Main.Exit
