import ProvableZdr.Llama2c.RunState.Machine.NativeShutdown

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Musl.Stdio Llama2c.Calls Llama2c.Main

private theorem afterFwrite {l s J c} {o : Out} {before answers writer core stack above} {K : Knows} {L : Lifting image K}
    (input : MessageInput l s J c) (process : MessageProcess l c.mem)
    (frame : MessageStore c o.store) (atWriter : MessageWriterAt c core writer)
    (post : MessageReturned L c writer l.tid l.ports.sink stack before answers o)
    (window : Window c.mem (c.rsp+8) 2216 above) (bottom : 0x419000≤(c.rsp+8).toNat-2216)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) :
    CallsSegment L l.tid obs (fun a t => a=acc ∧ ExitThread image l.tid (fun _ st => st=1) t) 165 acc
      (block 23 (Fn.malloc_run_state.b23 π) o.values o.store stack) := by
  have room : Window o.store (word o.values 4) 2216 above := post.abi.2.1 ▸ window.of_space frame.space
  have floor : 0x419000≤(word o.values 4).toNat-2216 := post.abi.2.1 ▸ bottom
  have fs : word o.values 53=0x418078 := (congrArg Prod.fst post.abi.2.2.2.2.2.2.2.2).trans input.tls
  have push := room.writeAt (k:=8) (n:=8) (by decide) (by decide)
  obtain ⟨args,edge,status,sp,saved⟩ := Diagnostic.exitOne o.values o.store stack push
  let caller : Call := ⟨args,Diagnostic.pushed o.values o.store 0x4017b9⟩
  let frames := Diagnostic.frames 24 0x4017b9 stack
  obtain ⟨t,enter⟩ : ∃ t, Thread.enterFn image "exit" caller.args caller.mem frames=some t := by
    rw [Thread.enterFn_of_func Exit.func_exit]; exact ⟨_,rfl⟩
  change (block 23 _ o.values o.store stack).blockStep image=.ofOption (Thread.enterFn image "exit" caller.args caller.mem frames) at edge
  rw [enter] at edge
  have edit := KeptBytes.store o.store (word o.values 4-8) (0x4017b9 : BitVec 64)
  have h : (word o.values 4-8).toNat=(word o.values 4).toNat-8 := room.at_ (k:=8) (by decide)
  have link : 0x419000≤(word o.values 4-8).toNat := by rw [h];exact Nat.le_trans floor (Nat.sub_le_sub_left (by decide) _)
  have nextFile := frame.afterLink _ (0x4017b9 : BitVec 64) link push room.injective
  have nextProc := (messageReturnProcess process atWriter post).afterStores edit
  have nextRoom : Window caller.mem caller.rsp 2208 (above+8) := by
    change Window _ (word args 4) _ _; rw [sp];exact (room.lower (d:=8) (by decide)).of_space edit.space
  have nextFloor : 0x419000≤caller.rsp.toNat-2208 := by
    change 0x419000≤(word args 4).toNat-2208;rw [sp,h,Nat.sub_sub];exact floor
  have nextFs : word caller.args 53=0x418078 :=
    (congrArg (Value.get 64) (saved (⟨53,by decide⟩) (by decide))).trans fs
  exact CallsInvariant.steps (b:=163) (fun loc => loc "malloc_run_state" _ 23 _ lookup rfl)
    (StepsN.of_blockStep (F:=Fn.malloc_run_state.ir π) lookup edge)
    (messageNativeExit input nextFile nextProc rfl enter status nextFs nextRoom nextFloor L obs acc)

/-- A failed field guard calls the real fwrite, observes its accepted writev
    reply, and reaches the status-1 exit_group instruction in the same stack. -/
theorem messageNativeWriter {l row H session} (cut : CutState l .state row H)
    (entry : Entry (callerAt l (atPrefix l row) H session)) :
    MessageWriter (callerAt l (atPrefix l row) H session) 331 := by
  intro v m J g site seen w sp df controls _ _ args msg fp stack
  let start := atPrefix l row
  let c : Call := ⟨args,Diagnostic.pushed w (Guard.finalStore v m) 0x4017af⟩
  have input : MessageInput l start J c := messageInput cut entry site seen sp df controls msg
  have facts : KernelFacts l {start with external:=c.mem} := messageKernel cut entry site seen sp df controls msg (.refl _)
  have process := MessageProcess.ofKernel facts input.current
  have room := messageCallerStack cut entry site sp msg
  have file : Fwrite.fp c=stderr := fp
  have src : Fwrite.src c=0x413000 := msg.text
  have size : Fwrite.total c=15 := by
    change word args 6*word args 2=15
    rw [msg.width,msg.count];rfl
  obtain ⟨t,core,writer,regs,raw,enter,atWriter,⟨n,bound,path⟩,sys,req⟩ :=
    messagePrefix input.stack input.floor input.files.staticErr file src size (Diagnostic.frames 23 0x4017af stack)
  refine ⟨t,enter,?_⟩
  intro K L α obs acc
  obtain ⟨restore,⟨space,source⟩,scratch,pipes,timers⟩ := messageWriterAdmission input atWriter file src size
  have segment := messageReplySegment (L:=L) (obs:=obs) (acc:=acc) stack atWriter input.ret restore source scratch pipes
    (fun s => timers _ (.refl _)) sys req
  have suffix := CallsInvariant.bind (b:=165) segment (Q:=_) (R:=fun a u =>
    ExitThread image l.tid (fun _ status => status=1) u ∧ ∃ rs, a=acc++callsObserved obs rs) (by
      rintro a u ⟨before,answers,out,log,post,rfl⟩
      have memory := messageReturnMemory input atWriter file src size post
      apply Calls.mapEnd (afterFwrite input process memory atWriter post room.1 room.2 obs a)
      rintro actual z ⟨rfl,fin⟩
      refine ⟨fin,[(before,.reply answers)],?_⟩
      simpa only [callsObserved,List.flatMap_cons,List.flatMap_nil,List.append_nil] using log)
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path suffix).mono (by omega)

end ProvableZdr.Llama2c.RunState.Machine
