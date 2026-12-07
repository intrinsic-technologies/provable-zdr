import ProvableZdr.Llama2c.RunState.Machine.WriterProcess

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Img Spec Composition Composition.CallLegs Musl.Stdio Llama2c.Calls Llama2c.Main.Exit Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

private theorem processAfter {l a b} (initial : MessageProcess l a) (edits : NativeStore a b) :
    MessageProcess l b := by
  induction edits with
  | same => exact initial
  | write p value _ => exact initial.afterStores (KeptBytes.store _ p value)
  | trans _ _ ih next => exact next (ih initial)

private theorem nativeSpan {l t u n} (span : Span n t u) (initial : MessageProcess l t.cursor.store) :
    StepsLe image n t u ∧ MessageProcess l u.cursor.store := by
  obtain ⟨i,le,walk⟩ := span
  suffices h : StepsN image i t u ∧ MessageProcess l u.cursor.store from ⟨⟨i,le,h.1⟩,h.2⟩
  clear le
  induction walk with
  | stop eq => cases eq; exact ⟨.zero _,initial⟩
  | move _ _ go stores _ ih =>
    obtain ⟨steps,done_⟩ := ih (processAfter initial stores)
    exact ⟨.succ go steps,done_⟩

private theorem rawCall {l : Launch} {w : Regs} {m} (stack : List (Frame KernelData))
    (codeAt : w[3].get 32=1) (room : Writable code m (word w 4-8) 8) (proc : MessageProcess l m)
    {K : Knows} (L : Lifting image K) {α : Type} (obs : KernelState → Decision → List α) (acc : List α) :
    CallsSegment L l.tid obs (fun a u => a=acc ∧ ExitThread image l.tid (fun _ status => status=1) u)
      4 acc (exitAt 10 (Fn.exit.b10 place_exit) w m stack) := by
  obtain ⟨args,call,_,rdi,_⟩ := Exit.exit_call10 (stack:=stack) room
  have low : (w[3].get 64).setWidth 32=1 :=
    (BitVec.setWidth_setWidth_of_le w[3].bits (by decide : 32≤64)).trans codeAt
  have status : underscoreExitStatus args=1 := by
    unfold underscoreExitStatus
    rw [rdi,low];rfl
  let pushed := memStore m (word w 4-8) (place_exit.pc Fn.exit.code 21)
  let frames := .call "exit" 11 (some ⟨64,place_exit.pc Fn.exit.code 21⟩)::stack
  have ready : MessageProcess l pushed := proc.afterStores (KeptBytes.store _ _ _)
  obtain ⟨u,enter,tail⟩ := Exit.Raw.toSyscall L args pushed frames ready.exit obs acc
  change (exitAt 10 _ w m stack).blockStep image=.ofOption (Thread.enterFn image "_Exit" args pushed frames) at call
  rw [enter] at call
  apply CallsInvariant.steps (b:=2) (fun local_ => local_ "exit" _ 10 _ Exit.func_exit rfl)
    (StepsN.of_blockStep Exit.func_exit call)
  apply Calls.mapEnd tail
  rintro a t ⟨eq,_,_,_,fin⟩
  exact ⟨eq,fin.imp (fun _ _ h => h.1.trans status)⟩

/-- The actual empty-FILE cleanup, ending at the final call in exit. -/
theorem messageCleanupSpan {l s J c m frames u above} {caller : Call} (input : MessageInput l s J c)
    (file : MessageStore c m) (proc : MessageProcess l m) (same : caller.mem=m)
    (enter : Thread.enterFn image "exit" caller.args caller.mem frames=some u)
    (status : word caller.args 7=1) (fs : word caller.args 53=0x418078)
    (window : Window caller.mem caller.rsp 2208 above) (bottom : 0x419000≤caller.rsp.toNat-2208)
    : ∃ (out : CFG.Output Value KernelData Reg.count), Span 153 u (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store frames) ∧
      out.values[3].get 32=1 ∧ Writable code out.store (word out.values 4-8) 8 := by
  subst m
  have tab := file.exitFiles input
  have words := file.shutdown input
  have cells := cellsOfWords (l:=l) words.2.1 words.2.2 proc.current window.injective tab.headWritable proc.exit
  obtain ⟨⟨act,args,mem,entry,geo⟩,apart⟩ := Llama2c.ReadCheckpoint.physicalExitFootprint (files:=[]) window bottom fs words.1 cells (by simp) (by simp)
  have sp : act.rsp=caller.rsp := congrArg (fun v : Regs => word v 4) args
  have savedSlots : Slots act := ⟨by rw [mem,sp]; exact window.readAt (k:=1024) (n:=1024) (by decide) (Nat.le_add_right ..),
    by rw [mem,sp]; exact window.writeAt (k:=1024) (by decide) (by decide),geo.stackSlots⟩
  have first : EntryWords act.mem := by
    rw [mem]; intro tid now
    cases Option.some.inj (proc.current.symm.trans now)
    exact ⟨words.2.1,words.2.2,file.selected⟩
  obtain ⟨_,⟨w,k,rfl,hook⟩,front⟩ := (beforeFini first entry savedSlots).endpoint
  let next := fun v => ∃ z k, v=exitAt 9 (Fn.exit.b9 place_exit) z k [] ∧ HookRegisters act z k
  obtain ⟨j,le,walk⟩ := FiniRegion.walk (endAt:=next) (k:=0) geo savedSlots hook [] (fun z k h => .stop ⟨z,k,rfl,h⟩)
  obtain ⟨_,⟨z,k,rfl,held⟩,mid⟩ := walk.endpoint
  have files : ExitFileTable [] act.mem := mem ▸ tab
  obtain ⟨parent,t,en,call,pre,ret,wr,saved⟩ := files.call geo savedSlots (by rw [mem,sp]; exact apart) held
  obtain ⟨_,out,en',last,codeAt,slot⟩ := pre.walk (.inl rfl) ret wr
  cases Option.some.inj (en.symm.trans en')
  have codeAt' : out.values[3].get 32=1 := by
    have wordAt : act.code=1 := by
      change act.args[7].get 32=1
      rw [args]
      exact (BitVec.setWidth_setWidth_of_le caller.args[7].bits (by decide : 32≤64)).symm.trans
        (congrArg (BitVec.setWidth 32) status)
    rw [codeAt,saved]; simpa using wordAt
  have span := (((front.trans mid).trans call).trans last).append frames
  change Span _ (exitAt 0 (Fn.exit.b0 place_exit) act.args act.mem frames)
    (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store frames) at span
  have start : u=exitAt 0 (Fn.exit.b0 place_exit) act.args act.mem frames := by
    apply Option.some.inj; rw [←enter,args,mem,Thread.enterFn_of_func Exit.func_exit];rfl
  exact ⟨out,start ▸ span.mono (by omega),codeAt',slot⟩

/-- Native status-1 shutdown for an empty FILE list. The register-and-store
    walk is independent of the VM lifting chosen by the enclosing contract. -/
theorem messageNativeExit {l s J c m frames u above} {caller : Call} (input : MessageInput l s J c)
    (file : MessageStore c m) (proc : MessageProcess l m) (same : caller.mem=m)
    (enter : Thread.enterFn image "exit" caller.args caller.mem frames=some u)
    (status : word caller.args 7=1) (fs : word caller.args 53=0x418078)
    (window : Window caller.mem caller.rsp 2208 above) (bottom : 0x419000≤caller.rsp.toNat-2208)
    {K : Knows} (L : Lifting image K) {α : Type} (obs : KernelState → Decision → List α) (acc : List α) :
    CallsSegment L l.tid obs (fun a t => a=acc ∧ ExitThread image l.tid (fun _ st => st=1) t) 163 acc u := by
  obtain ⟨out,span,tag,room⟩ := messageCleanupSpan input file proc same enter status fs window bottom
  have physical : u.cursor.store=m := (Thread.enterFn_store enter).trans same
  obtain ⟨⟨n,bound,path⟩,final_⟩ := nativeSpan span (physical ▸ proc)
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path
    (rawCall frames tag room final_ L obs acc)).mono (by omega)

end ProvableZdr.Llama2c.RunState.Machine
