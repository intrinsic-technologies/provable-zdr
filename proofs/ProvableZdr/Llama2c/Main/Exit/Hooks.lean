import ProvableZdr.Llama2c.Main.Exit.Entry
import ProvableZdr.Llama2c.Musl.Fn.ExitDrainedLayout
import ProvableZdr.Llama2c.CallLegs.LinkedReentry

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Exit.History Composition Spec
open LinuxUserProofs.Musl.ExitProof (exitAt locked)

structure HookRegisters (c : ExitCall) (w : Regs) (m : KernelData) : Prop extends Exit.AtHook c (View c) w m where
  fs : w[53] = c.args[53]
  df : w[22] = c.args[22]

theorem HookRegisters.atLock {c : ExitCall} (entry : Exit.Entry c) (slots : Slots c) (w : Regs)
    (status : w[3] = ⟨64,c.code.setWidth 64⟩) (stack : w[4] = ⟨64,c.rsp-8⟩)
    (fs : w[53] = c.args[53]) (df : w[22] = c.args[22]) :
    HookRegisters c w (locked c (ExitSyms.of place_exit)) := by
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  have view := viewAtLock c low w stack
  have addr : word w 4 - 8 = c.rsp - 16 := by rw [view.sp]; bv_omega
  exact ⟨⟨view,status,addr ▸ view.frame.writable (entry.push (c.rsp-16,8) (by simp)).2⟩,fs,df⟩

/-- The concrete CALL and RET of the first hook. The second block consumes the
guard installed by the first and resumes the original exit activation. -/
theorem weakBlocks {c w m} (slots : Slots c) (h : HookRegisters c w m) (rs : List (Frame KernelData)) :
    ∃ child z u, HookRegisters c z u ∧
      (exitAt 7 (Fn.exit.b7 place_exit) w m rs).blockStep image =
        .next (weakThread child (.call "exit" 8 (some ⟨64,pc 16⟩)::rs)) ∧
      (weakThread child (.call "exit" 8 (some ⟨64,pc 16⟩)::rs)).blockStep image =
        .next (exitAt 8 (Fn.exit.b8 place_exit) z u rs) := by
  obtain ⟨a,call,sp,passed⟩ := Exit.exit_call7 (stack := rs) h.slot
  let child : Call := ⟨a,push w m 16⟩
  have stack : child.rsp=word w 4-8 := by change a[4].get 64=_; rw [sp]; rfl
  have wordPC : child.ret = pc 16 := by
    unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ h.slot
  have pre := slots.returnable h.inv sp h.slot (by decide +kernel : (pc 16).toNat < Memory.userLimit)
  obtain ⟨out,ret,abi,mem,_,kept⟩ := weakReturn child pre
  have preserved := (passed.preserved (by decide +revert)).trans kept
  have rsp : word out.values 4 = word w 4 := by rw [abi.2.1,stack,BitVec.sub_add_cancel]
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  have childFrame := h.inv.pushFrame low 16
  have view : View c out.values out.store := ⟨rsp.trans h.inv.sp,mem ▸ childFrame⟩
  have slot : Writable image.code out.store (word out.values 4-8) 8 := by
    rw [rsp,mem]; exact (KeptBytes.store m _ (pc 16)).writable h.slot
  refine ⟨child,_,_,⟨⟨view,(preserved.get 3 (by decide) (by decide)).trans h.status,slot⟩,
    (preserved.get 53 (by decide) (by decide)).trans h.fs,(preserved.get 22 (by decide) (by decide)).trans h.df⟩,?_,?_⟩
  · rw [show Thread.enterFn image "__funcs_on_exit" a (push w m 16)
        (.call "exit" 8 (some ⟨64,pc 16⟩)::rs) = _ from enterWeak child _] at call
    exact call
  · have accepted : Frame.accepts (some ⟨64,pc 16⟩) out.tag = true := by rw [abi.1,wordPC]; simp
    have back := (Thread.blockStep_eq_done ret).2 (.call "exit" 8 (some ⟨64,pc 16⟩)::rs)
    rw [Thread.ret_call_of_accepts accepted,Thread.enter_of_blocks Exit.func_exit (b:=8)
      (body:=Fn.exit.b8 place_exit) rfl] at back
    exact back

private theorem weak {c w m} (slots : Slots c) (h : HookRegisters c w m) (rs : List (Frame KernelData)) :
    ∃ z u, HookRegisters c z u ∧ StepsLe image 3 (exitAt 7 (Fn.exit.b7 place_exit) w m rs)
      (exitAt 8 (Fn.exit.b8 place_exit) z u rs) := by
  obtain ⟨child,z,u,end_,call,ret⟩ := weakBlocks slots h rs
  have func : image.func "__funcs_on_exit" = some (Fn.__funcs_on_exit.ir place___funcs_on_exit) :=
    Image.ofList_func (code:=Img.code) namesNodup (e:=⟨Fn.__funcs_on_exit.fn,place___funcs_on_exit⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="__funcs_on_exit")) rfl
  exact ⟨z,u,end_,2,by decide,(StepsN.of_blockStep (F:=Fn.exit.ir place_exit) Exit.func_exit call).trans
    (StepsN.of_blockStep (F:=Fn.__funcs_on_exit.ir place___funcs_on_exit) func ret)⟩

/-- The saved exit status and stack view accompany the output of the same
    destructor invocation whose native return tag matches exit block 9. -/
theorem finiInvocation {c w m files} (geometry : Geometry files c) (slots : Slots c) (h : HookRegisters c w m)
    (rs : List (Frame KernelData)) :
    ∃ child : Call, (exitAt 8 (Fn.exit.b8 place_exit) w m rs).blockStep image =
        .ofOption (Thread.enterFn image "__libc_exit_fini" child.args child.mem (.call "exit" 9 (some ⟨64,pc 17⟩)::rs)) ∧
      Crt.FiniArray.abiSpec.pre child child.args child.mem ∧
      ∀ out, Crt.FiniArray.abiSpec.post child out →
        Frame.accepts (some ⟨64,pc 17⟩) out.tag = true ∧ HookRegisters c out.values out.store := by
  obtain ⟨a,call,sp,passed⟩ := Exit.exit_call8 (stack := rs) h.slot
  let child : Call := ⟨a,push w m 17⟩
  have stack : child.rsp = word w 4-8 := by change a[4].get 64=_; rw [sp]; rfl
  have offset : child.rsp = c.rsp-16 := by rw [stack,h.inv.sp]; bv_omega
  have wordPC : child.ret = pc 17 := by
    unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ h.slot
  have layout := geometry.finiLayout slots h.inv a sp h.slot
  refine ⟨child,call,⟨⟨rfl,rfl⟩,layout⟩,?_⟩
  rintro out ⟨tag,rsp,restored,kept⟩
  refine ⟨by rw [tag,wordPC]; simp,?_⟩
  have out4 : out.values[4] = ⟨64,word w 4⟩ := by rw [rsp,stack,BitVec.sub_add_cancel]
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  have view := h.inv.afterFini low child offset rfl out4 kept
  have bx : word a 3 = c.code.setWidth 64 := by
    change a[3].get 64 = _
    rw [passed.get 3 (by decide) (by decide),h.status]; rfl
  have slot : Writable image.code out.store (word out.values 4-8) 8 := by
    unfold word; rw [out4,Value.get_mk64]
    exact kept.writable ((KeptBytes.store m _ (pc 17)).writable h.slot)
  exact ⟨⟨view,restored.bx.trans (congrArg (fun bits => (⟨64,bits⟩ : Value)) bx),slot⟩,
    (restored.rest.get 53 (by decide) (by decide)).trans ((passed.get 53 (by decide) (by decide)).trans h.fs),
    (restored.rest.get 22 (by decide) (by decide)).trans ((passed.get 22 (by decide) (by decide)).trans h.df)⟩

private theorem fini {c w m files} (geometry : Geometry files c) (slots : Slots c) (h : HookRegisters c w m)
    (rs : List (Frame KernelData)) :
    ∃ z u, HookRegisters c z u ∧ StepsLe image 41 (exitAt 8 (Fn.exit.b8 place_exit) w m rs)
      (exitAt 9 (Fn.exit.b9 place_exit) z u rs) := by
  obtain ⟨child,call,pre,post⟩ := finiInvocation geometry slots h rs
  obtain ⟨out,ensures,walk⟩ := StepsLe.call (F:=Fn.exit.ir place_exit) (c:=child)
    Crt.FiniArray.withinABI Exit.func_exit call pre
  obtain ⟨accepted,held⟩ := post out ensures
  exact ⟨_,_,held,walk _ accepted (Thread.enter_of_blocks Exit.func_exit rfl ..)⟩

/-- From the real exit entry, both linked hooks return to block 9 using at most
54 ordinary instructions. The saved status and the call slot survive the destructor. -/
theorem throughHooks {c : ExitCall} (entry : Exit.Entry c) {files} (geometry : Geometry files c) (slots : Slots c)
    (rs : List (Frame KernelData)) :
    ∃ t w m, Thread.enterFn image "exit" c.args c.mem rs = some t ∧
      StepsLe image 54 t (exitAt 9 (Fn.exit.b9 place_exit) w m rs) ∧ HookRegisters c w m := by
  have ent : Thread.enterFn image "exit" c.args c.mem rs =
      some (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem rs) := by rw [Thread.enterFn_of_func Exit.func_exit]; rfl
  obtain ⟨v,first,zero,bx,sp,initial⟩ := Exit.exit_entry entry rs
  obtain ⟨w,second,keep⟩ := Exit.exit_test (m := locked c (ExitSyms.of place_exit)) (stack := rs) zero
  have start := HookRegisters.atLock entry slots w ((keep.get 3 (by decide) (by decide)).trans bx)
    ((keep.get 4 (by decide) (by decide)).trans sp)
    ((keep.get 53 (by decide) (by decide)).trans (initial.get 53 (by decide) (by decide)))
    ((keep.get 22 (by decide) (by decide)).trans (initial.get 22 (by decide) (by decide)))
  obtain ⟨z,u,weakEnd,one⟩ := weak slots start rs
  obtain ⟨z',u',finiEnd,two⟩ := fini geometry slots weakEnd rs
  obtain ⟨n,h₁,w₁⟩ := one
  obtain ⟨m,h₂,w₂⟩ := two
  have init₁ := StepsN.of_blockStep (F := Fn.exit.ir place_exit) Exit.func_exit first
  have init₂ := StepsN.of_blockStep (F := Fn.exit.ir place_exit) Exit.func_exit second
  refine ⟨_,z',u',ent,⟨8+2+n+m,by omega,((init₁.trans init₂).trans w₁).trans w₂⟩,finiEnd⟩

structure HookAdmission (s : KernelState) (c : ExitCall) : Prop where
  args : c.args = (activation s).args
  mem : c.mem = s.external
  zero : c.code = 0
  geometry : Geometry [] c
  slots : Slots c
  apart : Musl.Stdio.StackApart c.mem [] [(c.rsp-1024,1024)]

/-- The launch-thread at the cut is the native block-zero activation with the
empty outer stack. Its writable slots and destructor geometry come from the cut. -/
theorem entryAtCut {l : Launch} {s : KernelState} (here : Here Concrete.carry l .exit s) :
    ∃ c : ExitCall, HookAdmission s c ∧ Exit.Entry c ∧
      let t := exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem []
      Agrees Img.instrs.lifting (launchThread image s l.tid (some t)) ∧
      Running (launchThread image s l.tid (some t)) l.tid t ∧ OnlyTask s l.tid := by
  obtain ⟨zero,⟨c,args,mem,entry,geo⟩,stack⟩ := nativeEntry here
  have sp : c.rsp = reg s .rsp := by
    change c.args[4].get 64 = _
    rw [args]; unfold activation; rw [argsOf_get]; rfl
  have slots : Slots c := by
    obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
    let s := Concrete.atPrefix l ds
    have res : Cleanup.Resources l s (reg s .rsp - 968) := cut.extra
    have window : Llama2c.Calls.Window c.mem c.rsp 32712 56 := by
      simpa only [mem,sp,BitVec.sub_add_cancel] using res.window
    exact ⟨window.readAt (k:=1024) (by decide) (by decide),window.writeAt (k:=1024) (by decide) (by decide),geo.stackSlots⟩
  let t := exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem []
  obtain ⟨u,ent,ag,run,only⟩ := enterCutNil here Img.instrs
  have same : Thread.enter image "exit" 0 (activation s).args s.external [] = some t := by
    rw [←args,←mem]
    exact Thread.enter_of_blocks Exit.func_exit rfl ..
  obtain rfl := Option.some.inj (ent.symm.trans same)
  have offset : c.rsp = (activation s).rsp := congrArg (fun a : Regs => word a 4) args
  refine ⟨c,⟨args,mem,?_,geo,slots,by rw [mem,offset]; exact stack⟩,entry,ag,run,only⟩
  change c.args[7].get 32 = 0
  rw [args]
  change (activation s).args[7].get 64 = 0 at zero
  exact (BitVec.setWidth_setWidth_of_le (activation s).args[7].bits (by decide : 32 ≤ 64)).symm.trans
    (congrArg (BitVec.setWidth 32) zero)

/-- At the frozen exit cut the saved physical CPU and stack admit both shutdown hooks. -/
theorem hooksAtCut {l : Launch} {s : KernelState} (here : Here Concrete.carry l .exit s) :
    ∃ (c : ExitCall) (t : Thread KernelData) (w : Regs) (m : KernelData),
      HookAdmission s c ∧
      Agrees Img.instrs.lifting (launchThread image s l.tid (some t)) ∧
      Running (launchThread image s l.tid (some t)) l.tid t ∧ OnlyTask s l.tid ∧
      StepsLe image 54 t (exitAt 9 (Fn.exit.b9 place_exit) w m []) ∧ HookRegisters c w m := by
  obtain ⟨c,site,entry,ag,run,only⟩ := entryAtCut here
  obtain ⟨t,w,m,entered,walk,at_⟩ := throughHooks entry site.geometry site.slots []
  rw [Thread.enterFn_of_func Exit.func_exit] at entered
  have eq := (Thread.enter_of_blocks Exit.func_exit (b:=0) (body:=Fn.exit.b0 place_exit) rfl c.args c.mem []).symm.trans entered
  cases Option.some.inj eq
  exact ⟨c,_,w,m,site,ag,run,only,walk,at_⟩

end ProvableZdr.Llama2c.Main.Exit
