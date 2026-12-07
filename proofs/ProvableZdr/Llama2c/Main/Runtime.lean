import ProvableZdr.Llama2c.Main.Contract
import ProvableZdr.Llama2c.Registry.Callbacks

namespace ProvableZdr.Llama2c.Main.Runtime
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.libc_start_main_stage2
open LegPlans (Frames Replies Out Callees Plan)
set_option maxRecDepth 16000

abbrev mainPC : BitVec 64 := 0x405ef3
abbrev exitPC : BitVec 64 := 0x405efa

private theorem lookup : Img.image.func "libc_start_main_stage2" = some (ir Img.place_libc_start_main_stage2) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,Img.place_libc_start_main_stage2⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "libc_start_main_stage2")) rfl

abbrev site (i : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (outer : Frames) : Thread KernelData :=
  ⟨"libc_start_main_stage2",i,0,⟨v,body,m⟩,outer⟩

def frames (i : Nat) (pc : BitVec 64) (outer : Frames) : Frames :=
  .call "libc_start_main_stage2" i (some ⟨64,pc⟩)::outer

structure MainArgs (v : Regs) (m : KernelData) (c : Call) : Prop where
  argc : word c.args 7=((word v 3).setWidth 32).setWidth 64
  argv : word c.args 6=word v 5
  envp : word c.args 2=word v 13
  sp : c.rsp=word v 4-8
  store : c.mem=memStore m (word v 4-8) mainPC
  pc : c.ret=mainPC
  mx : c.args[39]=v[39]
  sw : c.args[48]=v[48]
  tw : c.args[50]=v[50]
  cw : c.args[51]=v[51]
  df : c.args[22]=v[22]
  fs : c.args[53]=v[53]

theorem enterMain (v : Regs) (m : KernelData) (outer : Frames)
    (slot : Writable Img.image.code m (word v 4-8) 8) (target : word v 12=Img.link "main") :
    ∃ c, MainArgs v m c ∧ (site 1 (b1 Img.place_libc_start_main_stage2) v m outer).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "main" c.args c.mem (frames 2 mainPC outer)) := by
  obtain ⟨a,step,sp,argc,argv,envp,mx,sw,tw,cw,df,fs⟩ := Registry.mainCallback_registers v m outer slot target
  have pc : Img.place_libc_start_main_stage2.pc code 15=mainPC := by decide +kernel
  rw [pc] at step
  let c : Call := ⟨a,memStore m (word v 4-8) mainPC⟩
  have stack : c.rsp=word v 4-8 := congrArg (Value.get 64) sp
  have ret : c.ret=mainPC := by
    unfold Call.ret; rw [stack]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ slot
  refine ⟨c,⟨congrArg (Value.get 64) argc,?_,?_,stack,rfl,ret,mx,sw,tw,cw,df,fs⟩,step⟩
  · change a[6].get 64=_; rw [argv]; rfl
  · change a[2].get 64=_; rw [envp]; rfl

structure ExitArgs (o : Out) (c : Call) : Prop where
  status : word c.args 7=0
  sp : c.rsp=word o.values 4-8
  store : c.mem=memStore o.store (word o.values 4-8) exitPC
  pc : c.ret=exitPC
  controls : savedControls c.args=savedControls o.values
  df : c.args[22]=o.values[22]

theorem enterExit (o : Out) (outer : Frames) (zero : word o.values 0=0)
    (slot : Writable Img.image.code o.store (word o.values 4-8) 8) :
    ∃ c, ExitArgs o c ∧ (site 2 (b2 Img.place_libc_start_main_stage2) o.values o.store outer).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" c.args c.mem (frames 3 exitPC outer)) := by
  have pc : Img.place_libc_start_main_stage2.pc code 17=exitPC := by decide +kernel
  obtain ⟨a,step,status,sp,abi,df⟩ : ∃ a : Regs,
      (site 2 (b2 Img.place_libc_start_main_stage2) o.values o.store outer).blockStep Img.image=
        .ofOption (Thread.enterFn Img.image "exit" a (memStore o.store (word o.values 4-8) exitPC) (frames 3 exitPC outer)) ∧
      word a 7=0 ∧ word a 4=word o.values 4-8 ∧ savedControls a=savedControls o.values ∧ a[22]=o.values[22] := by
    unfold word at zero slot
    unfold site
    rw [Thread.blockStep_enter lookup,b2_eval,ite_eq_left slot,pc,Thread.transfer_call_fn,zero]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  let c : Call := ⟨a,memStore o.store (word o.values 4-8) exitPC⟩
  have ret : c.ret=exitPC := by
    change memLoad _ (word a 4) 64=_; rw [sp]
    exact memLoad_memStore_kernel Img.image.code o.store _ (by decide) (by decide) _ slot
  exact ⟨c,⟨status,sp,rfl,ret,abi,df⟩,step⟩

private theorem pushTask {m : KernelData} {tid : Tid} (cur : CallsTaskEntry m tid) (sp pc : BitVec 64) :
    CallsTaskEntry (memStore m sp pc) tid := by
  obtain ⟨_,back⟩ := memStore_kernel_eq m sp pc
  rw [back]; exact cur.of_tasks rfl rfl

private theorem resumeMain {outer : Frames} {o : Out} (tag : o.tag=some ⟨64,mainPC⟩) :
    Thread.ret Img.image (frames 2 mainPC outer) o =
      .next (site 2 (b2 Img.place_libc_start_main_stage2) o.values o.store outer) := by
  rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
  rfl

section
variable {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {E : CallsSpec true} {S : Callees} {lim : Nat} {base : List α}

/-- Conditions on the returned store for the pending-output shutdown contract.
    The actual CALL has already supplied EDI=0, FS, RSP and the pushed PC. -/
structure Shutdown (E : CallsSpec true) (lim : Nat) (c : Call) (K : Knows) (tid : Tid)
    {α : Type} (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (base : List α) where
  ctx : E.Ctx
  size : E.size ctx≤lim
  pre : E.pre ctx c.args c.mem
  neverReturns : ∀ out rs, ¬ E.post ctx out rs
  exit : ∀ t rs, Calls.Stopped Img.image tid t → E.exit ctx tid t rs → Q (base++callsObserved obs rs) t
  fault : ∀ t rs, E.StoreFaultEvidence K Img.image tid t → E.fault K ctx tid t rs → Q (base++callsObserved obs rs) t

/-- From the frozen post-init callback through main and the linked exit.
    Early main exits and faults bypass the return address. Only a normal
    return executes the move to EDI and consumes exit's reply history. -/
theorem mainToExitAt (v : Regs) (m : KernelData) (outer : Frames) (current : CallsTaskEntry m tid)
    (slot : Writable Img.image.code m (word v 4-8) 8) (target : word v 12=Img.link "main")
    (mainSat : SatisfiesCalls Img.image "main" (spec S)) (exitSat : SatisfiesCalls Img.image "exit" E)
    (admits : ∀ c, MainArgs v m c →
      (site 1 (b1 Img.place_libc_start_main_stage2) v m outer).blockStep Img.image=
        .ofOption (Thread.enterFn Img.image "main" c.args c.mem (frames 2 mainPC outer)) →
      ∃ p : Plan, p.caller=c ∧ p.limit≤lim ∧ Ready S p ∧
      (∀ o rs, LegPlans.normal p o rs → Writable Img.image.code o.store (word o.values 4-8) 8 ∧
        ∀ d, ExitArgs o d → Nonempty (Shutdown E lim d K tid obs Q (base++callsObserved obs rs))) ∧
      (∀ t rs, Calls.Stopped Img.image tid t → p.exits tid t rs → Q (base++callsObserved obs rs) t) ∧
      (∀ t rs, Calls.ImageFaultEvidence K Img.image tid t → p.faults K tid t rs → Q (base++callsObserved obs rs) t)) :
    CallsSegment L tid obs Q (4+callsBudget Img.image "main" (spec S) lim+
      (2+callsBudget Img.image "exit" E lim+1)) base (site 1 (b1 Img.place_libc_start_main_stage2) v m outer) := by
  obtain ⟨c,args,call⟩ := enterMain v m outer slot target
  obtain ⟨p,hc,size,ready,returned,stopped,failed⟩ := admits c args call
  obtain ⟨t,found,run⟩ := Calls.budget mainSat lim p c.args c.mem size
    (show (spec S).pre p c.args c.mem from ⟨hc ▸ ⟨rfl,rfl⟩,ready⟩) (frames 2 mainPC outer)
  have tstore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
  rw [found] at call
  obtain ⟨i,cap,steps⟩ := StepsLe.blockAt lookup call (by decide : max 1 (counts 1).length≤4)
  have active : CallsTaskEntry c.mem tid := args.store ▸ pushTask current _ _
  have tail := Calls.resumeOrStop (run K L tid active.current active.alone α obs base) (tstore ▸ active)
    (b:=2+callsBudget Img.image "exit" E lim)
    (fun o rs post live => by
      obtain ⟨wr,next⟩ := returned o rs post
      have tag := post.1.1
      rw [hc,args.pc] at tag
      refine ⟨_,resumeMain tag,?_⟩
      obtain ⟨d,h,exitCall⟩ := enterExit o outer post.2.1 wr
      obtain ⟨x⟩ := next d h
      obtain ⟨u,enter,seg⟩ := Calls.budget exitSat lim x.ctx _ _ x.size x.pre (frames 3 exitPC outer)
      have live' : CallsTaskEntry d.mem tid := h.store ▸ pushTask live _ _
      rw [enter] at exitCall
      obtain ⟨j,cap',path⟩ := StepsLe.blockAt lookup exitCall (by decide : max 1 (counts 2).length≤2)
      have end_ := Calls.mapEnd (seg K L tid live'.current live'.alone α obs (base++callsObserved obs rs))
        (Q:=Q) (fun a y e => by
          rcases e with ((⟨_,out,io,_,_,_,_,hpost,_⟩|⟨stop,io,last,rfl⟩)|⟨cert,io,fault,rfl⟩)
          · exact (x.neverReturns out io hpost).elim
          · exact x.exit y io stop last
          · exact x.fault y io cert fault)
      exact (CallsInvariant.steps (fun loc => loc _ _ 2 _ lookup rfl) path end_).mono (by omega))
    stopped failed
  exact (CallsInvariant.steps (fun loc => loc _ _ 1 _ lookup rfl) steps tail).mono (by omega)

theorem mainToExit (v : Regs) (m : KernelData) (outer : Frames) (current : CallsTaskEntry m tid)
    (slot : Writable Img.image.code m (word v 4-8) 8) (target : word v 12=Img.link "main")
    (mainSat : SatisfiesCalls Img.image "main" (spec S)) (exitSat : SatisfiesCalls Img.image "exit" E)
    (admits : ∀ c, MainArgs v m c → ∃ p : Plan, p.caller=c ∧ p.limit≤lim ∧ Ready S p ∧
      (∀ o rs, LegPlans.normal p o rs → Writable Img.image.code o.store (word o.values 4-8) 8 ∧
        ∀ d, ExitArgs o d → Nonempty (Shutdown E lim d K tid obs Q (base++callsObserved obs rs))) ∧
      (∀ t rs, Calls.Stopped Img.image tid t → p.exits tid t rs → Q (base++callsObserved obs rs) t) ∧
      (∀ t rs, Calls.ImageFaultEvidence K Img.image tid t → p.faults K tid t rs → Q (base++callsObserved obs rs) t)) :
    CallsSegment L tid obs Q (4+callsBudget Img.image "main" (spec S) lim+
      (2+callsBudget Img.image "exit" E lim+1)) base (site 1 (b1 Img.place_libc_start_main_stage2) v m outer) :=
  mainToExitAt v m outer current slot target mainSat exitSat (fun c args _ => admits c args)

end
end ProvableZdr.Llama2c.Main.Runtime
