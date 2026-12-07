import ProvableZdr.Llama2c.Main.Startup.InitWalk
import ProvableZdr.Llama2c.Main.Runtime
import ProvableZdr.Llama2c.Main.ReleaseInputs
import ProvableZdr.Llama2c.Main.Startup.Replies

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Constructor (Window Log addr written returned)

/-- Main's reached activation. The lifted fswRest field is exactly that returned by
    __init_libc, even if TOP changed during that earlier initialization. -/
structure MainInput (s : KernelState) (o : Output Value KernelData Reg.count) (d : Call) : Prop where
  geometry : ∃ ptr, Argv.Geometry d (Boot.initialRsp s) ptr
  argc : word d.args 7=12
  argv : word d.args 6=Boot.initialRsp s+8
  envp : word d.args 2=Boot.initialRsp s+112
  rsp : d.rsp=Boot.initialRsp s-56
  aligned : d.rsp.toNat%16=8
  pc : d.ret=Runtime.mainPC
  memory : ∃ n xs, TimersExpired o.store n ∧ TimersExpired (written (Boot.initialRsp s) n xs) d.mem
  df : d.args[22].get 1=0
  fs : d.args[53]=⟨64,0x418078⟩
  status : d.args[48]=o.values[48]
  controls : fswES (o.values[48].get 16)=0 → Temperature.Controls d.args

private def stageLog (v : Regs) : Log :=
  [(6,0x405ee8),(4,word v 3),(3,word v 5),(2,word v 12),(1,word v 13)]

private theorem stageStores {s o v m} (args : StageArgs s o v) :
    Constructor.store v m=written (Boot.initialRsp s) m (stageLog v) := by
  unfold Constructor.store
  rw [args.rsp]
  let raw := Boot.initialRsp s
  change memStore (memStore (memStore (memStore (memStore m (raw-8-8) _) (raw-8-16) _)
    (raw-8-24) _) (raw-8-32) _) (raw-8-48) _=_
  rw [show raw-8-8=raw-16 by bv_omega,
    show raw-8-16=raw-24 by bv_omega,
    show raw-8-24=raw-32 by bv_omega,
    show raw-8-32=raw-40 by bv_omega,
    show raw-8-48=raw-56 by bv_omega]
  rfl

/-- Track one initializer output and timer-adjusted stage-two store through
    the constructor, keeping the same witnesses for the caller's invariant. -/
theorem mainHandoffScoped { s c tid launch input o rs b n}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (done_ : Initialized s c o rs) (args : StageArgs s o b) (tm : TimersExpired o.store n) :
    ∃ v m, ScopedLe Img.image Constructor.names 44 (stageThread b n) (returned v m) ∧
      Writable Img.image.code m (word v 4-8) 8 ∧ word v 12=Img.link "main" ∧
      ∀ d, Runtime.MainArgs v m d → MainInput s o d := by
  let raw := Boot.initialRsp s
  obtain ⟨ptr,launchArgs,_⟩ := h.argv
  have argv := argvAfterInit h done_ tm launchArgs
  obtain ⟨lit,ctor,_⟩ := imageAfterInit load h done_ tm
  have space : Memory.space n=Memory.space c.mem :=
    (congrArg (fun x => x.getD {}) tm.memory.1).trans done_.frame.1
  have win : Window raw n := ⟨h.stack.ofSpace space,h.injective.of_space space,h.high,by dsimp only [raw]; have := argv.range; omega⟩
  have data := Musl.Stdio.LaunchImage.dataAtLaunch load
  have rd := (data.access 0x416fa0 8 (by decide) (by decide)).1
  have readable : Readable n 0x416fa0 8 := ⟨rd.1,Accessible.of_space' (space.trans h.memory.space) rd.2⟩
  obtain ⟨a,step,asp,count,vector,main,env,kept,_⟩ := Constructor.callAtStage args argv win.stack win.inj
  rw [stageStores args] at step
  have entry : Thread.enterFn Img.image "__libc_start_init" a (written raw n (stageLog b)) Constructor.frames=
      some (Constructor.block 0 Img.Fn.__libc_start_init.b0 a (written raw n (stageLog b))) := by
    rw [Thread.enterFn_of_func Constructor.lookup]; rfl
  rw [entry] at step
  have first := ScopedLe.block (names:=Constructor.names) stageFn step (by decide : max 1 (Img.Fn.libc_start_main_stage2.counts 0).length≤11) (by change "libc_start_main_stage2"∈Constructor.names; decide)
  have ret : memLoad (written raw n (stageLog b)) (addr raw 6) 64=0x405ee8 := win.load _ 6
  obtain ⟨v,walk,bx,bp,sp,k⟩ := Constructor.walk win (stageLog b) a asp ret readable ctor
  let ys := Constructor.resultLog a (stageLog b)
  have next : word v 4-8=addr raw 6 := by rw [sp]; change raw-48-8=raw-56; bv_omega
  have reg (i : Fin Reg.count) (hi : i∈[22,39,48,50,51,53]) : v[i]=o.values[i] := by
    have inKeep : ∀ i : Fin Reg.count, i∈[22,39,48,50,51,53] → i∈Constructor.keep := by decide
    have outside : ∀ i : Fin Reg.count, i∈[22,39,48,50,51,53] → i.val∉[0,3,4,5,12,13] := by decide
    exact (k i (inKeep i hi)).trans ((kept i (outside i hi)).trans (args.controls i hi))
  refine ⟨v,written raw n ys,first.trans walk,
    next ▸ ((win.atWrites ys).access 6).2,(congrArg (Value.get 64) (k 12 (by decide))).trans main,?_⟩
  intro d hand
  let zs : Log := (6,Runtime.mainPC)::ys
  have mem : d.mem=written raw n zs := by rw [hand.store,next]; rfl
  have spMain : d.rsp=raw-56 := hand.sp.trans next
  have vectorMain := (hand.argv.trans bp).trans vector
  have mx := hand.mx.trans (reg 39 (by decide))
  have sw := hand.sw.trans (reg 48 (by decide))
  have tw := hand.tw.trans (reg 50 (by decide))
  have cw := hand.cw.trans (reg 51 (by decide))
  refine ⟨⟨ptr,Argv.Geometry.ofWindow (mem ▸ win.argv argv zs) vectorMain (mem ▸ win.literals lit zs)
    (mem ▸ (win.atWrites zs).inj) (mem ▸ (win.atWrites zs).stack) win.high ?_ ?_⟩,
    ?_,vectorMain,(hand.envp.trans (congrArg (Value.get 64) (k 13 (by decide)))).trans env,
    spMain,?_,hand.pc,⟨n,zs,tm,mem ▸ .refl _⟩,?_,(hand.fs.trans (reg 53 (by decide))).trans done_.fs,sw,?_⟩
  · rw [spMain]; change raw.toNat-65536+9640≤(raw-56).toNat; have := win.high; bv_omega
  · rw [spMain]; change (raw-56).toNat+8≤raw.toNat; have := win.high; bv_omega
  · rw [hand.argc,bx,count]; rfl
  · have aligned := h.aligned
    rw [h.rsp] at aligned
    change (raw-40+8).toNat%16=0 at aligned
    rw [spMain]
    have := win.high
    bv_omega
  · exact (congrArg (fun x : Value => x.get 1)
      ((hand.df.trans (reg 22 (by decide))).trans (done_.saved 22 (by decide)))).trans h.df
  · intro es
    have bsw := args.controls 48 (by decide)
    exact (stageAtofControls load h done_ args (bsw ▸ es)).ofKept
      (congrArg (fun x : Value => (x.get 32).extractLsb' 6 26) (mx.trans (args.controls 39 (by decide)).symm)) (cw.trans (args.controls 51 (by decide)).symm)
      (sw.trans bsw.symm) (tw.trans (args.controls 50 (by decide)).symm)

theorem mainHandoffAt {s c tid launch input o rs b n}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (done_ : Initialized s c o rs) (args : StageArgs s o b) (tm : TimersExpired o.store n) :
    ∃ v m, StepsLe Img.image 44 (stageThread b n) (returned v m) ∧
      Writable Img.image.code m (word v 4-8) 8 ∧ word v 12=Img.link "main" ∧
      ∀ d, Runtime.MainArgs v m d → MainInput s o d := by
  obtain ⟨v,m,path,slot,target,hand⟩ := mainHandoffScoped load h done_ args tm
  exact ⟨v,m,path.steps,slot,target,hand⟩

/-- From any actual stage-two endpoint through both constructor calls to
    the instruction block that calls main. Its CALL produces every parser
    memory premise from the launch and preserves the exact TLS history. -/
theorem mainHandoff {s c tid launch input α obs base acc u}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (stage : StageEntry (α:=α) s c obs base acc u) :
    ∃ o rs v m, Initialized s c o rs ∧ acc=base++callsObserved obs rs ∧
      (∀ r∈rs, replyRule r) ∧ StepsLe Img.image 44 u (returned v m) ∧
      Writable Img.image.code m (word v 4-8) 8 ∧ word v 12=Img.link "main" ∧
      ∀ d, Runtime.MainArgs v m d → MainInput s o d := by
  obtain ⟨o,rs,b,n,init,args,tm,hist,rfl⟩ := stage
  obtain ⟨v,m,path,slot,target,hand⟩ := mainHandoffAt load h init args tm
  exact ⟨o,rs,v,m,init,hist,startupReplies init,path,slot,target,hand⟩

end ProvableZdr.Llama2c.Main.Startup
