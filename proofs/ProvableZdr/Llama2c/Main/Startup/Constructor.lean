import ProvableZdr.Llama2c.Main.Startup.Preserve
import ProvableZdr.Llama2c.Img.Evals146

namespace ProvableZdr.Llama2c.Main.Startup.Constructor
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.libc_start_main_stage2

abbrev slots (sp : BitVec 64) : List Range :=
  [(sp-8,8),(sp-16,8),(sp-24,8),(sp-32,8),(sp-48,8)]

noncomputable abbrev store (v : Regs) (m : KernelData) :=
  let sp := word v 4
  memStore (memStore (memStore (memStore (memStore m (sp-8) (word v 13)) (sp-16) (word v 12))
    (sp-24) (word v 5)) (sp-32) (word v 3)) (sp-48) (Img.place_libc_start_main_stage2.pc code 11)

theorem stores (v : Regs) (m : KernelData) : KeptBytes m (store v m) (slots (word v 4)) :=
  ((((KeptBytes.store m _ _).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)).trans
    (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)

abbrev frames := Frame.call "libc_start_main_stage2" 1 (some ⟨64,0x405ee8⟩)::Boot.frames

/-- The first stage-two block saves argc, argv, envp and main for use after
    the constructor. Its five stores leave all twelve launch strings intact. -/
theorem callAtStage {s o v m ptr} (args : StageArgs s o v) (argv : Argv.LaunchArgs m (Boot.initialRsp s) ptr)
    (stack : Musl.Fmt.Region m (Boot.initialRsp s-65536) 65536) (inj : AllInjective m) :
    ∃ a, (stageThread v m).blockStep Img.image=.ofOption (Thread.enterFn Img.image "__libc_start_init" a (store v m) frames) ∧
      word a 4=Boot.initialRsp s-56 ∧ word a 3=12 ∧ word a 5=Boot.initialRsp s+8 ∧
      word a 12=Img.link "main" ∧ word a 13=Boot.initialRsp s+112 ∧
      RegistersKeptBut [0,3,4,5,12,13] v a ∧ Argv.LaunchArgs (store v m) (Boot.initialRsp s) ptr := by
  let raw := Boot.initialRsp s
  have low := (stack.base_toNat (by decide : 65536<2^47)).1
  change 65536≤(Boot.initialRsp s).toNat at low
  have offset (i : Nat) (hi : i≤48) :
      word v 4-BitVec.ofNat 64 i=raw-65536+BitVec.ofNat 64 (65536-(8+i)) := by
    apply Eq.trans _ (Musl.Fmt.Region.sub_as_offset (j:=65536) (k:=8+i) (by omega) (by decide) low)
    rw [args.rsp,BitVec.ofNat_add]; change raw-8-_=raw-(_+_); bv_omega
  have wr (i : Nat) (hi : i≤48) : Writable Img.image.code m (word v 4-BitVec.ofNat 64 i) 8 :=
    offset i hi ▸ stack.writeAt _ _ (by omega) (by decide)
  have below {i : Nat} (hi : i≤48) : (word v 4-BitVec.ofNat 64 i).toNat+8≤raw.toNat := by
    rw [offset i hi,toNat_add_ofNat stack.read.1 (by omega)]
    have base := (stack.base_toNat (by decide : 65536<2^47)).2
    change (raw-65536).toNat=raw.toNat-65536 at base
    dsimp only [raw] at base ⊢
    rw [base]
    omega
  have saved := argv.afterWrites inj (stores v m) (by
    intro r mem
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact below (i:=8) (by decide) | exact below (i:=16) (by decide) |
      exact below (i:=24) (by decide) | exact below (i:=32) (by decide) | exact below (i:=48) (by decide))
  have at8 : Writable Img.image.code m (word v 4-8) 8 := wr 8 (by decide)
  have at16 : Writable Img.image.code m (word v 4-16) 8 := wr 16 (by decide)
  have at24 : Writable Img.image.code m (word v 4-24) 8 := wr 24 (by decide)
  have at32 : Writable Img.image.code m (word v 4-32) 8 := wr 32 (by decide)
  have at48 : Writable Img.image.code m (word v 4-48) 8 := wr 48 (by decide)
  have w16 := at16.memStore (word v 4-8) (word v 13)
  have w24 := (at24.memStore (word v 4-8) (word v 13)).memStore (word v 4-16) (word v 12)
  have w32 := ((at32.memStore (word v 4-8) (word v 13)).memStore (word v 4-16)
    (word v 12)).memStore (word v 4-24) (word v 5)
  have w48 := (((at48.memStore (word v 4-8) (word v 13)).memStore (word v 4-16)
    (word v 12)).memStore (word v 4-24) (word v 5)).memStore (word v 4-32) (word v 3)
  refine ⟨?_,?step,?sp,?argc,?argv,?main,?env,?kept,saved⟩
  case step =>
    rw [Thread.blockStep_enter stageFn,b0_eval]
    simp only [word] at at8 w16 w24 w32 w48
    simp only [at8,w16,w24,w32,w48,↓reduceIte]
    rw [Thread.transfer_call_fn_of _ _ _ _ _ _ _ rfl]
    rfl
  case sp => change word v 4-48=_; rw [args.rsp]; bv_omega
  case argc => change ((word v 6).setWidth 32).signExtend 64=_; rw [args.argc]; decide
  case argv => exact args.argv
  case main => exact args.main
  case env =>
    change word v 2+(((word v 6).setWidth 32).signExtend 64 <<< 3)+8=_
    rw [args.argc,args.argv]
    change Boot.initialRsp s+8+96+8=Boot.initialRsp s+112
    bv_omega
  case kept => program_kept_but

/-- From every endpoint of the launch-to-stage-two game, eleven instructions
    enter the constructor dispatcher with the release argv still readable. -/
theorem reached {s c α obs base acc u} (h : Input s c) (stage : StageEntry (α:=α) s c obs base acc u) :
    ∃ a n ptr t, Thread.enterFn Img.image "__libc_start_init" a n frames=some t ∧ StepsLe Img.image 11 u t ∧
      word a 4=Boot.initialRsp s-56 ∧ word a 3=12 ∧ word a 5=Boot.initialRsp s+8 ∧
      word a 12=Img.link "main" ∧ word a 13=Boot.initialRsp s+112 ∧ Argv.LaunchArgs n (Boot.initialRsp s) ptr := by
  obtain ⟨o,rs,v,m,done_,args,tm,_,rfl⟩ := stage
  obtain ⟨ptr,argv,_⟩ := h.argv
  have space : Memory.space m=Memory.space c.mem := (congrArg (fun x => x.getD {}) tm.memory.1).trans done_.frame.1
  obtain ⟨a,step,sp,count,vector,main,env,_,saved⟩ := callAtStage args (argvAfterInit h done_ tm argv)
    (h.stack.ofSpace space) (h.injective.of_space space)
  have lookup : Img.image.func "__libc_start_init"=some (Img.Fn.__libc_start_init.ir Img.place___libc_start_init) :=
    Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.__libc_start_init.fn,Img.place___libc_start_init⟩)
      (i:=Img.entries.findIdx fun f => f.fn.name=="__libc_start_init") rfl
  let t : Thread KernelData := ⟨"__libc_start_init",0,0,⟨a,Img.Fn.__libc_start_init.b0 Img.place___libc_start_init,store v m⟩,frames⟩
  have entered : Thread.enterFn Img.image "__libc_start_init" a (store v m) frames=some t := by
    rw [Thread.enterFn_of_func lookup]; rfl
  rw [entered] at step
  exact ⟨a,_,ptr,t,entered,StepsLe.blockAt stageFn step (by decide),sp,count,vector,main,env,saved⟩

end ProvableZdr.Llama2c.Main.Startup.Constructor
