import LinuxUserProofs.VM.BlockTactics
import ProvableZdr.Llama2c.Basic.Sites
import ProvableZdr.Llama2c.Img.Evals146
import ProvableZdr.Llama2c.Img.Evals147

/-! The registry's dynamic-call preconditions use the System V lookup. The
release callbacks have wider signatures and use the site's declared edge. -/

namespace ProvableZdr.Llama2c.Registry

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

set_option maxRecDepth 8192

theorem initCallback : DeclaredTarget 0x405eb6 (link "frame_dummy") :=
  ⟨["frame_dummy"], by decide +kernel, "frame_dummy", .head _, rfl⟩

theorem mainCallback : DeclaredTarget 0x405ef0 (link "main") :=
  ⟨["main"], by decide +kernel, "main", .head _, rfl⟩

theorem finiCallback : DeclaredTarget 0x405f49 (link "__do_global_dtors_aux") :=
  ⟨["__do_global_dtors_aux"], by decide +kernel, "__do_global_dtors_aux", .head _, rfl⟩

theorem releaseCallbackLookup :
    image.fnAt (link "frame_dummy") = none ∧ image.fnAt (link "main") = none ∧
    image.fnAt (link "__do_global_dtors_aux") = none := by decide +kernel

private theorem lastPushed {n : Nat} (v : Vector Value n) (x : Value) :
    (v.push x)[Fin.last n] = x := Vector.getElem_push_eq

private theorem namedCall (name : Sym) (args : CFG.Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (rsp : Value) (sp : args[4] = rsp) :
    ∃ result, Thread.Outcome.ofOption (Thread.enterFn image name args m stack) =
      .ofOption (Thread.enterFn image name result m stack) ∧ result[4] = rsp :=
  ⟨args, rfl, sp⟩

private theorem describeCall {args : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (name : Sym) (P : CFG.Values Value Reg.count → Prop) (h : P args) :
    ∃ a, Thread.Outcome.ofOption (Thread.enterFn image name args m stack) =
      .ofOption (Thread.enterFn image name a m stack) ∧ P a := ⟨args,rfl,h⟩

set_option maxHeartbeats 1000000 in
theorem initCallback_registers (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (writable : Writable image.code m (v[4].get 64 - 8) 8)
    (readable : Readable m (v[3].get 64) 8)
    (target : memLoad m (v[3].get 64) 64 = link "frame_dummy") :
    let start : Thread KernelData := ⟨"__libc_start_init", 2, 0, ⟨v, Fn.__libc_start_init.b2 place___libc_start_init, m⟩, stack⟩
    let ret := place___libc_start_init.pc Fn.__libc_start_init.code 8
    ∃ args, start.blockStep image = .ofOption (Thread.enterFn image "frame_dummy" args
      (memStore m (v[4].get 64 - 8) ret) (.call "__libc_start_init" 3 (some ⟨64, ret⟩) :: stack)) ∧
      args[4] = ⟨64, v[4].get 64 - 8⟩ ∧
      VM.RegistersPreserved [3,5,12,13,22,39,48,50,51,53] v args := by
  have hf : image.func "__libc_start_init" = some (Fn.__libc_start_init.ir place___libc_start_init) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_start_init.fn, place___libc_start_init⟩)
      (i := entries.findIdx (fun e => e.fn.name == "__libc_start_init")) rfl
  have low : (link "frame_dummy").toNat < Memory.userLimit := by decide +kernel
  dsimp only
  rw [Thread.blockStep_enter hf, Fn.__libc_start_init.b2_eval]
  simp only [writable, readable, target, low, and_self, ↓reduceIte]
  have key : (dialect (σ := KernelData) image.code).key ⟨64, link "frame_dummy"⟩ =
        (place___libc_start_init.sym "frame_dummy").toNat := rfl
  simp only [key, functionEdges, List.map_cons, List.map_nil, List.lookup, beq_self_eq_true, CFG.Edge.eval]
  rw [Thread.transfer_call_fn_of (hk := rfl)]
  have ret : place___libc_start_init.pc Fn.__libc_start_init.code 7 + 2 = place___libc_start_init.pc Fn.__libc_start_init.code 8 := rfl
  rw [ret]
  simp only [CFG.Cont.eval, Option.map_some, lastPushed]
  apply describeCall _ (fun a => a[4]=⟨64,v[4].get 64-8⟩ ∧
    VM.RegistersPreserved [3,5,12,13,22,39,48,50,51,53] v a)
  constructor
  · rw [Values.getElem_select]
    change (_ : Vector Value 59)[56] = _
    simp (disch := decide) only [Vector.getElem_push_eq, Vector.getElem_push_lt]
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (e|e|e|e|e|e|e|e|e|e) <;> subst i
    all_goals simp only [Fin.getElem_fin,Values.getElem_select]
    next =>
      change (_ : Vector Value 59)[3]=v[3]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[5]=v[5]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[12]=v[12]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[13]=v[13]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[22]=v[22]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[39]=v[39]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[48]=v[48]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[50]=v[50]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[51]=v[51]
      simp (disch := decide) only [Vector.getElem_push_lt]
    next =>
      change (_ : Vector Value 59)[53]=v[53]
      simp (disch := decide) only [Vector.getElem_push_lt]

theorem initCallback_step (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (writable : Writable image.code m (v[4].get 64 - 8) 8)
    (readable : Readable m (v[3].get 64) 8)
    (target : memLoad m (v[3].get 64) 64 = link "frame_dummy") :
    let start : Thread KernelData := ⟨"__libc_start_init", 2, 0, ⟨v, Fn.__libc_start_init.b2 place___libc_start_init, m⟩, stack⟩
    let ret := place___libc_start_init.pc Fn.__libc_start_init.code 8
    ∃ args, start.blockStep image = .ofOption (Thread.enterFn image "frame_dummy" args
      (memStore m (v[4].get 64 - 8) ret) (.call "__libc_start_init" 3 (some ⟨64, ret⟩) :: stack)) ∧
      args[4] = ⟨64, v[4].get 64 - 8⟩ := by
  obtain ⟨a,step,sp,_⟩ := initCallback_registers v m stack writable readable target
  exact ⟨a,step,sp⟩

theorem finiCallback_step (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (writable : Writable image.code m (v[4].get 64 - 8) 8)
    (readable : Readable m (v[3].get 64 - 8) 8)
    (target : memLoad m (v[3].get 64 - 8) 64 = link "__do_global_dtors_aux") :
    let start : Thread KernelData := ⟨"__libc_exit_fini", 1, 0, ⟨v, Fn.__libc_exit_fini.b1 place___libc_exit_fini, m⟩, stack⟩
    let ret := place___libc_exit_fini.pc Fn.__libc_exit_fini.code 9
    ∃ args, start.blockStep image = .ofOption (Thread.enterFn image "__do_global_dtors_aux" args
      (memStore m (v[4].get 64 - 8) ret) (.call "__libc_exit_fini" 2 (some ⟨64, ret⟩) :: stack)) ∧
      args[4] = ⟨64, v[4].get 64 - 8⟩ := by
  have hf : image.func "__libc_exit_fini" = some (Fn.__libc_exit_fini.ir place___libc_exit_fini) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_exit_fini.fn, place___libc_exit_fini⟩)
      (i := entries.findIdx (fun e => e.fn.name == "__libc_exit_fini")) rfl
  have low : (link "__do_global_dtors_aux").toNat < Memory.userLimit := by decide +kernel
  dsimp only
  rw [Thread.blockStep_enter hf, Fn.__libc_exit_fini.b1_eval]
  simp only [writable, readable, target, low, and_self, ↓reduceIte]
  have key : (dialect (σ := KernelData) image.code).key ⟨64, link "__do_global_dtors_aux"⟩ =
        (place___libc_exit_fini.sym "__do_global_dtors_aux").toNat := rfl
  simp only [key, functionEdges, List.map_cons, List.map_nil, List.lookup, beq_self_eq_true, CFG.Edge.eval]
  rw [Thread.transfer_call_fn_of (hk := rfl)]
  have ret : place___libc_exit_fini.pc Fn.__libc_exit_fini.code 8 + 2 = place___libc_exit_fini.pc Fn.__libc_exit_fini.code 9 := rfl
  rw [ret]
  simp only [CFG.Cont.eval, Option.map_some, lastPushed]
  apply namedCall
  rw [Values.getElem_select]
  change (_ : Vector Value 63)[60] = _
  simp (disch := decide) only [Vector.getElem_push_eq, Vector.getElem_push_lt]

private theorem describeMain {args : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (P : CFG.Values Value Reg.count → Prop) (h : P args) :
    ∃ a, Thread.Outcome.ofOption (Thread.enterFn image "main" args m stack) =
      .ofOption (Thread.enterFn image "main" a m stack) ∧ P a := ⟨args,rfl,h⟩

set_option maxHeartbeats 800000 in
theorem mainCallback_registers (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (writable : Writable image.code m (v[4].get 64 - 8) 8)
    (target : v[12].get 64 = link "main") :
    let start : Thread KernelData := ⟨"libc_start_main_stage2", 1, 0, ⟨v, Fn.libc_start_main_stage2.b1 place_libc_start_main_stage2, m⟩, stack⟩
    let ret := place_libc_start_main_stage2.pc Fn.libc_start_main_stage2.code 15
    ∃ args, start.blockStep image = .ofOption (Thread.enterFn image "main" args
      (memStore m (v[4].get 64 - 8) ret) (.call "libc_start_main_stage2" 2 (some ⟨64, ret⟩) :: stack)) ∧
      args[4] = ⟨64, v[4].get 64 - 8⟩ ∧
      args[7] = ⟨64,((v[3].get 64).setWidth 32).setWidth 64⟩ ∧ args[6] = ⟨64,v[5].get 64⟩ ∧
      args[2] = ⟨64,v[13].get 64⟩ ∧ args[39] = v[39] ∧ args[48] = v[48] ∧
      args[50] = v[50] ∧ args[51] = v[51] ∧ args[22]=v[22] ∧ args[53]=v[53] := by
  have hf : image.func "libc_start_main_stage2" = some (Fn.libc_start_main_stage2.ir place_libc_start_main_stage2) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.libc_start_main_stage2.fn, place_libc_start_main_stage2⟩)
      (i := entries.findIdx (fun e => e.fn.name == "libc_start_main_stage2")) rfl
  have low : (link "main").toNat < Memory.userLimit := by decide +kernel
  dsimp only
  rw [Thread.blockStep_enter hf, Fn.libc_start_main_stage2.b1_eval]
  simp only [writable, target, low, and_self, ↓reduceIte]
  have key : (dialect (σ := KernelData) image.code).key ⟨64, link "main"⟩ =
        (place_libc_start_main_stage2.sym "main").toNat := rfl
  simp only [key, functionEdges, List.map_cons, List.map_nil, List.lookup, beq_self_eq_true, CFG.Edge.eval]
  rw [Thread.transfer_call_fn_of (hk := rfl)]
  simp only [CFG.Cont.eval, Option.map_some, lastPushed]
  apply describeMain (fun a => a[4] = ⟨64,v[4].get 64-8⟩ ∧
    a[7] = ⟨64,((v[3].get 64).setWidth 32).setWidth 64⟩ ∧ a[6] = ⟨64,v[5].get 64⟩ ∧
    a[2] = ⟨64,v[13].get 64⟩ ∧ a[39]=v[39] ∧ a[48]=v[48] ∧ a[50]=v[50] ∧ a[51]=v[51] ∧ a[22]=v[22] ∧ a[53]=v[53])
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [Values.getElem_select]
  · change (_ : Vector Value 65)[62] = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
  · change (_ : Vector Value 65)[55] = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
  · change (_ : Vector Value 65)[59] = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
  · change (_ : Vector Value 65)[57] = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
  · change (_ : Vector Value 65)[39] = _
    simp (disch := decide) only [Vector.getElem_push_lt]
  · change (_ : Vector Value 65)[48] = _
    simp (disch := decide) only [Vector.getElem_push_lt]
  · change (_ : Vector Value 65)[50] = _
    simp (disch := decide) only [Vector.getElem_push_lt]
  · change (_ : Vector Value 65)[51] = _
    simp (disch := decide) only [Vector.getElem_push_lt]
  · change (_ : Vector Value 65)[22] = _
    simp (disch := decide) only [Vector.getElem_push_lt]
  · change (_ : Vector Value 65)[53] = _
    simp (disch := decide) only [Vector.getElem_push_lt]

theorem mainCallback_arguments (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (writable : Writable image.code m (v[4].get 64 - 8) 8)
    (target : v[12].get 64 = link "main") :
    let start : Thread KernelData := ⟨"libc_start_main_stage2", 1, 0, ⟨v, Fn.libc_start_main_stage2.b1 place_libc_start_main_stage2, m⟩, stack⟩
    let ret := place_libc_start_main_stage2.pc Fn.libc_start_main_stage2.code 15
    ∃ args, start.blockStep image = .ofOption (Thread.enterFn image "main" args
      (memStore m (v[4].get 64 - 8) ret) (.call "libc_start_main_stage2" 2 (some ⟨64, ret⟩) :: stack)) ∧
      args[4] = ⟨64, v[4].get 64 - 8⟩ ∧
      args[7] = ⟨64,((v[3].get 64).setWidth 32).setWidth 64⟩ ∧ args[6] = ⟨64,v[5].get 64⟩ ∧
      args[2] = ⟨64,v[13].get 64⟩ ∧ args[39] = v[39] ∧ args[48] = v[48] ∧
      args[50] = v[50] ∧ args[51] = v[51] := by
  obtain ⟨a,step,sp,n,argv,env,mx,sw,tw,cw,_,_⟩ := mainCallback_registers v m stack writable target
  exact ⟨a,step,sp,n,argv,env,mx,sw,tw,cw⟩

theorem mainCallback_step (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (writable : Writable image.code m (v[4].get 64 - 8) 8)
    (target : v[12].get 64 = link "main") :
    let start : Thread KernelData := ⟨"libc_start_main_stage2", 1, 0, ⟨v, Fn.libc_start_main_stage2.b1 place_libc_start_main_stage2, m⟩, stack⟩
    let ret := place_libc_start_main_stage2.pc Fn.libc_start_main_stage2.code 15
    ∃ args, start.blockStep image = .ofOption (Thread.enterFn image "main" args
      (memStore m (v[4].get 64 - 8) ret) (.call "libc_start_main_stage2" 2 (some ⟨64, ret⟩) :: stack)) ∧
      args[4] = ⟨64, v[4].get 64 - 8⟩ := by
  obtain ⟨args, step, rsp, _⟩ := mainCallback_arguments v m stack writable target
  exact ⟨args, step, rsp⟩

end ProvableZdr.Llama2c.Registry
