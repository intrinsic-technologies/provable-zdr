import ProvableZdr.Llama2c.Main.Argv.Stack
import ProvableZdr.Llama2c.Main.ScopedSteps
import ProvableZdr.Llama2c.Img.Evals7
import ProvableZdr.Llama2c.Img.Evals8
import ProvableZdr.Llama2c.Img.Launch
import ProvableZdr.Llama2c.Launch.Startup

namespace ProvableZdr.Llama2c.Main.Boot
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 16000

private theorem startFn : Img.image.func "_start"=some (Img.Fn._start.ir Img.place__start) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn._start.fn,Img.place__start⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="_start")) rfl
private theorem cFn : Img.image.func "_start_c"=some (Img.Fn._start_c.ir Img.place__start_c) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn._start_c.fn,Img.place__start_c⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="_start_c")) rfl
private theorem libcFn : Img.image.func "__libc_start_main"=some (Img.Fn.__libc_start_main.ir Img.place___libc_start_main) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.__libc_start_main.fn,Img.place___libc_start_main⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="__libc_start_main")) rfl

abbrev pc : BitVec 64 := 0x401434
abbrev frames : List (Frame KernelData) := [.call "_start" 1 (some ⟨64,pc⟩)]
private abbrev block (name : Sym) (b : Body KernelData) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    Thread KernelData := ⟨name,0,0,⟨v,b,m⟩,st⟩

private theorem mask {p : BitVec 64} (aligned : p.toNat%16=0) : p &&& 0xfffffffffffffff0=p := by
  have low : p &&& 15=0 := by
    apply BitVec.eq_of_toNat_eq
    change p.toNat &&& (2^4-1)=0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have whole := @BitVec.and_or_distrib_left 64 p 0xfffffffffffffff0 15
  rw [show (0xfffffffffffffff0 : BitVec 64) ||| 15=BitVec.allOnes 64 by decide,BitVec.and_allOnes,low] at whole
  exact (whole.trans BitVec.or_zero).symm

private abbrev highSaved (v w : Regs) := VM.RegistersPreserved [13,14,15] v w

local macro "keep_high" : tactic => `(tactic| (
  intro i member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (e|e|e) <;> subst i <;> rfl))

private theorem crtCall (v : Regs) (m : KernelData) (raw : BitVec 64)
    (stack : word v 4=raw) (aligned : raw.toNat%16=0) (slot : Writable Img.code m (raw-8) 8) :
    ∃ w, (block "_start" (Img.Fn._start.b0 Img.place__start) v m []).blockStep Img.image=
      .next (block "_start_c" (Img.Fn._start_c.b0 Img.place__start_c) w (memStore m (raw-8) pc) frames) ∧
      word w 7=raw ∧ word w 4=raw-8 ∧ FPKept v w ∧ w[22]=v[22] ∧ highSaved v w := by
  change v[4].get 64=raw at stack
  have ret : Img.place__start.pc Img.Fn._start.code 5=pc := by decide +kernel
  unfold block
  rw [Thread.blockStep_enter startFn,Img.Fn._start.b0_eval,stack,mask aligned]
  dsimp only
  change Writable Img.image.code m (raw-8) 8 at slot
  rw [ite_eq_left slot,ret,
    Thread.transfer_call_fn,Thread.enterFn_of_func cFn,Thread.enter_of_func cFn]
  exact ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,by keep_high⟩

structure Arguments (raw : BitVec 64) (v : Regs) : Prop where
  main : word v 7=Img.link "main"
  argc : word v 6=12
  argv : word v 2=raw+8
  init : word v 1=Img.link "_init"
  fini : word v 8=Img.link "_fini"
  ldso : word v 9=0
  rsp : word v 4=raw-8

private theorem tail (v : Regs) (m : KernelData) (raw : BitVec 64) (sp : word v 4=raw-8)
    (arg : word v 7=raw) (read : Readable m raw 4) (argc : memLoad m raw 32=12) :
    ∃ w, (block "_start_c" (Img.Fn._start_c.b0 Img.place__start_c) v m frames).blockStep Img.image=
      .next (block "__libc_start_main" (Img.Fn.__libc_start_main.b0 Img.place___libc_start_main) w m frames) ∧
      Arguments raw w ∧ FPKept v w ∧ w[22]=v[22] ∧ highSaved v w := by
  change v[7].get 64=raw at arg
  unfold block
  rw [Thread.blockStep_enter cFn,Img.Fn._start_c.b0_eval,arg,ite_eq_left read,argc,Thread.transfer_jump_fn,
    Thread.enterFn_of_func libcFn,Thread.enter_of_func libcFn]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,sp⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,by keep_high⟩

abbrev initialRsp (s : KernelState) := (Machine.ThreadContext.capture s).get .rsp
abbrev pushed (s : KernelState) := memStore s.external (initialRsp s-8) pc

/-- Functions containing the 22 instructions up to the initializer call. -/
def prefixNames : List Sym := ["_start","_start_c","__libc_start_main"]

structure Entry (s : KernelState) (tid : Tid) (t : Thread KernelData) (v : Regs) (u : Thread KernelData) : Prop where
  start : Thread.enterFn Img.image "_start" (argsOf (Machine.ThreadContext.capture s)) s.external []=some t
  agrees : Agrees Img.instrs.lifting (launchThread Img.image s tid (some t))
  running : Running (launchThread Img.image s tid (some t)) tid t
  path : ScopedLe Img.image prefixNames 12 t u
  target : Thread.enterFn Img.image "__libc_start_main" v (pushed s) frames=some u
  args : Arguments (initialRsp s) v
  fp : FPKept (regsOf s) v
  controls : Temperature.Controls v
  df : v[22]=(regsOf s)[22]
  highRegs : VM.RegistersPreserved [13,14,15] (regsOf s) v
  returnPC : memLoad (pushed s) (initialRsp s-8) 64=pc
  strings : ∃ ptr, Argv.LaunchArgs (pushed s) (initialRsp s) ptr
  literals : Argv.Literals (pushed s)
  injective : AllInjective (pushed s)
  high : 0x415de8+65536≤(initialRsp s).toNat
  aligned : (initialRsp s).toNat%16=0
  stack : Musl.Fmt.Region (pushed s) (initialRsp s-65536) 65536

theorem Entry.steps {s tid t v u} (h : Entry s tid t v u) : StepsLe Img.image 12 t u := h.path.steps

/-- From the VM thread agreeing with the initial Linux task to the frozen
    musl entry in twelve instructions. The only write is the return PC at
    the top of the original 64 KiB stack reservation. -/
theorem fromLaunch {s tid launch input}
    (h : Launch.Startup elfBytes s tid launch input) :
    ∃ (t : Thread KernelData) (v : Regs) (u : Thread KernelData), Entry s tid t v u := by
  let raw := (Machine.ThreadContext.capture s).get .rsp
  let v := argsOf (Machine.ThreadContext.capture s)
  let k := memStore s.external (raw-8) pc
  obtain ⟨t,ent,ag,live⟩ := Img.launch_agrees h.loaded
  have reg : v=regsOf s := by
    apply Vector.ext
    intro i hi
    simp only [v,argsOf_get,Reg.ofContext_capture,regsOf_get]
  have sp : word v 4=raw := argsOf_get64 _ 4 (by decide)
  obtain ⟨high,aligned,room⟩ := Argv.stackAtLaunch h
  change 0x415de8+65536≤raw.toNat at high
  have slotAddr : raw-65536+BitVec.ofNat 64 65528=raw-8 := by bv_omega
  have slot : Writable Img.code s.external (raw-8) 8 := slotAddr ▸ room.writeAt 65528 8 (by decide) (by decide)
  obtain ⟨w,first,argC,spC,fpC,dfC,savedC⟩ := crtCall v s.external raw sp aligned slot
  obtain ⟨_,rd,argc⟩ := argc32_loadedWith h.loaded (fun _ read => elf_static read)
  have count : max 1 input.argv.length=12 := by rw [h.argv]; decide
  rw [count] at argc
  let fr := KeptBytes.store s.external (raw-8) pc
  have address : (raw-8).toNat+8=raw.toNat := by bv_omega
  have inj := (Mallocng.rodataAtLaunch h.loaded).inj
  have past : memLoad k raw 32=12 := (fr.load_disj (n:=32) (a:=raw) inj rd.1 (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨slot.1,Or.inr (Nat.le_of_eq address)⟩)).trans argc
  obtain ⟨z,second,argv,fpZ,dfZ,savedZ⟩ := tail w k raw spC argC (fr.readable rd) past
  have enter : t=block "_start" (Img.Fn._start.b0 Img.place__start) v s.external [] := by
    rw [Thread.enterFn_of_func startFn,Thread.enter_of_func startFn] at ent
    exact Option.some.inj ent.symm
  obtain ⟨ptr,strings⟩ := Argv.launchArgs h
  have fp := fpC.trans fpZ
  have controls : Temperature.Controls v := reg ▸ Temperature.atLaunch h.loaded
  let u := block "__libc_start_main" (Img.Fn.__libc_start_main.b0 Img.place___libc_start_main) z k frames
  have steps : ScopedLe Img.image prefixNames 12 t u := by
    rw [enter]
    exact (ScopedLe.block startFn first (by decide : max 1 (Img.Fn._start.counts 0).length≤5) (by change "_start"∈prefixNames; decide)).trans
      (ScopedLe.block cFn second (by decide : max 1 (Img.Fn._start_c.counts 0).length≤7) (by change "_start_c"∈prefixNames; decide))
  refine ⟨t,z,u,ent,ag,live,steps,?_,argv,reg ▸ fp,controls.ofKept (by rw [fp.mx]) fp.cw fp.sw fp.tw,
    ?_,reg ▸ savedC.trans savedZ,?_,⟨ptr,?_⟩,?_,inj.of_space fr.space,high,aligned,room.store _ _⟩
  · rw [Thread.enterFn_of_func libcFn,Thread.enter_of_func libcFn]; rfl
  · rw [←reg]; exact dfZ.trans dfC
  · exact memLoad_memStore_kernel Img.code s.external _ (by decide) (by decide) _ slot
  · exact strings.afterWrites inj fr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact Nat.le_of_eq address)
  · apply (Argv.literalsAtLaunch h.loaded).afterWrites inj fr
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact ⟨by change 0x415de8≤(raw-8).toNat; omega,slot.1⟩

end ProvableZdr.Llama2c.Main.Boot
