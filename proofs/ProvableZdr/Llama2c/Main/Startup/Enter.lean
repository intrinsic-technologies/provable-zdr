import ProvableZdr.Llama2c.Main.Startup.Frame
import ProvableZdr.Llama2c.Main.Startup.Headers
import ProvableZdr.Llama2c.Main.Startup.Tables
import ProvableZdr.Llama2c.Registry.StartupBounds
import ProvableZdr.Llama2c.Launch.Startup

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Spec.Llama2c

noncomputable abbrev syms := InitLibcSyms.of Registry.libcPlacement
abbrev entryWrites (raw : BitVec 64) : List Range := [(raw-8,8),(raw-16,8),(raw-24,8),(raw-32,8),(raw-40,8)]

private theorem cString {m p bs} (h : CString m p bs) : CStringAt m p bs := by
  refine ⟨h.2.1,?_,?_⟩
  · intro i hi
    refine ⟨fun z => h.1 (z ▸ List.getElem_mem hi),?_⟩
    have byte := h.2.2 i (by simp; omega)
    rw [byte,List.getElem_append_left hi]
    change bs[i].toBitVec=BitVec.ofNat 8 bs[i].toBitVec.toNat
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · have byte := h.2.2 bs.length (by simp)
    simpa using byte

/-- The machine preconditions common to all the init_libc paths, at the
    activation reached from the actual frozen entry point. -/
structure Input (s : KernelState) (c : InitLibcCall) : Prop where
  memory : KeptBytes s.external c.mem (entryWrites (Boot.initialRsp s))
  stack : Musl.Fmt.Region c.mem (Boot.initialRsp s-65536) 65536
  injective : AllInjective c.mem
  high : 0x415de8+65536≤(Boot.initialRsp s).toNat
  rsp : c.rsp=Boot.initialRsp s-40
  aligned : (c.rsp+8).toNat%16=0
  ret : Readable c.mem c.rsp 8 ∧ memLoad c.mem c.rsp 64=initPC
  fp : FPKept (regsOf s) c.args
  df : c.args[22].get 1=0
  wide : ∀ i : Fin Reg.count, i∈[3,5,12,13,14,15] → c.args[i]=⟨64,c.args[i].get 64⟩
  mainArgs : word c.args 12=Img.link "main" ∧ word c.args 5=12 ∧ word c.args 3=Boot.initialRsp s+8
  envp : c.envp=Startup.envp (Boot.initialRsp s)
  envs : c.envs=[]
  name : c.name=releaseArgv.getD 0 [] ∧ c.pn≠0 ∧ CStringAt c.mem c.pn c.name
  argv : ∃ ptr, Argv.LaunchArgs c.mem (Boot.initialRsp s) ptr ∧ c.pn=ptr 0
  tables : Tables c.mem (Boot.initialRsp s) c.aux
  headers : c.phdrs=phdrs ∧ HeaderData c.mem

structure AtInit (s : KernelState) (tid : Tid) (t u : Thread KernelData) (c : InitLibcCall) : Prop where
  agrees : Agrees Img.instrs.lifting (launchThread Img.image s tid (some t))
  running : Running (launchThread Img.image s tid (some t)) tid t
  start : Thread.enterFn Img.image "_start" (argsOf (Machine.ThreadContext.capture s)) s.external []=some t
  path : ScopedLe Img.image Boot.prefixNames 22 t u
  target : Thread.enterFn Img.image "__init_libc" c.args c.mem (initFrames Boot.frames)=some u
  input : Input s c

theorem AtInit.steps {s tid t u c} (h : AtInit s tid t u c) : StepsLe Img.image 22 t u := h.path.steps

/-- Follow _start, _start_c and the prologue of __libc_start_main. The
    returned input describes the actual __init_libc frame and its tables. -/
theorem fromLaunch {s tid launch input}
    (h : Launch.Startup elfBytes s tid launch input) :
    ∃ (t u : Thread KernelData) (c : InitLibcCall), AtInit s tid t u c := by
  obtain ⟨t,v,b,boot⟩ := Boot.fromLaunch h
  obtain ⟨ptr,args⟩ := boot.strings
  obtain ⟨a,tbl⟩ := tablesAtLaunch h
  let raw := Boot.initialRsp s
  let c : Call := ⟨v,Boot.pushed s⟩
  have sp : c.rsp=raw-8 := boot.args.rsp
  have win := room sp boot.high boot.aligned boot.stack
  obtain ⟨w,reached,abi⟩ := enterInit c raw ptr boot.args win args boot.injective Boot.frames
  let lib : InitLibcCall := ⟨w,called c,[],a,releaseArgv.getD 0 [],phdrs⟩
  let u : Thread KernelData := ⟨"__init_libc",0,0,⟨w,Img.Fn.__init_libc.b0 Img.place___init_libc,called c⟩,initFrames Boot.frames⟩
  have target : Thread.enterFn Img.image "__init_libc" w (called c) (initFrames Boot.frames)=some u := by
    rw [Thread.enterFn_of_func initFn,Thread.enter_of_func initFn]; rfl
  rw [target] at reached
  have entered := boot.target
  rw [Thread.enterFn_of_func libcFn,Thread.enter_of_func libcFn] at entered
  have toB : b=libcBlock v c.mem Boot.frames := Option.some.inj entered.symm
  have steps := ScopedLe.block (names:=Boot.prefixNames) libcFn reached
    (by decide : max 1 (Img.Fn.__libc_start_main.counts 0).length≤10) (by change "__libc_start_main"∈Boot.prefixNames; decide)
  have frame := (KeptBytes.store s.external (raw-8) Boot.pc).trans (callFrame c)
  have memory : KeptBytes s.external lib.mem (entryWrites raw) := by
    have slots (i : Nat) : slot c i=raw-BitVec.ofNat 64 (8+8*i) := by unfold slot; rw [sp,BitVec.ofNat_add]; bv_omega
    have fr : KeptBytes s.external (called c) ([(raw-8,8)]++writes c) := frame
    simp only [writes,pushes,slots,List.cons_append,List.nil_append] at fr
    exact fr
  have lower := boot.high
  change 0x415de8+65536≤raw.toNat at lower
  have addr : lib.rsp=raw-40 := by change word w 4=raw-40; rw [abi.rsp,slot,sp]; bv_omega
  have below : ∀ r∈entryWrites raw, r.1.toNat+r.2≤raw.toNat := by
    intro r hr
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> change (_ : BitVec 64).toNat+8≤_ <;> bv_omega
  have inj := (Mallocng.rodataAtLaunch h.loaded).inj
  have tables := tbl.afterWrites inj memory below
  have endRaw : raw.toNat+464≤Memory.userLimit := tbl.range
  have headers := (headersAtLaunch h.loaded).afterWrites inj memory (fun r hr => by
    refine ⟨?_,Nat.le_trans (below r hr) (by omega)⟩
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> change _≤(_ : BitVec 64).toNat <;> bv_omega)
  have args' := args.afterWrites boot.injective (callFrame c) win.below
  have name := args'.strings 0
  have nz : ptr 0≠0 := by intro z; have lb := name.1; rw [z] at lb; change raw.toNat≤0 at lb; omega
  have slotAddr : raw-65536+BitVec.ofNat 64 65496=raw-40 := by bv_omega
  have rd := (callFrame c).readable (boot.stack.readAt 65496 8 (by decide) (by decide))
  have ro : memLoad lib.mem lib.rsp 64=initPC := by
    change memLoad (called c) (word w 4) 64=initPC; rw [abi.rsp]
    exact memLoad_memStore_kernel Img.code (save3 c) _ (by decide) (by decide) _
      ((savedFrame c).writable (win.slotWrite 4 (by decide) (by decide)))
  have aligned := boot.aligned
  have highRegs := boot.highRegs.trans abi.highRegs
  have pn : lib.pn=ptr 0 := abi.nameArg
  have fromB : ScopedLe Img.image Boot.prefixNames 10 b u := by rw [toB]; exact steps
  refine ⟨t,u,lib,boot.agrees,boot.running,boot.start,boot.path.trans fromB,target,
    memory,?_,inj.of_space memory.space,lower,addr,?_,⟨?_,ro⟩,boot.fp.trans abi.fp,?_,?_,⟨abi.main,abi.argc,abi.argv⟩,abi.envp,rfl,
    ⟨rfl,by rw [pn]; exact nz,by rw [pn]; exact cString name.2.1⟩,⟨ptr,args',abi.nameArg⟩,tables,rfl,headers⟩
  · exact (((boot.stack.store _ _).store _ _).store _ _).store _ _
  · change raw.toNat%16=0 at aligned; rw [addr]; bv_omega
  · rw [addr,←slotAddr]; exact rd
  · rw [show lib.args[22]=v[22] from abi.df,boot.df,regsOf_get]
    exact (Launch.Safety.controls h).2.2
  · intro i hi
    rcases List.mem_append.mp (show i∈([3,5,12]++[13,14,15] : List (Fin Reg.count)) from hi) with small|large
    · exact abi.wide i small
    · change w[i]=⟨64,w[i].get 64⟩
      rw [highRegs i large]
      change (regsOf s)[i.val]=⟨64,(regsOf s)[i.val].get 64⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at large
      rcases large with (e|e|e) <;> subst i <;> rw [regsOf_get] <;> rfl

end ProvableZdr.Llama2c.Main.Startup
