import ProvableZdr.Llama2c.BuildTokenizer.BuildContract
import ProvableZdr.Llama2c.Main.Argv.Entry
import ProvableZdr.Llama2c.Calls.HeapHere

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls

/-- Physical facts at main's tokenizer site after build_transformer has
    returned. The window is anchored at main's original return word. -/
structure MainHeap (caller : Call) (v : Regs) (m : KernelData) (E : HeapEnv) (H : HeapState) (tp : BitVec 64)
    (keep : List Range) (below above : Nat) : Prop where
  heap : HeapHere E H tp keep m caller.rsp below above
  stack : word v 4=Llama2c.Main.Argv.sp caller
  depth : 2080≤below
  top : 8≤above
  align : caller.rsp.toNat%16=8
  fs : word v 53=tp
  df : v[22].get 1=0
  code : E.code=Img.code
  errno : Outside caller.rsp below above (errnoAddr tp) 4
  retained : ∀ x∈keep, NumDisjoint x (caller.rsp-2080,stackScratch)

/-- Main's CALL at 0x40121b seen from the callee. Only the pushed return word
    differs from main's memory `m`; the row states this as a byte frame, so it
    holds at the physical entry as well as after a lifted store. -/
structure EntryArgs (v : Regs) (m : KernelData) (c : Call) : Prop where
  obj : word c.args 7=word v 4+368
  path : word c.args 6=memLoad m (word v 4+16) 64
  stack : c.rsp=word v 4-8
  kept : KeptBytes m c.mem [(word v 4-8,64/8)]
  ret : memLoad c.mem (word v 4-8) 64=Llama2c.Main.LegPlans.Site.tokenizer.pc
  transformer : word c.args 3=word v 3
  tokenizer : word c.args 5=word v 4+368
  steps : word c.args 12=word v 12
  seed : word c.args 13=word v 13
  packed : word c.args 14=word v 14
  controls : savedControls c.args=savedControls v
  df : c.args[22]=v[22]

/-- The builder's arguments at its entry, with the vocabulary size in EDX. -/
def Entered (v : Regs) (m : KernelData) (c : Call) : Prop := EntryArgs v m c ∧ (word c.args 2).setWidth 32=32000

private theorem shift {c : Call} {R : BitVec 64} (sp : c.rsp=R-976) (i : Nat) :
    c.rsp-BitVec.ofNat 64 i=R-BitVec.ofNat 64 (976+i) := by rw [sp,BitVec.ofNat_add]; bv_omega

theorem mainEntryRoom {caller v m E H tp keep below above c}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c) :
    Allocation.table.room c := by
  obtain ⟨args,count⟩ := passed
  have base : c.rsp=caller.rsp-976 := by rw [args.stack,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have after := g.heap.window.of_space args.kept.space
  have low := g.depth
  have top := g.top
  have place (i : Fin 11) : StackWords.slot c i=caller.rsp-BitVec.ofNat 64 (976+8*i.val) := shift base _
  have slots : StackWords.Room 10 c := by
    refine ⟨fun i => place i ▸ after.readAt (by have := i.isLt; omega) (by omega),?_,?_⟩
    · intro i _; rw [place]; exact after.writeAt (by have := i.isLt; omega) (by omega)
    · intro i j ne; rw [place,place]
      have different : i.val≠j.val := fun he => ne (Fin.ext he)
      exact after.apartAt (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega) (by omega) (by omega)
  have object : word c.args 7+24=caller.rsp-576 := by rw [args.obj,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  exact ⟨slots,count,object ▸ after.writeAt (by omega : 576≤below) (by decide)⟩

/-- The guard from main, six saved words, vocabulary-size field, and the
    nested malloc guard all lie within the same main stack window. -/
theorem mainFirstFrame {caller v m E H tp keep below above c}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c) :
    ∃ W, KeptBytes m (firstMem c) W ∧ ∀ x∈W, InWindow caller.rsp below 0 x := by
  obtain ⟨args,_⟩ := passed
  have base : c.rsp=caller.rsp-976 := by rw [args.stack,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have object : word c.args 7+24=caller.rsp-576 := by rw [args.obj,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have low := g.depth
  have enter := args.kept
  have saved := enter.trans (StackWords.save_kept c (savedWords c) c.mem)
  have number := saved.trans (KeptBytes.store _ (word c.args 7+24) (32000#32))
  refine ⟨_,number.trans (KeptBytes.store (countMem c) (c.rsp-80) (0x40420f#64)),?_⟩
  intro x hx
  rcases List.mem_append.mp hx with old | guard
  · rcases List.mem_append.mp old with prev | field
    · rcases List.mem_append.mp prev with call | saves
      · obtain rfl := List.mem_singleton.mp call
        exact ⟨976,by omega,by change 8≤976+0; decide,args.stack ▸ base⟩
      · obtain ⟨⟨i,n⟩,_,rfl⟩ := List.mem_map.mp saves
        exact ⟨976+8*i.val,by have := i.isLt; omega,by change 8≤_; omega,shift base _⟩
    · obtain rfl := List.mem_singleton.mp field; exact ⟨576,by omega,by change 4≤576+0; decide,object⟩
  · obtain rfl := List.mem_singleton.mp guard; exact ⟨1056,by omega,by change 8≤1056+0; decide,shift base 80⟩

theorem mainFirstHeap {caller v m E H tp keep below above c}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c) :
    HeapHere E H tp keep (firstMem c) caller.rsp below above := by
  obtain ⟨_,frame,inside⟩ := mainFirstFrame g passed
  apply g.heap.kept frame
  intro x hx
  obtain ⟨k,low,fit,addr⟩ := inside x hx
  exact ⟨k,low,by omega,addr⟩

/-- This is the actual public malloc precondition used by `Build.Ready.allocate`
    at its first edge. The caller supplies no malloc-site precondition. -/
theorem mainTableMalloc {caller v m E H tp keep below above c w}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c)
    (arg : Allocation.table.args c w)
    /- R35 room/auxv at tokenizer vocabulary table malloc. -/
    (tableRoom : DataRoom (firstMem c) H (Budget.need 256000)) : let d := Allocation.table.call c w
      allocSpec.pre (⟨d,E,H,tp,keep⟩ : HeapCall) w d.mem := by
  have here := mainFirstHeap g passed
  have slots := mainEntryRoom g passed
  obtain ⟨args,_⟩ := passed
  let d := Allocation.table.call c w
  have sp : d.rsp=caller.rsp-1056 := by change word w 4=_; rw [arg.sp,args.stack,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have wr : Writable Img.code (countMem c) (c.rsp-80) 8 := by
    change Writable Img.code (memStore _ _ _) _ _; rw [writable_memStore_iff]
    exact (StackWords.save_kept c (savedWords c) c.mem).writable (slots.1.write 10 (by decide))
  have guard : d.ret=0x40420f := by
    change memLoad (firstMem c) (word w 4) 64=_; rw [arg.sp]; exact memLoad_memStore_kernel Img.code (countMem c) _ (by decide) (by decide) _ wr
  have limit := g.depth
  have low := here.window.low
  have top := g.top
  have ret : d.Returnable := ⟨sp ▸ here.window.readAt (by omega : 1056≤below) (by omega),guard ▸ (by decide : (0x40420f#64).toNat<Memory.userLimit)⟩
  have align : d.rsp.toNat%16=8 := by rw [sp,show (caller.rsp-1056).toNat=caller.rsp.toNat-1056 from here.window.at_ (by omega : 1056≤below)]; have := g.align; omega
  have fs : word w 53=tp := (congrArg Prod.fst (arg.controls.trans args.controls)).trans g.fs
  have paid : DataRoom (firstMem c) H (Budget.need (word w 7).toNat) := by
    rw [arg.bytes]; exact tableRoom
  exact ⟨here.pre g.code (d:=d) rfl sp (by change 1056+1024≤below; omega) top ret fs
    (arg.df.trans args.df ▸ g.df) align g.errno (fun _ eq _ => Option.some.inj eq ▸ paid) g.retained,heapReplyRule _⟩

/-- A lifted CALL gives the entry frame, given main's writable return slot. -/
theorem EntryArgs.ofArguments {caller v m E H tp keep below above c}
    (g : MainHeap caller v m E H tp keep below above) (passed : Llama2c.Main.LegPlans.Arguments .tokenizer v m c) :
    Entered v m c := by
  obtain ⟨a,count⟩ := passed
  have base : word v 4-8=caller.rsp-976 := by rw [g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have low := g.depth
  have top := g.top
  refine ⟨⟨a.obj,a.path,a.stack,a.store ▸ KeptBytes.store m (word v 4-8) Llama2c.Main.LegPlans.Site.tokenizer.pc,?_,
    a.transformer,a.tokenizer,a.steps,a.seed,a.packed,a.controls,a.df⟩,by rw [count]; rfl⟩
  rw [a.store,base]
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _
    (g.heap.window.writeAt (by omega : 976≤below) (by decide))

end ProvableZdr.Llama2c.BuildTokenizer.Build
