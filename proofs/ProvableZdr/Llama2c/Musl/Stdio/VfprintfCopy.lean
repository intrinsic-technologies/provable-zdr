import ProvableZdr.Llama2c.Musl.Stdio.VfprintfEntry
import ProvableZdr.Llama2c.Img.Evals331

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev source (c : Call) := word c.args 2
abbrev typeWrites (c : Call) : List Range := [(types c,16),(base c+96,8),(base c+80,16)]
abbrev sourceWrites (c : Call) := ranges c (spills c)++typeWrites c
abbrev dryA (c : Call) := memStore (pushed c) (types c) (0 : BitVec 128)
abbrev dryB (c : Call) := memStore (dryA c) (base c+96) (0 : Ptr)
abbrev dryC (c : Call) := memStore (dryB c) (base c+80) (0 : BitVec 128)
abbrev dryD (c : Call) := memStore (dryC c) (copy c) (memLoad c.mem (source c) 128)
abbrev dryE (c : Call) := memStore (dryD c) (base c+56) (memLoad c.mem (source c+16) 64)
abbrev dryMem (c : Call) := memStore (dryE c) (coreSlot c) dryPC

theorem typeFrame (c : Call) : KeptBytes c.mem (dryC c) (sourceWrites c) :=
  (save_kept c (spills c) c.mem).trans (((KeptBytes.store (pushed c) (types c) (0 : BitVec 128)).trans
    (KeptBytes.store (dryA c) (base c+96) (0 : Ptr))).trans (KeptBytes.store (dryB c) (base c+80) (0 : BitVec 128)))

structure DryRoom (c : Call) : Prop where
  room : StackWords.Room 52 c
  alignFirst : (types c).toNat%16=0
  alignSecond : (base c+80).toNat%16=0
  first : Writable code c.mem (types c) 16
  second : Writable code c.mem (base c+80) 16
  copyWrite : Writable code c.mem (copy c) 16
  argsRead : Readable c.mem (source c) 16
  tailRead : Readable c.mem (source c+16) 8
  apart : ∀ w∈sourceWrites c, Apart c.mem (source c) 16 w.1 w.2 ∧ Apart c.mem (source c+16) 8 w.1 w.2
  secondRead : Apart c.mem (source c+16) 8 (copy c) 16

structure CoreChild (c inner : Call) (stream : Ptr) : Prop where
  file : word inner.args 7=stream
  format : word inner.args 6=word c.args 6
  copied : word inner.args 2=copy c
  nlArgs : word inner.args 1=args c
  nlTypes : word inner.args 8=types c
  sp : inner.rsp=coreSlot c
  bx : word inner.args 3=word c.args 7
  r12 : word inner.args 12=copy c
  r13 : word inner.args 13=args c
  r14 : word inner.args 14=types c
  ctrl : savedControls inner.args=savedControls c.args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 950000 in
/-- The first printf_core call receives a null FILE, an exact 24-byte
va_list copy, and the stack addresses of the argument and type tables. -/
theorem dryCall {c v} (h : DryRoom c) (r : Prepared c v) (s : List (Frame KernelData)) :
    ∃ inner, CoreChild c inner 0 ∧ inner.mem=dryMem c ∧
      (block 1 Fn.vfprintf.b1 v (pushed c) s).blockStep image=
        .ofOption (Thread.enterFn image "printf_core" inner.args inner.mem (frame 2 dryPC::s)) := by
  have sp : Value.get 64 v[4]=base c := r.sp
  have ap : Value.get 64 v[2]=source c := r.ap
  have z := r.xmm
  have slot39 : base c+96=slot c (39 : Slot) := by unfold base slot; dsimp; bv_omega
  have slot44 : base c+56=slot c (44 : Slot) := by unfold base slot; dsimp; bv_omega
  have slot52 : coreSlot c=slot c (52 : Slot) := by unfold coreSlot base slot; dsimp; bv_omega
  have fr := save_kept c (spills c) c.mem
  have write96 : Writable code c.mem (base c+96) 8 := slot39 ▸ h.room.write 39 (by decide)
  have write56 : Writable code c.mem (base c+56) 8 := slot44 ▸ h.room.write 44 (by decide)
  have link : Writable code c.mem (coreSlot c) 8 := slot52 ▸ h.room.write 52 (by decide)
  have sourceFirst : memLoad (dryC c) (source c) 128=memLoad c.mem (source c) 128 := (typeFrame c).load h.argsRead.1 (fun w hw => (h.apart w hw).1)
  have next := (typeFrame c).trans (KeptBytes.store (dryC c) (copy c) (memLoad c.mem (source c) 128))
  have sourceLast : memLoad (dryD c) (source c+16) 64=memLoad c.mem (source c+16) 64 := by
    apply next.load h.tailRead.1; intro w hw; rcases List.mem_append.mp hw with l|k
    · exact (h.apart w l).2
    · obtain rfl := List.mem_singleton.mp k; exact h.secondRead
  let rawD := memStore (dryC c) (copy c) (memLoad (dryC c) (source c) 128)
  let rawE := memStore rawD (base c+56) (memLoad rawD (source c+16) 64)
  have eqD : rawD=dryD c := congrArg (memStore (dryC c) (copy c)) sourceFirst
  have eqE : rawE=dryE c := by unfold rawE; rw [eqD,sourceLast]
  have memory : memStore rawE (coreSlot c) dryPC=dryMem c := congrArg (fun k => memStore k (coreSlot c) dryPC) eqE
  have w0 : Writable code (pushed c) (base c+64) 16 ∧ (base c+64).toNat%16=0 := ⟨fr.writable h.first,h.alignFirst⟩
  have w1 : Writable code (pushed c) (base c+96) 8 := fr.writable write96
  have w2 : Writable code (pushed c) (base c+80) 16 ∧ (base c+80).toNat%16=0 := ⟨fr.writable h.second,h.alignSecond⟩
  have w3 : Writable code (pushed c) (base c+40) 16 := fr.writable h.copyWrite
  have w4 : Writable code (pushed c) (base c+56) 8 := fr.writable write56
  have w5 : Writable code (pushed c) (base c-8) 8 := fr.writable link
  have rd := fr.readable h.argsRead
  have rd' := fr.readable h.tailRead
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b1_eval]; dsimp only
  simp only [sp,ap,z,image_code,readable_memStore_iff,writable_memStore_iff,ite_eq_left w0,
    ite_eq_left w1,ite_eq_left w2,ite_eq_left w3,ite_eq_left w4,ite_eq_left w5,ite_eq_left rd,ite_eq_left rd']
  refine ⟨⟨_,memStore rawE (coreSlot c) dryPC⟩,?_,memory,rfl⟩
  exact ⟨r.zero,r.fmt,r.copyPtr,rfl,r.typePtr,rfl,r.stream,r.copyPtr,rfl,r.typePtr,r.ctrl⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
