import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfCopy
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfReturn
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=base c
  stream : word v 3=word c.args 7
  r12 : word v 12=copy c
  r13 : word v 13=args c
  r14 : word v 14=types c
  ctrl : savedControls v=savedControls c.args

theorem CoreChild.live {c inner f o} (call : CoreChild c inner f) (abi : inner.Returns o) : Live c o.values := by
  have k := abi.2.2
  refine ⟨?_,k.1.trans call.bx,k.2.2.1.trans call.r12,k.2.2.2.1.trans call.r13,k.2.2.2.2.1.trans call.r14,k.2.2.2.2.2.2.trans call.ctrl⟩
  rw [abi.2.1,call.sp]; unfold coreSlot; bv_omega

theorem dryResult {c m v} (r : Live c v) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.vfprintf.b2 v m s).blockStep image=.next
      (if ((word v 0).setWidth 32).msb then block 26 Fn.vfprintf.b26 w m s else block 3 Fn.vfprintf.b3 w m s) ∧ Live c w := by
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b2_eval]
  simp only [BitVec.and_self,Refine.testFlags_SF]
  by_cases neg : ((word v 0).setWidth 32).msb=true
  all_goals
    unfold word at neg ⊢
    simp only [neg,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.vfprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩⟩

theorem unlocked {c m v} (r : Live c v) (s : List (Frame KernelData))
    (rd : Readable m (word c.args 7+140) 4) (lock : field m (word c.args 7) 140 32= -1) :
    ∃ w, (block 3 Fn.vfprintf.b3 v m s).blockStep image=.next (block 4 Fn.vfprintf.b4 w m s) ∧ Live c w ∧ word w 5=0 := by
  have ptr : Value.get 64 v[3]=word c.args 7 := r.stream
  change memLoad m (word c.args 7+140) 32= -1 at lock
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b3_eval,ptr,ite_eq_left rd,lock]
  exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,rfl⟩

abbrev stream (c : Call) := word c.args 7
abbrev errSlot (c : Call) := base c+12
abbrev oldError (c : Call) (m : KernelData) := memLoad m (stream c) 32 &&& 32
abbrev cleared (c : Call) (m : KernelData) := memStore m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)
abbrev flagsSaved (c : Call) (m : KernelData) := memStore (cleared c m) (errSlot c) (oldError c m)

theorem saveError {c m v} (r : Live c v) (bp : word v 5=0) (file : FileAccess m (stream c))
    (write : Writable code m (errSlot c) 4) (s : List (Frame KernelData)) :
    ∃ w, (block 4 Fn.vfprintf.b4 v m s).blockStep image=.next
      (if field m (stream c) 96 64=0 then block 5 Fn.vfprintf.b5 w (flagsSaved c m) s
       else block 17 Fn.vfprintf.b17 w (flagsSaved c m) s) ∧ Live c w ∧ word w 5=0 := by
  have ptr : Value.get 64 v[3]=stream c := r.stream
  have sp : Value.get 64 v[4]=base c := r.sp
  have flags : Readable m (stream c) 4 := file.read.sub (Nat.le_refl _) (by omega)
  have store : Writable code m (stream c) 4 := file.write.sub (Nat.le_refl _) (by omega)
  have size : Readable m (stream c+96) 8 := file.readAt 96 8 (by decide) (by decide)
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b4_eval]; dsimp only
  simp only [ptr,sp,image_code,writable_memStore_iff,ite_eq_left flags,ite_eq_left size,ite_eq_left store]
  erw [ite_eq_left write]
  simp only [cmpSpec_ZF,beq_iff_eq,Bool.not_eq_true']
  change ∃ w, Thread.transfer _ _ _ _ (if (memLoad m (stream c+96) 64 == 0)=false then _ else _)=
    .next (if memLoad m (stream c+96) 64=0 then block 5 Fn.vfprintf.b5 w (flagsSaved c m) s else block 17 Fn.vfprintf.b17 w (flagsSaved c m) s) ∧ Live c w ∧ word w 5=0
  simp only [beq_eq_false_iff_ne]
  by_cases empty : memLoad m (stream c+96) 64=0
  · simp only [empty,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.vfprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp⟩
  · simp only [ite_eq_left empty,ite_eq_right empty,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.vfprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
