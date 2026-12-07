import ProvableZdr.Llama2c.Musl.Stdio.VfprintfControl

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev restored (c : Call) (m : KernelData) := memStore m (stream c) (memLoad m (stream c) 32 ||| memLoad m (errSlot c) 32)
def status (c : Call) (m : KernelData) (result : BitVec 32) : BitVec 32 :=
  if (memLoad m (stream c) 32 &&& 32)=0 then result else 0xffffffff

/-- The public result depends on the current error bit. The old saved bit
is added back to the FILE flags after that test. -/
theorem sticky {c m v} (r : Live c v) (bp : word v 5=0) (file : FileAccess m (stream c))
    (read : Readable m (errSlot c) 4) (s : List (Frame KernelData)) :
    ∃ w, (block 13 Fn.vfprintf.b13 v m s).blockStep image=.next (block 14 Fn.vfprintf.b14 w (restored c m) s) ∧
      Live c w ∧ word w 15=(status c m ((word v 15).setWidth 32)).setWidth 64 := by
  have ptr : Value.get 64 v[3]=stream c := r.stream
  have sp : Value.get 64 v[4]=base c := r.sp
  have zero : Value.get 64 v[5]=0 := bp
  have rd : Readable m (stream c) 4 := file.read.sub (Nat.le_refl _) (by omega)
  have wr : Writable code m (stream c) 4 := file.write.sub (Nat.le_refl _) (by omega)
  have eq8 (f : BitVec 32) : (f.setWidth 8 &&& 32=0) ↔ (f &&& 32=0) := by
    change (f.setWidth 8 &&& (32 : BitVec 32).setWidth 8=0) ↔ _
    rw [←BitVec.setWidth_and]
    have small : (f &&& 32).toNat≤32 := Nat.and_le_right
    bv_omega
  change Readable m (base c+12) 4 at read
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b13_eval]; dsimp only
  simp only [ptr,sp,zero,image_code,ite_eq_left rd,ite_eq_left read,ite_eq_left wr]
  simp only [testFlags,Option.getD_some]
  refine ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,?_⟩
  change (if (!(((memLoad m (stream c) 32).setWidth 8 &&& 32) == 0))=true then (0xffffffff : BitVec 32) else (word v 15).setWidth 32).setWidth 64 = _
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq8,ite_not,status]

theorem stickyReturn {c m v} (r : Live c v) (bp : word v 5=0) (file : FileAccess m (stream c))
    (read : Readable m (errSlot c) 4) (footer : Footer c (restored c m)) :
    ∃ o, ExecWithin image 18 (block 13 Fn.vfprintf.b13 v m) o ∧ c.Returns o ∧
      word o.values 0=(status c m ((word v 15).setWidth 32)).setWidth 64 ∧ o.store=restored c m := by
  obtain ⟨w,step,live,val⟩ := sticky r bp file read []
  obtain ⟨o,last,abi,ret,store⟩ := finish footer live.sp live.ctrl
  refine ⟨o,(StepsLe.blockAt lookup step (n:=9) (by decide)).exec last,abi,?_,store⟩
  rw [ret,val]; simp

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
