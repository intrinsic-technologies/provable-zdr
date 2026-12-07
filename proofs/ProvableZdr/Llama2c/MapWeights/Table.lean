import ProvableZdr.Llama2c.MapWeights.MapperSteps
import ProvableZdr.Llama2c.MapWeights.Loops
import ProvableZdr.Llama2c.MapWeights.Cells

namespace ProvableZdr.Llama2c.MapWeights.Family
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights

structure Cursor (f : Family) (v : Regs) (desc map : BitVec 64) (i : Nat) : Prop where
  dest : f.destination v=slot desc i
  q : f.quant v=qAddr map f.weight i
  count : f.count v=BitVec.ofNat 64 f.weight.values
  stride : f.stride v=BitVec.ofNat 64 f.weight.tensorBytes
  limit : f.limit v=slot desc 32

private theorem slotSucc (desc : BitVec 64) (i : Nat) : slot desc (i+1)=slot desc i+16 := by
  simp only [slot,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

private theorem qSucc (f : Family) (map : BitVec 64) (i : Nat) :
    qAddr map f.weight (i+1)=qAddr map f.weight i+BitVec.ofNat 64 f.weight.tensorBytes := by
  simp only [qAddr,Weight.tensor,Nat.succ_mul,BitVec.ofNat_add,BitVec.add_assoc]

private theorem next {f v w desc map i} (cur : Cursor f v desc map i) (after : After f v w) :
    Cursor f w desc map (i+1) :=
  ⟨by rw [after.destination,cur.dest,slotSucc],by rw [after.quant,cur.q,cur.stride,qSucc],
    after.count.trans cur.count,after.stride.trans cur.stride,after.limit.trans cur.limit⟩

private theorem storeEq {f v desc map i} (cur : Cursor f v desc map i) (m : KernelData) :
    f.store v m=pair m desc map f.weight i := by
  simp only [store,cur.dest,cur.q,scaleValue_eq,cur.count,pair,scaleAddr]

private theorem walk (n : Nat) {f : Family} {v m desc map i} (cur : Cursor f v desc map i)
    (wr : Writable Img.image.code m desc 512) (inj : AllInjective m) (old : Descriptors m map desc f.weight i)
    (endAt : i+(n+1)=32) (s : Frames) :
    ∃ w out, MapperSteps (7*(n+1)) (block f.label f.body v m s) (block (f.label+1) f.afterBody w out s) ∧
      Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut f.modified v w := by
  induction n generalizing i v m with
  | zero =>
    have last : i+1=32 := by omega
    obtain ⟨wrq,wrs⟩ := cellRoom wr (by omega : i<32)
    obtain ⟨w,step,after⟩ := one f v m s (cur.dest ▸ wrq) (cur.dest ▸ wrs)
    have stop : f.destination v+16=f.limit v := by rw [cur.dest,←slotSucc,last,cur.limit]
    rw [ite_eq_left stop,storeEq cur] at step
    obtain ⟨done_,kept⟩ := install wr inj (by omega : i<32) old
    exact ⟨w,_,MapperSteps.blockAt lookup step (by cases f <;> decide),last ▸ next cur after,last ▸ done_,kept,after.kept⟩
  | succ n ih =>
    obtain ⟨wrq,wrs⟩ := cellRoom wr (by omega : i<32)
    obtain ⟨w,step,after⟩ := one f v m s (cur.dest ▸ wrq) (cur.dest ▸ wrs)
    have go : f.destination v+16≠f.limit v := by
      rw [cur.dest,←slotSucc,cur.limit]
      intro eq
      have nat := congrArg BitVec.toNat eq
      have a := (slotAt wr.1 (by omega : i+1<32)).1
      have cap : (slot desc 32).toNat=desc.toNat+512 := by
        change (desc+512).toNat=_
        have lo := wr.1; unfold Memory.userLimit at lo
        rw [BitVec.toNat_add]; change (desc.toNat+512)%2^64=_; omega
      omega
    rw [ite_eq_right go,storeEq cur] at step
    obtain ⟨filled,keep⟩ := install wr inj (by omega : i<32) old
    obtain ⟨z,out,tail,final,entries,frame,regs⟩ := ih (next cur after) (keep.writable wr) (AllInjective.of_space keep.space inj)
      filled (by omega)
    have front := MapperSteps.blockAt lookup step (show max 1 (counts f.label).length≤7 by cases f <;> decide)
    have whole := (front.trans tail).mono (show 7+7*(n+1)≤7*(n+1+1) by omega)
    refine ⟨z,out,whole,final,entries,keep.absorb frame ?_,fun j hj => (regs j hj).trans (after.kept j hj)⟩
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,List.mem_singleton_self _,Nat.le_refl _,Nat.le_refl _,wr.1⟩

/-- All 32 descriptors of any of the seven repeated families are installed
    in at most 224 machine steps, with no writes outside their own table. -/
theorem tableWithPrefixes {f v desc map m} (cur : Cursor f v desc map 0) (wr : Writable Img.image.code m desc 512)
    (inj : AllInjective m) (s : Frames) :
    ∃ w out, MapperSteps 224 (block f.label f.body v m s) (block (f.label+1) f.afterBody w out s) ∧
      Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut f.modified v w :=
  walk 31 cur wr inj ⟨fun _ hi => by omega,fun _ hi => by omega⟩ rfl s

theorem table {f v desc map m} (cur : Cursor f v desc map 0) (wr : Writable Img.image.code m desc 512)
    (inj : AllInjective m) (s : Frames) :
    ∃ w out, StepsLe Img.image 224 (block f.label f.body v m s) (block (f.label+1) f.afterBody w out s) ∧
      Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut f.modified v w := by
  obtain ⟨w,k,path,other⟩ := tableWithPrefixes cur wr inj s
  exact ⟨w,k,path.steps,other⟩

end ProvableZdr.Llama2c.MapWeights.Family
