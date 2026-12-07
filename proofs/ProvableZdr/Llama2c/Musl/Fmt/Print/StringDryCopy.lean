import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfOrient
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringArgInput

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad
set_option maxRecDepth 4096

structure SnDryCopy (vf : Call) (B : BitVec 64) (m : KernelData) : Prop where
  gp : memLoad m (B+440#64) 32=16
  base : memLoad m (B+456#64) 64=B+1136#64
  footer : Vfprintf.Footer vf m

theorem vfFooterAddr {vf : Call} {B : BitVec 64} (sp : vf.rsp=B+808#64) (low : B.toNat+1328≤Memory.userLimit)
    (i : Vfprintf.Slot) : (StackWords.slot vf i).toNat=B.toNat+(808-8*i.val) := by
  have sum : 808-8*i.val+8*i.val=808 := Nat.sub_add_cancel (by have := i.isLt; omega)
  have eq : StackWords.slot vf i=B+u64 (808-8*i.val) := by
    unfold StackWords.slot; rw [sp,BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,sum]
  rw [eq]; exact offNat low _ (by omega)

private theorem vfDryFrame {vf inner : Call} {B out} (fr : Region vf.mem B 1328)
    (sp : vf.rsp=B+808#64) (ret : vf.ret.toNat<Memory.userLimit)
    (child : Vfprintf.CoreChild vf inner 0) (mem : inner.mem=Vfprintf.dryMem vf)
    (run : DryResult inner (coreBase inner) out) :
    KeptBytes (Vfprintf.pushed vf) (Vfprintf.dryMem vf) [(B,504)] ∧
      KeptBytes (Vfprintf.dryMem vf) out.store [(B+64#64,328)] ∧ Vfprintf.Footer vf out.store := by
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [sp]; bv_omega
  have link : coreBase inner=B+64#64 := by unfold coreBase; rw [child.sp]; unfold Vfprintf.coreSlot; rw [stack]; bv_omega
  have push := StackWords.save_kept vf (Vfprintf.spills vf) vf.mem
  have pushed : Region (Vfprintf.pushed vf) B 1328 := fr.ofSpace push.space
  have small : Region (Vfprintf.pushed vf) B 504 := by simpa using pushed.sub 0 504 (by decide) (by decide)
  have low := fr.low
  have writes : KeptBytes (Vfprintf.pushed vf) (Vfprintf.dryMem vf) [(B,504)] := by
    unfold Vfprintf.dryMem Vfprintf.dryE Vfprintf.dryD Vfprintf.dryC Vfprintf.dryB Vfprintf.dryA
      Vfprintf.copy Vfprintf.types Vfprintf.coreSlot
    simp only [stack,Scan.add_add_lit,Scan.add_sub_lit,BitVec.reduceAdd,BitVec.reduceSub]
    kept_chain small
  have local_ := run.2.2.2
  rw [link,mem] at local_
  have total : KeptBytes (Vfprintf.pushed vf) out.store [(B,504)] := writes.extend local_ (a:=B) (n:=504) (by simp) (by sn_arith low) (by sn_arith low) (by omega)
  have footer := Vfprintf.Footer.pushed (regionSlots (off:=808) fr sp (by decide) (by decide)) ret
  have saved := footer.kept total (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    have addr := vfFooterAddr sp low i
    apply pushed.apartNat <;> sn_arith low)
  exact ⟨writes,local_,saved⟩

/-- The dry pass preserves vfprintf's six saved registers and its return address. -/
theorem vfDryFooter {vf inner : Call} {B out} (fr : Region vf.mem B 1328)
    (sp : vf.rsp=B+808#64) (ret : vf.ret.toNat<Memory.userLimit)
    (child : Vfprintf.CoreChild vf inner 0) (mem : inner.mem=Vfprintf.dryMem vf)
    (run : DryResult inner (coreBase inner) out) : Vfprintf.Footer vf out.store :=
  (vfDryFrame fr sp ret child mem run).2.2

/-- The dry formatter stores below its return slot. The va_list copy
and vfprintf's saved registers remain available for the emitting pass. -/
theorem snDryCopy {vf inner : Call} {B out} (fr : Region vf.mem B 1328)
    (sp : vf.rsp=B+808#64) (src : word vf.args 2=B+1112#64)
    (gp : memLoad vf.mem (B+1112#64) 32=16) (base : memLoad vf.mem (B+1128#64) 64=B+1136#64)
    (ret : vf.ret.toNat<Memory.userLimit)
    (child : Vfprintf.CoreChild vf inner 0) (mem : inner.mem=Vfprintf.dryMem vf)
    (run : DryResult inner (coreBase inner) out) : SnDryCopy vf B out.store := by
  obtain ⟨writes,local_,saved⟩ := vfDryFrame fr sp ret child mem run
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [sp]; bv_omega
  have push := StackWords.save_kept vf (Vfprintf.spills vf) vf.mem
  have pushed : Region (Vfprintf.pushed vf) B 1328 := fr.ofSpace push.space
  have low := fr.low
  have first : memLoad (Vfprintf.dryMem vf) (B+440#64) 128=memLoad vf.mem (B+1112#64) 128 := by
    unfold Vfprintf.dryMem Vfprintf.dryE Vfprintf.dryD Vfprintf.dryC Vfprintf.dryB Vfprintf.dryA Vfprintf.copy Vfprintf.types Vfprintf.coreSlot Vfprintf.source
    scan_simp [stack,src,pushed.hitL,pushed.skipL]
  have from_ := extractLsb'_memLoad vf.mem (B+1112#64) (n:=128) 0 32 (by decide) (by decide) (by decide)
  have to_ := extractLsb'_memLoad (Vfprintf.dryMem vf) (B+440#64) (n:=128) 0 32 (by decide) (by decide) (by decide)
  rw [first] at to_
  have initial : memLoad (Vfprintf.dryMem vf) (B+440#64) 32=16 := by
    simpa using (to_.symm.trans from_).trans (by simpa using gp)
  have sr := fr.ofSpace (push.trans writes).space
  have load_ {x : BitVec 64} {r : Nat} (a : B.toNat+392≤x.toNat) (z : x.toNat+r/8≤B.toNat+1328) :
      memLoad out.store x r=memLoad (Vfprintf.dryMem vf) x r := by
    apply local_.load (by omega); intro w hw; obtain rfl := List.mem_singleton.mp hw
    apply sr.apartNat <;> sn_arith low
  refine ⟨(load_ (by sn_arith low) (by sn_arith low)).trans initial,
    (load_ (by sn_arith low) (by sn_arith low)).trans ?_,saved⟩
  unfold Vfprintf.dryMem Vfprintf.dryE Vfprintf.coreSlot Vfprintf.source
  scan_simp [stack,src,pushed.hitL,pushed.skipL,Vfprintf.copy,Vfprintf.types,Vfprintf.dryD,Vfprintf.dryC,Vfprintf.dryB,Vfprintf.dryA,base]

end ProvableZdr.Llama2c.Musl.Fmt.Print
