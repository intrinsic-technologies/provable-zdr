import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDryEnd
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfFreshRoute

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad

/-- Facts at vfprintf's orientation test after the successful dry pass. -/
structure StringMode (v : Call) (B : BitVec 64) (m : KernelData) : Prop where
  frame : Region m B 1328
  sp : v.rsp=B+808#64
  stream : Vfprintf.stream v=stringFile B
  lock : field m (stringFile B) 140 32= -1
  size : field m (stringFile B) 96 64=0
  flags : memLoad m (stringFile B) 32=0
  format : memLoad m (B+416#64) 64=word v.args 6

theorem stringModeAfterDry {v inner : Call} {B dst out} (fr : Region v.mem B 1328) (sp : v.rsp=B+808#64)
    (file : Vfprintf.stream v=stringFile B) (ready : StringFileReady v.mem B dst) (core : Vfprintf.CoreChild v inner 0)
    (mem : inner.mem=Vfprintf.dryMem v) (dry : DryResult inner (coreBase inner) out) : StringMode v B out.store := by
  obtain ⟨kept,fmt⟩ := vfDryCompleted fr sp core mem dry
  have high := aboveStores fr kept (show 0<808 by decide)
  refine ⟨fr.ofSpace kept.space,sp,file,?_,?_,(high 848 32 (by decide)).trans ready.flags,fmt⟩
  · apply Eq.trans _ ready.print.lock
    simpa only [field,stringFile,Scan.add_add_lit,BitVec.ofNat_eq_ofNat,BitVec.reduceAdd] using high 988 32 (by decide)
  · apply Eq.trans _ ready.print.bufSize
    simpa only [field,stringFile,Scan.add_add_lit,BitVec.ofNat_eq_ofNat,BitVec.reduceAdd] using high 944 64 (by decide)

set_option maxHeartbeats 500000 in
theorem StringMode.temporary {v B m} (g : StringMode v B m) : Vfprintf.FreshRoom .temporary v m := by
  have fr := g.frame
  have f : Region m (Vfprintf.stream v) 232 := g.stream ▸ fr.sub 848 232 (by decide) (by decide)
  have base : Vfprintf.base v=B+400#64 := by unfold Vfprintf.base; rw [g.sp]; bv_omega
  have link : Vfprintf.coreSlot v=B+392#64 := by unfold Vfprintf.coreSlot; rw [base]; bv_omega
  have old : Vfprintf.oldBuffer v=B+424#64 := by unfold Vfprintf.oldBuffer; rw [base]; bv_omega
  have err : Vfprintf.errSlot v=B+412#64 := by unfold Vfprintf.errSlot; rw [base]; bv_omega
  have fmt : Vfprintf.savedFormat v=B+416#64 := by unfold Vfprintf.savedFormat; rw [base]; bv_omega
  have flagsSpace : Memory.space (Vfprintf.flagsSaved v m)=Memory.space m := by simp only [Vfprintf.flagsSaved,Vfprintf.cleared,space_memStore]
  have readySpace : Memory.space (Vfprintf.enabled .temporary v m)=Memory.space m := by
    simp only [Vfprintf.enabled,Vfprintf.modeResult,Towrite.win,Towrite.asWriter,Towrite.markMode,Vfprintf.modeLink,
      Vfprintf.modeBefore,Vfprintf.temporary,Vfprintf.flagsSaved,Vfprintf.cleared,space_memStore]
  have flags := g.flags
  change memLoad m (B+848#64) 32=0 at flags
  refine ⟨⟨f.read,f.write,f.injective⟩,g.stream ▸ g.lock,err ▸ fr.wrL rfl (by decide),?_,by intro h; contradiction,?_,?_,?_,?_⟩
  · exact ⟨fun _ => rfl,fun _ => g.stream ▸ g.size⟩
  · have access := f.ofSpace flagsSpace
    refine ⟨⟨access.read,access.write,access.injective⟩,link ▸ fr.rdL flagsSpace (by decide),link ▸ fr.wrL flagsSpace (by decide),
      fun _ => old ▸ fr.wrL flagsSpace (by decide),?_,?_⟩
    · rw [link,g.stream]; exact Apart.of_space' flagsSpace (fr.apartAt 392 8 848 232 (by decide) (by decide) (by decide) (by decide) (by decide))
    · unfold Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared Towrite.denied
      scan_simp [g.stream,stringFile,old,link,err,fr.skipL,fr.hitL,flags]
  · rw [fmt]; exact fr.rdL readySpace (by decide)
  · rw [fmt]
    unfold Vfprintf.enabled Vfprintf.modeResult Towrite.win Towrite.asWriter Towrite.markMode Vfprintf.modeLink
      Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared
    scan_simp [g.stream,stringFile,old,link,err,fr.skipL,g.format]
  · rw [link]; exact fr.wrL readySpace (by decide)

end ProvableZdr.Llama2c.Musl.Fmt.Print
